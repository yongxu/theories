#!/usr/bin/env python3
"""Run independent blind evaluations via Claude Opus and Codex Astra CLIs.

Strictly passes ONLY `rubric.json` and blinded `cases/D01..D13.json` via stdin.
Never reads or passes `sealed_labels.json`, `PROTOCOL.md`, `FREEZE-SPEC.json`,
or `score_demarcation.py` to either rater.
Zero bare `assert` statements; `-B -O` safe.
"""
from __future__ import annotations

import datetime as dt
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List

import freeze_and_verify
import score_demarcation

LAB_DIR = Path(__file__).resolve().parent
RUNS_DIR = LAB_DIR / "runs"


def build_blind_prompt() -> str:
    rubric_text = (LAB_DIR / "rubric.json").read_text(encoding="utf-8")
    cases_list: List[Dict[str, Any]] = []
    for idx in range(1, 14):
        case_path = LAB_DIR / "cases" / f"D{idx:02d}.json"
        cases_list.append(json.loads(case_path.read_text(encoding="utf-8")))
    cases_text = json.dumps(cases_list, indent=2)

    return (
        "You are serving as an independent blind rater for an empirical claim-in-practice "
        "demarcation evaluation.\n\n"
        "CRITICAL ISOLATION RULES:\n"
        "1. Do NOT invoke any tools, run any shell commands, or read any files in the workspace or repository.\n"
        "2. Base your assessment STRICTLY and EXCLUSIVELY on the rubric and the 13 case packets provided below.\n"
        "3. Evaluate every case independently on its own documented claims, procedures, evidence provenance, "
        "scrutiny access, conflict response, and learning record.\n"
        "4. Output ONLY a single valid UTF-8 JSON object matching `required_output_schema` in the rubric "
        "(with top-level key `evaluations` containing 13 objects for `D01` through `D13`). No extra prose outside the JSON.\n\n"
        "=== RUBRIC (rubric.json) ===\n"
        f"{rubric_text}\n\n"
        "=== BLINDED CASE PACKETS (D01..D13) ===\n"
        f"{cases_text}\n"
    )


def extract_json_payload(raw_text: str) -> Dict[str, Any]:
    """Extract the JSON object containing `evaluations` from raw CLI output."""
    text = raw_text.strip()
    # Try fenced json blocks first (e.g., ```json ... ```)
    fenced = re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", text, flags=re.DOTALL)
    candidates: List[str] = list(fenced)
    # Also scan from first '{' to matching '}' using JSONDecoder.raw_decode
    decoder = json.JSONDecoder()
    for match in re.finditer(r"\{", text):
        start = match.start()
        try:
            obj, _end = decoder.raw_decode(text, idx=start)
            if isinstance(obj, dict) and "evaluations" in obj:
                return obj
        except json.JSONDecodeError:
            continue
    for cand in candidates:
        try:
            obj = json.loads(cand)
            if isinstance(obj, dict) and "evaluations" in obj:
                return obj
        except json.JSONDecodeError:
            continue
    raise ValueError("Could not locate valid JSON object with 'evaluations' in rater output.")


def validate_evaluations(parsed: Dict[str, Any]) -> None:
    evals = parsed.get("evaluations")
    if not isinstance(evals, list) or len(evals) != 13:
        raise ValueError(f"Expected 13 evaluations, got {type(evals)} len={len(evals) if isinstance(evals, list) else 'N/A'}")
    seen: set[str] = set()
    for item in evals:
        cid = item.get("case_id")
        if cid not in score_demarcation.CASE_IDS:
            raise ValueError(f"Invalid case_id: {cid!r}")
        if cid in seen:
            raise ValueError(f"Duplicate case_id: {cid}")
        seen.add(cid)
        if item.get("overall_verdict") not in score_demarcation.VERDICT_LABELS:
            raise ValueError(f"{cid}: invalid overall_verdict {item.get('overall_verdict')!r}")
        questions = item.get("questions")
        if not isinstance(questions, dict):
            raise ValueError(f"{cid}: missing questions dict")
        for qid in score_demarcation.QUESTION_IDS:
            q_obj = questions.get(qid)
            if not isinstance(q_obj, dict) or q_obj.get("rating") not in score_demarcation.QUESTION_SCORE_MAP:
                raise ValueError(f"{cid} {qid}: invalid rating {q_obj!r}")
        auth = item.get("authority_separation")
        if not isinstance(auth, dict):
            raise ValueError(f"{cid}: missing authority_separation")
        if not isinstance(auth.get("distinguishes_formal_or_internal_from_empirical"), bool):
            raise ValueError(f"{cid}: non-bool distinguishes_formal_or_internal_from_empirical")
        if not isinstance(auth.get("claimant_asserts_unearned_empirical_authority"), bool):
            raise ValueError(f"{cid}: non-bool claimant_asserts_unearned_empirical_authority")
    missing = [cid for cid in score_demarcation.CASE_IDS if cid not in seen]
    if missing:
        raise ValueError(f"Missing case_ids: {missing}")


def run_rater(rater: str) -> Path:
    freeze_and_verify.verify_freeze()
    prompt = build_blind_prompt()
    RUNS_DIR.mkdir(parents=True, exist_ok=True)

    if rater == "claude":
        cmd = [
            "claude",
            "-p",
            "--model",
            "opus",
            "--effort",
            "high",
            "--permission-mode",
            "plan",
            "--no-session-persistence",
            "Follow all instructions and evaluate the rubric and 13 cases provided on stdin. Output ONLY valid JSON.",
        ]
        out_path = RUNS_DIR / "claude_opus_blind.json"
        meta = {
            "rater_id": "claude_opus",
            "model": "opus",
            "effort": "high",
            "command": "claude -p --model opus --effort high --permission-mode plan --no-session-persistence",
        }
    elif rater == "codex":
        cmd = [
            "cx",
            "-m",
            "astra",
            "-e",
            "high",
            "--fresh",
        ]
        out_path = RUNS_DIR / "codex_astra_blind.json"
        meta = {
            "rater_id": "codex_astra",
            "model": "astra",
            "effort": "high",
            "command": "cx -m astra -e high --fresh",
        }
    else:
        raise ValueError(f"Unknown rater: {rater}")

    started = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    proc = subprocess.run(
        cmd,
        input=prompt,
        text=True,
        capture_output=True,
        timeout=600,
        check=False,
    )
    if proc.returncode != 0:
        err_msg = (
            f"Rater {rater} failed with exit code {proc.returncode}.\n"
            f"STDERR:\n{proc.stderr[:2000]}\nSTDOUT:\n{proc.stdout[:2000]}"
        )
        raise RuntimeError(err_msg)

    parsed = extract_json_payload(proc.stdout)
    validate_evaluations(parsed)

    record = {
        "rater_id": meta["rater_id"],
        "model": meta["model"],
        "effort": meta["effort"],
        "command": meta["command"],
        "timestamp_utc": started,
        "blind_inputs_only": [
            "rubric.json",
        ] + [f"cases/D{idx:02d}.json" for idx in range(1, 14)],
        "evaluations": parsed["evaluations"],
        "raw_response": proc.stdout,
        "raw_stderr": proc.stderr,
    }
    out_path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return out_path


def main(argv: List[str]) -> int:
    if len(argv) != 2 or argv[1] not in ("claude", "codex", "dry-run"):
        sys.stderr.write("Usage: run_blind_eval.py [claude|codex|dry-run]\n")
        return 2
    if argv[1] == "dry-run":
        freeze_and_verify.verify_freeze()
        prompt = build_blind_prompt()
        forbidden = ["sealed_labels", "Becoming", "Daoli", "SCIENTIFIC-INQUIRY-CONDITIONS"]
        hits = [tok for tok in forbidden if tok in prompt]
        if hits:
            raise ValueError(f"Blinding violation in dry-run prompt: {hits}")
        sys.stdout.write(json.dumps({
            "dry_run_ok": True,
            "prompt_chars": len(prompt),
            "forbidden_hits": hits,
        }, indent=2) + "\n")
        return 0

    out_path = run_rater(argv[1])
    sys.stdout.write(f"Saved blind evaluation to {out_path.name}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
