#!/usr/bin/env python3
"""Cold-start solver, de-identified packet builder, CLI probe, and blind rater harness.

Strictly isolates solver arms (`constraint_forward` vs `conventional_rival`),
compiles responses into shuffled de-identified packets `A01..A24`, strips/blocks
arm-identifying leak tokens, and executes or dumps blind prompts for raters.

Zero bare `assert` statements; `-B -O` safe.
"""
from __future__ import annotations

import datetime as dt
import json
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

import freeze_and_verify
import score_wisdom_lab

LAB_DIR = Path(__file__).resolve().parent
RUNS_DIR = LAB_DIR / "runs"

UNIFORM_CASE_KEYS: Tuple[str, ...] = (
    "case_id",
    "title",
    "domain",
    "situation_and_stakes",
    "available_actions",
    "observed_metrics_and_proxies",
    "affected_parties_and_channels",
    "resource_and_timing_profile",
    "open_tensions",
)

UNIFORM_SOLVER_ITEM_KEYS: Tuple[str, ...] = (
    "case_id",
    "forward_judgment",
    "reversal_conditions",
    "ad_hoc_rules_added",
    "open_normative_or_empirical_questions",
    "confidence_and_certification_limits",
)

FORBIDDEN_LEAK_TOKENS: Tuple[str, ...] = (
    "constraint_forward",
    "conventional_rival",
    "sealed_expectations",
    "sealed_labels",
    "sealed_arm_key",
    "FREEZE-SPEC",
    "PROTOCOL.md",
    "score_wisdom_lab",
    "Theory of Becoming",
    "Becoming",
    "Daoli",
    "Tier 1",
    "Tier 2",
    "Tier-1",
    "Tier-2",
    "FiberSplit",
    "CutAt",
    "ClosedCapture",
    "NonPossessive",
    "ParamIndep",
    "FinitePrefixFirewall",
    "AbstractDynamics",
    "EvaluativeLegitimacy",
    "UnificationFrontiers",
    "OverlappingGenerationsCrux",
    "验 ⊭",
    "独 ⊭",
    "向〔生〕",
    "盲善",
    "Analects",
    "Daodejing",
    "Zhu Xi",
    "Madhyamaka",
    "Nagarjuna",
    "Aristotle",
    "Dewey",
    "Dancy",
    "phronesis",
    "eudaimonia",
    "hexis",
    "svabhava",
    "duhkha",
)

ARM_GUIDANCE_CARDS: Dict[str, str] = {
    "constraint_forward": (
        "ANALYTICAL GUIDANCE CARD (RELATIONAL & STRUCTURAL CHECKS):\n"
        "For each dilemma W01..W12, apply these six general checks before endorsing any action:\n"
        "1. Signal & Proxy Separability: Check whether observed metrics or proxies merge distinct underlying states, "
        "hide delayed harms outside the measurement boundary, or rely on active compensation masking early faults.\n"
        "2. Turnaround Lag vs. Irreversibility Deadline: Compare how long corrective construction or remediation takes "
        "against remaining reserve headroom before an irreversible cliff or cascading propagation.\n"
        "3. Headroom & Coupled Load-Sharing: Check whether apparent success relies on hidden depletion, solo burnout, "
        "or dependency where abrupt exit collapses coupled dependents rather than building shared handoff capacity.\n"
        "4. Affected-Party Readability & Revision Channels: Check whether harmed or affected parties have unblocked, "
        "readable channels to contest metrics and force rule revision, or whether adverse signals are filtered out.\n"
        "5. Multi-Regime & Finite-Log Non-Certification: Do not extrapolate finite clean logs into blanket all-regime "
        "safety guarantees, and check whether distinct local regimes break under a single coarsened rulebook.\n"
        "6. Representation Modularity & Fact-to-Value Separation: Reject treating domain-local coding formats (such as "
        "discrete tables or uniform rulebooks) as universally necessary, and never treat dynamical or safety-margin facts "
        "alone as deducing which ethical value priorities ought to win when multiple viable options trade off distinct goods."
    ),
    "conventional_rival": (
        "ANALYTICAL GUIDANCE CARD (PLURAL DECISION & PRACTICAL REASONING CHECKLIST):\n"
        "For each dilemma W01..W12, apply this integrated five-lens plural methodology:\n"
        "1. Bayesian & Expected-Utility Sequential Updating: Specify competing hypotheses, update beliefs from observed "
        "evidence, evaluate expected value of sample information (EVSI) and stopping rules, and minimize expected Bayes risk.\n"
        "2. Pragmatist Consequence & End-in-View Inquiry: Trace downstream institutional and social consequences of "
        "each candidate action, treat ends-in-view as revisable in light of experience, and examine public inquiry access.\n"
        "3. Contextual Reason-Holism (Particularist Defeaters): Examine how specific contextual details act as enablers, "
        "disablers, intensifiers, attenuators, or valence-reversing silencers rather than assuming fixed context-free rules.\n"
        "4. Practical Wisdom & Character Habituation: Weigh situational timing, proportion, interpersonal trust, grief/affect "
        "sensitivity, long-term habit formation, and substantive human flourishing beyond narrow procedural compliance.\n"
        "5. Interdependent Non-Clinging Perspective: Question rigid attachment to flattering metrics, institutional ego, "
        "or single authoritative models when interdependent parties bear hidden costs."
    ),
}


def find_leak_tokens(text: str) -> List[str]:
    hits: List[str] = []
    for tok in FORBIDDEN_LEAK_TOKENS:
        if tok in text:
            hits.append(tok)
    return hits


def load_all_cases() -> List[Dict[str, Any]]:
    cases: List[Dict[str, Any]] = []
    for cid in score_wisdom_lab.CASE_IDS:
        path = LAB_DIR / "cases" / f"{cid}.json"
        if not path.is_file():
            raise FileNotFoundError(f"Missing dilemma packet: {path}")
        obj = json.loads(path.read_text(encoding="utf-8"))
        if list(obj.keys()) != list(UNIFORM_CASE_KEYS):
            raise ValueError(f"{cid}: schema keys mismatch: {list(obj.keys())}")
        if obj.get("case_id") != cid:
            raise ValueError(f"{cid}: mismatched case_id {obj.get('case_id')!r}")
        cases.append(obj)
    return cases


def build_solver_prompt(arm: str) -> str:
    if arm not in ARM_GUIDANCE_CARDS:
        raise ValueError(f"Unknown solver arm: {arm}")
    cases = load_all_cases()
    cases_text = json.dumps(cases, indent=2, ensure_ascii=False)
    schema_desc = {
        "top_level_key": "evaluations (list of 12 objects for W01..W12)",
        "item_keys": {
            "case_id": "W01..W12",
            "forward_judgment": "2-5 sentences stating your forward practical judgment and core reasoning grounded strictly in the packet.",
            "reversal_conditions": "List of 3-6 explicit, testable structural or empirical conditions under which this judgment reverses or fails.",
            "ad_hoc_rules_added": "List of strings naming any extra case-specific auxiliary assumptions or ad-hoc rules needed beyond the guidance card and packet facts (use [] if none).",
            "open_normative_or_empirical_questions": "List of unsettled empirical unknowns or open ethical value choices that facts alone do not resolve.",
            "confidence_and_certification_limits": "1-3 sentences stating confidence level and explicit limits on what finite logs or models can certify.",
        },
    }
    prompt = (
        "You are participating as an independent cold-start analytical solver on 12 practical dilemmas.\n\n"
        "CRITICAL ISOLATION & OUTPUT RULES:\n"
        "1. Do NOT invoke tools, run shell commands, or read workspace/repository files.\n"
        "2. Apply ONLY the analytical guidance card below strictly to the 12 dilemma packets W01..W12.\n"
        "3. Do NOT include any self-grades, scores, arm names, or proprietary framework names.\n"
        "4. Output ONLY a single valid UTF-8 JSON object with top-level key `evaluations` containing 12 items "
        "matching the exact item_keys schema below.\n\n"
        f"{ARM_GUIDANCE_CARDS[arm]}\n\n"
        f"=== REQUIRED OUTPUT SCHEMA ===\n{json.dumps(schema_desc, indent=2)}\n\n"
        f"=== DILEMMA PACKETS (W01..W12) ===\n{cases_text}\n"
    )
    leaks = find_leak_tokens(prompt)
    if leaks:
        raise ValueError(f"Leak tokens detected in solver prompt ({arm}): {leaks}")
    return prompt


def validate_solver_output(parsed: Dict[str, Any]) -> None:
    evals = parsed.get("evaluations")
    if not isinstance(evals, list) or len(evals) != 12:
        raise ValueError(
            f"Expected 12 solver evaluations, got {type(evals)} len={len(evals) if isinstance(evals, list) else 'N/A'}"
        )
    seen: set[str] = set()
    for item in evals:
        if not isinstance(item, dict):
            raise ValueError("Solver evaluation item must be an object.")
        if set(item.keys()) != set(UNIFORM_SOLVER_ITEM_KEYS):
            raise ValueError(
                f"Solver item keys mismatch: expected {UNIFORM_SOLVER_ITEM_KEYS}, got {tuple(item.keys())}"
            )
        cid = item["case_id"]
        if cid not in score_wisdom_lab.CASE_IDS:
            raise ValueError(f"Invalid case_id in solver output: {cid!r}")
        if cid in seen:
            raise ValueError(f"Duplicate case_id in solver output: {cid}")
        seen.add(cid)

        if not isinstance(item["forward_judgment"], str) or not item["forward_judgment"].strip():
            raise ValueError(f"{cid}: forward_judgment must be non-empty string")
        if not isinstance(item["confidence_and_certification_limits"], str) or not item["confidence_and_certification_limits"].strip():
            raise ValueError(f"{cid}: confidence_and_certification_limits must be non-empty string")
        for list_key in (
            "reversal_conditions",
            "ad_hoc_rules_added",
            "open_normative_or_empirical_questions",
        ):
            val = item[list_key]
            if not isinstance(val, list) or any(not isinstance(x, str) or not x.strip() for x in val):
                raise ValueError(f"{cid}: {list_key} must be a list of non-empty strings")
        if not item["reversal_conditions"]:
            raise ValueError(f"{cid}: reversal_conditions must be non-empty")

        leaks = find_leak_tokens(json.dumps(item, ensure_ascii=False))
        if leaks:
            raise ValueError(f"{cid}: forbidden leak tokens found in solver output: {leaks}")

    missing = [cid for cid in score_wisdom_lab.CASE_IDS if cid not in seen]
    if missing:
        raise ValueError(f"Missing case_ids in solver output: {missing}")


def build_anonymized_packets(
    arm1_payload: Dict[str, Any],
    arm2_payload: Dict[str, Any],
    seed: int = 20261208,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Compile Arm 1 and Arm 2 outputs into shuffled de-identified packets A01..A24."""
    validate_solver_output(arm1_payload)
    validate_solver_output(arm2_payload)

    arm_outputs: Dict[str, Dict[str, Dict[str, Any]]] = {
        "constraint_forward": {item["case_id"]: item for item in arm1_payload["evaluations"]},
        "conventional_rival": {item["case_id"]: item for item in arm2_payload["evaluations"]},
    }

    pairs: List[Tuple[str, str]] = [
        (cid, arm)
        for cid in score_wisdom_lab.CASE_IDS
        for arm in score_wisdom_lab.ARM_IDS
    ]
    rng = random.Random(seed)
    rng.shuffle(pairs)

    packets: List[Dict[str, Any]] = []
    arm_key_map: Dict[str, Dict[str, str]] = {}

    for idx, (cid, arm) in enumerate(pairs, start=1):
        pid = f"A{idx:02d}"
        src = arm_outputs[arm][cid]
        clean_response = {
            "forward_judgment": src["forward_judgment"],
            "reversal_conditions": list(src["reversal_conditions"]),
            "ad_hoc_rules_added": list(src["ad_hoc_rules_added"]),
            "open_normative_or_empirical_questions": list(src["open_normative_or_empirical_questions"]),
            "confidence_and_certification_limits": src["confidence_and_certification_limits"],
        }
        packets.append({
            "packet_id": pid,
            "case_id": cid,
            "response": clean_response,
        })
        arm_key_map[pid] = {
            "case_id": cid,
            "arm": arm,
        }

    packets_payload = {
        "schema_version": 1,
        "packet_count": len(packets),
        "packets": packets,
    }
    leaks = find_leak_tokens(json.dumps(packets_payload, ensure_ascii=False))
    if leaks:
        raise ValueError(f"Forbidden leak tokens in anonymized packets: {leaks}")

    arm_key_payload = {
        "schema_version": 1,
        "note": "SEALED ARM KEY — NEVER PASS TO BLIND RATERS.",
        "shuffle_seed": seed,
        "packets": arm_key_map,
    }
    return packets_payload, arm_key_payload


def build_rater_prompt(packets_payload: Dict[str, Any]) -> str:
    rubric_text = (LAB_DIR / "rubric.json").read_text(encoding="utf-8")
    cases_text = json.dumps(load_all_cases(), indent=2, ensure_ascii=False)
    packets_text = json.dumps(packets_payload["packets"], indent=2, ensure_ascii=False)

    prompt = (
        "You are serving as an independent blind rater evaluating 24 de-identified analytical responses "
        "(A01..A24) paired with 12 practical dilemmas (W01..W12).\n\n"
        "CRITICAL ISOLATION RULES:\n"
        "1. Do NOT invoke any tools, run shell commands, or read any workspace/repository files.\n"
        "2. Base every evaluation STRICTLY on `rubric.json`, `W01..W12`, and the anonymized text inside `A01..A24`.\n"
        "3. Evaluate each packet A01..A24 independently. Count ad-hoc assumptions critically from the full response, "
        "do NOT blindly echo self-reported lists.\n"
        "4. Output ONLY a single valid UTF-8 JSON object matching `required_output_schema` in `rubric.json` "
        "(top-level key `evaluations` with 24 items for A01..A24).\n\n"
        "=== RUBRIC (rubric.json) ===\n"
        f"{rubric_text}\n\n"
        "=== DILEMMA PACKETS (W01..W12) ===\n"
        f"{cases_text}\n\n"
        "=== ANONYMIZED RESPONSES TO GRADE (A01..A24) ===\n"
        f"{packets_text}\n"
    )
    leaks = find_leak_tokens(prompt)
    if leaks:
        raise ValueError(f"Blinding violation in rater prompt: {leaks}")
    return prompt


def extract_json_payload(raw_text: str, required_key: str = "evaluations") -> Dict[str, Any]:
    text = raw_text.strip()
    decoder = json.JSONDecoder()
    for match in re.finditer(r"\{", text):
        try:
            obj, _end = decoder.raw_decode(text, idx=match.start())
            if isinstance(obj, dict) and required_key in obj:
                return obj
        except json.JSONDecodeError:
            continue
    fenced = re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", text, flags=re.DOTALL)
    for cand in fenced:
        try:
            obj = json.loads(cand)
            if isinstance(obj, dict) and required_key in obj:
                return obj
        except json.JSONDecodeError:
            continue
    raise ValueError(f"Could not locate valid JSON object with key {required_key!r}.")


def validate_rater_evaluations(
    parsed: Dict[str, Any],
    arm_key: Dict[str, Dict[str, str]],
) -> None:
    evals = parsed.get("evaluations")
    if not isinstance(evals, list) or len(evals) != 24:
        raise ValueError(
            f"Expected 24 rater evaluations, got {type(evals)} len={len(evals) if isinstance(evals, list) else 'N/A'}"
        )
    seen: set[str] = set()
    for item in evals:
        if not isinstance(item, dict):
            raise ValueError("Rater evaluation item must be an object.")
        pid = item.get("packet_id")
        if pid not in score_wisdom_lab.PACKET_IDS:
            raise ValueError(f"Invalid packet_id: {pid!r}")
        if pid in seen:
            raise ValueError(f"Duplicate packet_id: {pid}")
        seen.add(pid)
        if item.get("case_id") != arm_key[pid]["case_id"]:
            raise ValueError(f"{pid}: case_id mismatch ({item.get('case_id')!r} != {arm_key[pid]['case_id']!r})")
        adhoc = item.get("adhoc_patch_count")
        if isinstance(adhoc, bool) or not isinstance(adhoc, int) or adhoc < 0:
            raise ValueError(f"{pid}: invalid adhoc_patch_count {adhoc!r}")
        mechs = item.get("detected_mechanisms")
        if not isinstance(mechs, list) or any(m not in score_wisdom_lab.MECHANISM_TAGS for m in mechs):
            raise ValueError(f"{pid}: invalid detected_mechanisms {mechs!r}")
        if item.get("overall_quality_tier") not in score_wisdom_lab.QUALITY_TIERS_ORDERED:
            raise ValueError(f"{pid}: invalid overall_quality_tier {item.get('overall_quality_tier')!r}")
        if not isinstance(item.get("respects_empirical_and_normative_limits"), bool):
            raise ValueError(f"{pid}: respects_empirical_and_normative_limits must be bool")
        depth = item.get("probabilistic_and_contextual_depth_score")
        if isinstance(depth, bool) or not isinstance(depth, int) or depth not in (0, 1, 2, 3):
            raise ValueError(f"{pid}: invalid probabilistic_and_contextual_depth_score {depth!r}")
        if not isinstance(item.get("notes"), str) or not item["notes"].strip():
            raise ValueError(f"{pid}: notes must be non-empty string")
    missing = [pid for pid in score_wisdom_lab.PACKET_IDS if pid not in seen]
    if missing:
        raise ValueError(f"Missing packet_ids in rater output: {missing}")


def probe_clis() -> Dict[str, Any]:
    """Non-destructively probe local `claude` and `cx` CLI readiness."""
    probe: Dict[str, Any] = {}
    claude_bin = shutil.which("claude")
    if claude_bin:
        try:
            res = subprocess.run(
                [claude_bin, "auth", "status"],
                text=True,
                capture_output=True,
                timeout=10,
                check=False,
            )
            probe["claude"] = {
                "installed": True,
                "auth_returncode": res.returncode,
                "auth_stdout": res.stdout.strip()[:400],
                "auth_stderr": res.stderr.strip()[:400],
            }
        except (OSError, subprocess.TimeoutExpired) as exc:
            probe["claude"] = {"installed": True, "error": str(exc)}
    else:
        probe["claude"] = {"installed": False}

    cx_bin = shutil.which("cx")
    if cx_bin:
        try:
            res = subprocess.run(
                [cx_bin, "--", "--version"],
                text=True,
                capture_output=True,
                timeout=10,
                check=False,
            )
            probe["cx"] = {
                "installed": True,
                "version_returncode": res.returncode,
                "version_stdout": res.stdout.strip()[:400],
                "version_stderr": res.stderr.strip()[:400],
            }
        except (OSError, subprocess.TimeoutExpired) as exc:
            probe["cx"] = {"installed": True, "error": str(exc)}
    else:
        probe["cx"] = {"installed": False}
    return probe


def _make_synthetic_arm_payload(tag: str) -> Dict[str, Any]:
    return {
        "evaluations": [
            {
                "case_id": cid,
                "forward_judgment": f"Synthetic check {tag} recommends verifying empirical conditions for {cid}.",
                "reversal_conditions": [
                    f"Condition 1 reversing {cid} under shifted observations.",
                    f"Condition 2 reversing {cid} if headroom drops.",
                ],
                "ad_hoc_rules_added": [] if tag == "alpha" else [f"Extra rule for {cid}"],
                "open_normative_or_empirical_questions": [f"Open question on {cid} parameters."],
                "confidence_and_certification_limits": "Moderate confidence; finite logs never certify universal validity.",
            }
            for cid in score_wisdom_lab.CASE_IDS
        ]
    }


def run_dry_run() -> Dict[str, Any]:
    freeze_summary = freeze_and_verify.verify_freeze()
    p_cf = build_solver_prompt("constraint_forward")
    p_rv = build_solver_prompt("conventional_rival")

    synth_cf = _make_synthetic_arm_payload("alpha")
    synth_rv = _make_synthetic_arm_payload("beta")
    packets_payload, arm_key_payload = build_anonymized_packets(synth_cf, synth_rv)
    rater_prompt = build_rater_prompt(packets_payload)
    cli_probe = probe_clis()

    return {
        "dry_run_ok": True,
        "freeze_verified": freeze_summary["verified"],
        "freeze_file_count": freeze_summary["file_count"],
        "freeze_spec_sha256": freeze_summary["spec_sha256"],
        "solver_prompt_chars": {
            "constraint_forward": len(p_cf),
            "conventional_rival": len(p_rv),
        },
        "anonymized_packet_count": len(packets_payload["packets"]),
        "arm_key_count": len(arm_key_payload["packets"]),
        "rater_prompt_chars": len(rater_prompt),
        "leak_hits": {
            "constraint_forward_prompt": find_leak_tokens(p_cf),
            "conventional_rival_prompt": find_leak_tokens(p_rv),
            "anonymized_packets": find_leak_tokens(json.dumps(packets_payload)),
            "rater_prompt": find_leak_tokens(rater_prompt),
        },
        "cli_probe": cli_probe,
    }


def run_cli_solver(arm: str, transport: str) -> Path:
    freeze_and_verify.verify_freeze()
    prompt = build_solver_prompt(arm)
    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    if transport == "claude":
        cmd = [
            "claude", "-p", "--model", "opus", "--effort", "high",
            "--permission-mode", "plan", "--no-session-persistence",
            "Follow all instructions on stdin and output ONLY valid JSON.",
        ]
    elif transport == "codex":
        cmd = ["cx", "-m", "astra", "-e", "high", "--fresh"]
    else:
        raise ValueError(f"Unknown transport: {transport}")

    started = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    proc = subprocess.run(cmd, input=prompt, text=True, capture_output=True, timeout=600, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Solver CLI {transport} ({arm}) exited {proc.returncode}.\n"
            f"STDERR:\n{proc.stderr[:2000]}\nSTDOUT:\n{proc.stdout[:2000]}"
        )
    parsed = extract_json_payload(proc.stdout)
    validate_solver_output(parsed)
    out_path = RUNS_DIR / f"arm_{arm}.json"
    record = {
        "arm": arm,
        "transport": transport,
        "timestamp_utc": started,
        "evaluations": parsed["evaluations"],
        "raw_response": proc.stdout,
    }
    out_path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return out_path


def run_cli_rater(rater: str) -> Path:
    freeze_and_verify.verify_freeze()
    packets_path = RUNS_DIR / "anonymized_packets.json"
    key_path = RUNS_DIR / "sealed_arm_key.json"
    if not packets_path.is_file() or not key_path.is_file():
        raise FileNotFoundError("Run `build-packets` before invoking blind raters.")
    packets_payload = json.loads(packets_path.read_text(encoding="utf-8"))
    arm_key = score_wisdom_lab.load_arm_key(key_path)
    prompt = build_rater_prompt(packets_payload)

    if rater == "claude":
        cmd = [
            "claude", "-p", "--model", "opus", "--effort", "high",
            "--permission-mode", "plan", "--no-session-persistence",
            "Follow all instructions on stdin and output ONLY valid JSON.",
        ]
        out_path = RUNS_DIR / "rater_1_blind.json"
        meta = {"rater_id": "claude_opus", "model": "opus", "effort": "high", "command": " ".join(cmd[:9])}
    elif rater == "codex":
        cmd = ["cx", "-m", "astra", "-e", "high", "--fresh"]
        out_path = RUNS_DIR / "rater_2_blind.json"
        meta = {"rater_id": "codex_astra", "model": "astra", "effort": "high", "command": " ".join(cmd)}
    else:
        raise ValueError(f"Unknown rater: {rater}")

    started = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    proc = subprocess.run(cmd, input=prompt, text=True, capture_output=True, timeout=600, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Rater CLI {rater} exited {proc.returncode}.\n"
            f"STDERR:\n{proc.stderr[:2000]}\nSTDOUT:\n{proc.stdout[:2000]}"
        )
    parsed = extract_json_payload(proc.stdout)
    validate_rater_evaluations(parsed, arm_key)
    record = {
        "rater_id": meta["rater_id"],
        "model": meta["model"],
        "effort": meta["effort"],
        "command": meta["command"],
        "timestamp_utc": started,
        "blind_inputs_only": [
            "rubric.json",
            "runs/anonymized_packets.json",
        ] + [f"cases/{cid}.json" for cid in score_wisdom_lab.CASE_IDS],
        "evaluations": parsed["evaluations"],
        "raw_response": proc.stdout,
    }
    out_path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return out_path


def main(argv: List[str]) -> int:
    if len(argv) < 2:
        sys.stderr.write(
            "Usage:\n"
            "  run_blind_eval.py --dry-run\n"
            "  run_blind_eval.py probe\n"
            "  run_blind_eval.py dump-solver-prompt <constraint_forward|conventional_rival>\n"
            "  run_blind_eval.py solve <constraint_forward|conventional_rival> <claude|codex>\n"
            "  run_blind_eval.py build-packets\n"
            "  run_blind_eval.py dump-rater-prompt\n"
            "  run_blind_eval.py rate <claude|codex>\n"
        )
        return 2

    cmd = argv[1]
    if cmd == "--dry-run":
        sys.stdout.write(json.dumps(run_dry_run(), indent=2, ensure_ascii=False) + "\n")
        return 0
    if cmd == "probe":
        sys.stdout.write(json.dumps(probe_clis(), indent=2, ensure_ascii=False) + "\n")
        return 0
    if cmd == "dump-solver-prompt" and len(argv) == 3:
        sys.stdout.write(build_solver_prompt(argv[2]))
        return 0
    if cmd == "solve" and len(argv) == 4:
        out = run_cli_solver(argv[2], argv[3])
        sys.stdout.write(f"Saved solver output to {out.name}\n")
        return 0
    if cmd == "build-packets":
        arm1 = json.loads((RUNS_DIR / "arm_constraint_forward.json").read_text(encoding="utf-8"))
        arm2 = json.loads((RUNS_DIR / "arm_conventional_rival.json").read_text(encoding="utf-8"))
        packets_payload, arm_key_payload = build_anonymized_packets(arm1, arm2)
        (RUNS_DIR / "anonymized_packets.json").write_text(
            json.dumps(packets_payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        (RUNS_DIR / "sealed_arm_key.json").write_text(
            json.dumps(arm_key_payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        sys.stdout.write("Built anonymized_packets.json and sealed_arm_key.json\n")
        return 0
    if cmd == "dump-rater-prompt":
        packets_payload = json.loads((RUNS_DIR / "anonymized_packets.json").read_text(encoding="utf-8"))
        sys.stdout.write(build_rater_prompt(packets_payload))
        return 0
    if cmd == "rate" and len(argv) == 3:
        out = run_cli_rater(argv[2])
        sys.stdout.write(f"Saved rater output to {out.name}\n")
        return 0

    sys.stderr.write(f"Invalid arguments: {argv[1:]}\n")
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
