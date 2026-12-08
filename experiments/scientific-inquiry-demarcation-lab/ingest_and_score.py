#!/usr/bin/env python3
"""Ingest verified blind swarm rater JSON files into runs/ and run frozen scorer.

Preserves all frozen artifacts (`FREEZE-SPEC.json` SHA-256) byte-identical.
Zero bare `assert` statements; zero absolute home-directory path literals; `-B -O` safe.
"""
from __future__ import annotations

import datetime as dt
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import freeze_and_verify
import run_blind_eval
import score_demarcation

LAB_DIR = Path(__file__).resolve().parent
RUNS_DIR = LAB_DIR / "runs"


def ingest_file(
    src_path: Path,
    dest_name: str,
    rater_id: str,
    model: str,
    effort: str,
    transport: str,
) -> Path:
    if not src_path.is_file():
        raise FileNotFoundError(f"Missing blind rater output: {src_path}")
    raw_text = src_path.read_text(encoding="utf-8")
    parsed = json.loads(raw_text)
    run_blind_eval.validate_evaluations(parsed)
    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    dest_path = RUNS_DIR / dest_name
    record: Dict[str, Any] = {
        "rater_id": rater_id,
        "model": model,
        "effort": effort,
        "command": transport,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "blind_inputs_only": [
            "rubric.json",
        ] + [f"cases/D{idx:02d}.json" for idx in range(1, 14)],
        "evaluations": parsed["evaluations"],
        "raw_response": raw_text,
    }
    dest_path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return dest_path


def score_archived() -> Dict[str, Any]:
    freeze_and_verify.verify_freeze()
    r1 = RUNS_DIR / "claude_opus_5_5_high_blind.json"
    r2 = RUNS_DIR / "gemini_4_neon_high_blind.json"
    results = score_demarcation.score_all(r1, r2)
    score_demarcation.RESULTS_JSON_PATH.write_text(
        json.dumps(results, indent=2) + "\n", encoding="utf-8"
    )
    return results


def main(argv: List[str]) -> int:
    if len(argv) == 3:
        src1 = Path(argv[1])
        src2 = Path(argv[2])
        ingest_file(
            src1,
            "claude_opus_5_5_high_blind.json",
            rater_id="claude_opus_5_5_high",
            model="claude-opus-5-5-high",
            effort="high",
            transport="swarm-worker:rater-opus (cold-start blind, PROTOCOL-AMENDMENT-v1.1.md)",
        )
        ingest_file(
            src2,
            "gemini_4_neon_high_blind.json",
            rater_id="gemini_4_neon_high",
            model="gemini-4-neon-high",
            effort="high",
            transport="swarm-worker:rater-neon (cold-start blind, PROTOCOL-AMENDMENT-v1.1.md)",
        )
    elif len(argv) != 1:
        sys.stderr.write("Usage: ingest_and_score.py [<opus_json> <neon_json>]\n")
        return 2

    results = score_archived()
    sys.stdout.write(json.dumps({
        "scored": True,
        "overall_certification": results["overall_certification"],
        "hypotheses_passed": f"{results['hypotheses_passed_count']}/{results['hypotheses_total']}",
        "kappa_4class": results["hypotheses"]["H4_inter_rater_agreement"]["cohens_kappa_4class"]["kappa"],
    }, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
