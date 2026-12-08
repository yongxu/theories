#!/usr/bin/env python3
"""Ingest verified solver/rater JSON outputs into runs/ and run frozen scorer.

Supports both building de-identified `A01..A24` packets from solver arm files
and ingesting mutually blind rater JSON files into `runs/` before writing
deterministic `RESULTS.json` and `RESULTS.md`.

Zero bare `assert` statements; zero home-directory path literals; `-B -O` safe.
"""
from __future__ import annotations

import datetime as dt
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import freeze_and_verify
import run_blind_eval
import score_wisdom_lab

LAB_DIR = Path(__file__).resolve().parent
RUNS_DIR = LAB_DIR / "runs"


def ingest_solver_arm(
    src_path: Path,
    arm: str,
    model: str,
    transport: str,
) -> Path:
    if arm not in score_wisdom_lab.ARM_IDS:
        raise ValueError(f"Unknown arm: {arm}")
    if not src_path.is_file():
        raise FileNotFoundError(f"Missing solver arm output: {src_path}")
    raw_text = src_path.read_text(encoding="utf-8")
    parsed = run_blind_eval.extract_json_payload(raw_text)
    run_blind_eval.validate_solver_output(parsed)
    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    dest = RUNS_DIR / f"arm_{arm}.json"
    record = {
        "arm": arm,
        "model": model,
        "transport": transport,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "evaluations": parsed["evaluations"],
        "raw_response": raw_text,
    }
    dest.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return dest


def build_and_save_packets(seed: int = 20261208) -> Dict[str, Path]:
    arm1_path = RUNS_DIR / "arm_constraint_forward.json"
    arm2_path = RUNS_DIR / "arm_conventional_rival.json"
    arm1 = json.loads(arm1_path.read_text(encoding="utf-8"))
    arm2 = json.loads(arm2_path.read_text(encoding="utf-8"))
    packets_payload, arm_key_payload = run_blind_eval.build_anonymized_packets(arm1, arm2, seed=seed)
    packets_path = RUNS_DIR / "anonymized_packets.json"
    key_path = RUNS_DIR / "sealed_arm_key.json"
    packets_path.write_text(json.dumps(packets_payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    key_path.write_text(json.dumps(arm_key_payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return {"packets": packets_path, "arm_key": key_path}


def ingest_rater_file(
    src_path: Path,
    dest_name: str,
    rater_id: str,
    model: str,
    effort: str,
    transport: str,
) -> Path:
    if not src_path.is_file():
        raise FileNotFoundError(f"Missing blind rater output: {src_path}")
    key_path = RUNS_DIR / "sealed_arm_key.json"
    arm_key = score_wisdom_lab.load_arm_key(key_path)
    raw_text = src_path.read_text(encoding="utf-8")
    parsed = run_blind_eval.extract_json_payload(raw_text)
    run_blind_eval.validate_rater_evaluations(parsed, arm_key)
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
            "runs/anonymized_packets.json",
        ] + [f"cases/{cid}.json" for cid in score_wisdom_lab.CASE_IDS],
        "evaluations": parsed["evaluations"],
        "raw_response": raw_text,
    }
    dest_path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return dest_path


def score_archived(
    r1_name: str = "rater_1_blind.json",
    r2_name: str = "rater_2_blind.json",
) -> Dict[str, Any]:
    freeze_and_verify.verify_freeze()
    r1_path = RUNS_DIR / r1_name
    r2_path = RUNS_DIR / r2_name
    results = score_wisdom_lab.score_all(r1_path, r2_path)
    score_wisdom_lab.RESULTS_JSON_PATH.write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    score_wisdom_lab.RESULTS_MD_PATH.write_text(
        score_wisdom_lab.render_results_md(results), encoding="utf-8"
    )
    return results


def main(argv: List[str]) -> int:
    if len(argv) == 1:
        results = score_archived()
    elif len(argv) == 4 and argv[1] == "build-packets":
        ingest_solver_arm(Path(argv[2]), "constraint_forward", "cold-start-subagent", "isolated-cold-start")
        ingest_solver_arm(Path(argv[3]), "conventional_rival", "cold-start-subagent", "isolated-cold-start")
        out = build_and_save_packets()
        sys.stdout.write(json.dumps({"built_packets": str(out["packets"].name)}, indent=2) + "\n")
        return 0
    elif len(argv) == 3:
        ingest_rater_file(
            Path(argv[1]),
            "rater_1_blind.json",
            rater_id="rater_1_pro",
            model="pro",
            effort="high",
            transport="isolated-blind-rater-1",
        )
        ingest_rater_file(
            Path(argv[2]),
            "rater_2_blind.json",
            rater_id="rater_2_flash",
            model="flash",
            effort="high",
            transport="isolated-blind-rater-2",
        )
        results = score_archived()
    else:
        sys.stderr.write(
            "Usage:\n"
            "  ingest_and_score.py\n"
            "  ingest_and_score.py build-packets <arm_cf_json> <arm_rival_json>\n"
            "  ingest_and_score.py <rater_1_json> <rater_2_json>\n"
        )
        return 2

    sys.stdout.write(json.dumps({
        "scored": True,
        "overall_certification": results["overall_certification"],
        "hypotheses_passed": f"{results['hypotheses_passed_count']}/{results['hypotheses_total']}",
        "weighted_kappa": results["hypotheses"]["H3_inter_rater_reliability"]["cohens_kappa_linear_weighted"]["kappa_weighted"],
    }, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
