#!/usr/bin/env python3
"""Pre-registered pure-stdlib CPU runner for `dl-frontiers-robotics-lab`.

Strictly `-B -O`-safe (zero bare `assert`s, zero home-path literals, `$0.00` local compute).
Modes:
  calibrate  Run calibration seeds 301..305 (n = 5) before freezing.
  freeze     Emit FREEZE-SPEC.json locking SHA-256 of PROTOCOL.md, models.py, run_lab.py, score_lab.py.
  heldout    Verify FREEZE-SPEC.json SHA-256s, then run single-shot disjoint held-out seeds 40001..40020 (n = 20)
             and emit results/daoli_trajectory_ledger.json via tools/daoli.py.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import subprocess
import sys
import time
from typing import Any

HERE: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HERE.parents[1]
RESULTS_DIR: Path = HERE / "results"
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import models  # noqa: E402
import score_lab as sl  # noqa: E402

CALIBRATION_SEEDS: tuple[int, ...] = tuple(range(301, 306))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(40001, 40021))
STUDY_ID: str = "dl-frontiers-robotics-lab-v1"


def git_head_sha() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.stdout.strip() if proc.returncode == 0 else "unknown"


def do_freeze() -> None:
    digests = {rel: sl.sha256_file(HERE / rel) for rel in sl.FROZEN_FILES}
    spec: dict[str, Any] = {
        "schema_version": 1,
        "study_id": STUDY_ID,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_before_heldout": git_head_sha(),
        "calibration_seeds": list(CALIBRATION_SEEDS),
        "heldout_seeds": list(HELDOUT_SEEDS),
        "frozen_file_sha256": digests,
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {"frozen": True, "freeze_spec_sha256": sl.sha256_file(FREEZE_PATH), "files": digests},
            indent=2,
        )
    )


def do_run(mode: str) -> None:
    seeds = CALIBRATION_SEEDS if mode == "calibrate" else HELDOUT_SEEDS
    freeze_sha = ""
    if mode == "heldout":
        finfo = sl.verify_freeze_spec(FREEZE_PATH, HERE)
        freeze_sha = finfo["freeze_spec_sha256"]

    t0 = time.perf_counter()
    trials = [models.run_all_tracks_for_seed(s) for s in seeds]
    wall_s = round(time.perf_counter() - t0, 3)
    scored = sl.score_trials(trials)

    payload: dict[str, Any] = {
        "schema_version": 1,
        "study_id": STUDY_ID,
        "mode": mode,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "executed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_sha": git_head_sha(),
        "freeze_spec_sha256": freeze_sha,
        "python_version": platform.python_version(),
        "compute_policy": "$0.00 pure-stdlib CPU",
        "wall_seconds": wall_s,
        "seeds": list(seeds),
        "summary": scored,
        "trials": trials,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out_path = RESULTS_DIR / f"{mode}_results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    ledger_counts: dict[str, int] | None = None
    if mode == "heldout":
        ledger = sl.emit_daoli_ledger(trials, freeze_sha)
        ledger_counts = ledger.get("bucket_counts")

    print(
        json.dumps(
            {
                "mode": mode,
                "wall_seconds": wall_s,
                "output_path": str(out_path.name),
                "output_sha256": sl.sha256_file(out_path),
                "daoli_bucket_counts": ledger_counts,
                "summary": scored,
            },
            indent=2,
        )
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run dl-frontiers-robotics-lab.")
    parser.add_argument("mode", choices=("calibrate", "freeze", "heldout"))
    args = parser.parse_args(argv)
    if args.mode == "freeze":
        do_freeze()
    else:
        do_run(args.mode)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
