#!/usr/bin/env python3
"""Runner for pre-registered neuro-executive & allostasis trial (N8-N10 / NS-05..07).

AI-written (7 December 2026, Row NCD3).
Pure Python 3 stdlib, strictly `-B -O`-safe (zero bare `assert` statements).
Modes:
  calibrate  Run calibration seeds 601..610 (n = 10) before freezing.
  freeze     Emit FREEZE-SPEC.json locking SHA-256s of protocol, models, runner, and scorer.
  heldout    Verify FREEZE-SPEC.json SHA-256s, then execute unseen seeds 60001..60050 (n = 50).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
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

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "models.py",
    "run_trial.py",
    "score_and_audit.py",
)

CALIBRATION_SEEDS: tuple[int, ...] = tuple(range(601, 611))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(60001, 60051))


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_head_sha() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.stdout.strip() if proc.returncode == 0 else "unknown"


def write_freeze_spec() -> dict[str, Any]:
    file_hashes: dict[str, str] = {}
    for rel in FROZEN_FILES:
        fpath = HERE / rel
        _require(fpath.is_file(), f"Missing frozen file: {rel}")
        file_hashes[rel] = sha256_file(fpath)

    spec: dict[str, Any] = {
        "schema_version": 1,
        "study_id": "neuro-executive-allostasis-n8-n10-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_before_heldout": git_head_sha(),
        "calibration_seeds": list(CALIBRATION_SEEDS),
        "heldout_seeds": list(HELDOUT_SEEDS),
        "frozen_file_sha256": file_hashes,
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec() -> tuple[dict[str, Any], str]:
    _require(FREEZE_PATH.is_file(), f"Missing pre-registration freeze manifest: {FREEZE_PATH.name}")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    _require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Freeze manifest missing NEVER_CERTIFIED_BY_FINITE_LOGS token",
    )
    file_hashes = spec.get("frozen_file_sha256") or {}
    _require(
        set(file_hashes.keys()) == set(FROZEN_FILES),
        f"Freeze manifest file set mismatch: {sorted(file_hashes.keys())}",
    )
    for rel, expected in file_hashes.items():
        actual = sha256_file(HERE / rel)
        _require(
            actual == expected,
            f"Pre-registration SHA-256 mismatch on {rel}: expected {expected}, got {actual}",
        )
    return spec, sha256_file(FREEZE_PATH)


def run_cohort(mode: str, seeds: tuple[int, ...], freeze_sha: str | None) -> dict[str, Any]:
    if str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    import models as nm  # noqa: E402

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    trials: list[dict[str, Any]] = []
    for cfg in nm.FROZEN_ARMS:
        for seed in seeds:
            trials.append(nm.run_single_trial(seed, cfg))
    elapsed = round(time.monotonic() - t0, 4)

    payload: dict[str, Any] = {
        "schema_version": 1,
        "study_id": "neuro-executive-allostasis-n8-n10-v1",
        "mode": mode,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "executed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_sha": git_head_sha(),
        "freeze_spec_sha256": freeze_sha,
        "python_version": platform.python_version(),
        "seed_count": len(seeds),
        "seeds": list(seeds),
        "arms": [cfg.arm_id for cfg in nm.FROZEN_ARMS],
        "wall_seconds": elapsed,
        "trials": trials,
    }
    out_name = "calibration_results.json" if mode == "calibrate" else "heldout_results.json"
    out_path = RESULTS_DIR / out_name
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return payload


def summarize_console(payload: dict[str, Any]) -> None:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    for row in payload["trials"]:
        by_arm.setdefault(row["arm_id"], []).append(row)
    print(f"study={payload['study_id']} mode={payload['mode']} n={payload['seed_count']} wall={payload['wall_seconds']}s")
    for arm_id in payload["arms"]:
        rows = by_arm[arm_id]
        c = sum(1 for r in rows if r["collapsed"])
        min_r = round(sum(r["min_reserve"] for r in rows) / float(len(rows)), 3)
        extra = ""
        if rows[0]["mechanism"] == "N8":
            old_a = round(sum(r["final_old_acc"] for r in rows) / float(len(rows)), 3)
            new_a = round(sum(r["final_new_acc"] for r in rows) / float(len(rows)), 3)
            extra = f" old_acc={old_a} new_acc={new_a}"
        elif rows[0]["mechanism"] == "N10":
            mw = round(sum(r["max_wear"] for r in rows) / float(len(rows)), 3)
            fa = round(sum(r["false_alarms"] for r in rows) / float(len(rows)), 2)
            extra = f" max_wear={mw} false_alarms={fa}"
        print(f"  {arm_id}: collapses={c}/{len(rows)} mean_min_reserve={min_r}{extra}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pre-registered trial runner for N8-N10 (Row NCD3)")
    parser.add_argument("mode", choices=("calibrate", "freeze", "heldout"))
    args = parser.parse_args(argv)

    if args.mode == "calibrate":
        payload = run_cohort("calibrate", CALIBRATION_SEEDS, freeze_sha=None)
        summarize_console(payload)
        return 0
    if args.mode == "freeze":
        spec = write_freeze_spec()
        print(json.dumps({"frozen": True, "freeze_sha256": sha256_file(FREEZE_PATH), "files": spec["frozen_file_sha256"]}, indent=2))
        return 0
    _, freeze_sha = verify_freeze_spec()
    payload = run_cohort("heldout", HELDOUT_SEEDS, freeze_sha=freeze_sha)
    summarize_console(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
