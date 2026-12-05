#!/usr/bin/env python3
"""Runner for pre-registered computational neuroscience boundary trial (N1-N4).

AI-written (5 December 2026, Phase 3 Empirical Contact).
Pure Python 3 stdlib, strictly `-B -O`-safe (zero bare `assert` statements).
Modes:
  calibrate  Run calibration seeds 201..210 (n = 10) before freezing.
  freeze     Emit FREEZE-SPEC.json locking SHA-256s of protocol, models, runner, and scorer.
  heldout    Verify FREEZE-SPEC.json SHA-256s, then execute unseen seeds 30001..30050 (n = 50).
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
    "neuro_models.py",
    "run_trial.py",
    "score_and_audit.py",
)

CALIBRATION_SEEDS: tuple[int, ...] = tuple(range(201, 211))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(30001, 30051))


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
        "study_id": "computational-neuro-mechanisms-n1-n4-v1",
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
    import neuro_models as nm  # noqa: E402

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    trials: list[dict[str, Any]] = []
    for cfg in nm.FROZEN_ARMS:
        for seed in seeds:
            trials.append(nm.run_single_trial(seed, cfg))
    elapsed = round(time.monotonic() - t0, 4)

    payload: dict[str, Any] = {
        "schema_version": 1,
        "study_id": "computational-neuro-mechanisms-n1-n4-v1",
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
    print(
        f"[{payload['mode']}] n={payload['seed_count']} wall={payload['wall_seconds']}s "
        f"cert={payload['overall_certification']}"
    )
    for arm_id in payload["arms"]:
        rows = by_arm[arm_id]
        n = len(rows)
        coll = sum(1 for r in rows if r["collapsed"])
        extra = ""
        if rows[0]["mechanism"] == "N1":
            mr = sum(r["max_rate_hz"] for r in rows) / n
            lr = sum(r["mean_rate_late_hz"] for r in rows) / n
            sel = sum(r["pattern_b_selectivity"] for r in rows) / n
            extra = f"maxR={mr:5.2f} lateR={lr:5.2f} selB={sel:6.3f}"
        elif rows[0]["mechanism"] == "N2":
            slip = sum(r["post_deval_slip_rate"] for r in rows) / n
            minr = sum(r["min_reserve"] for r in rows) / n
            pauses = sum(r["stn_pause_count"] for r in rows) / n
            extra = f"slip={slip:.3f} minR={minr:5.2f} pauses={pauses:5.1f}"
        elif rows[0]["mechanism"] == "N3":
            ff = sum(1 for r in rows if r["functional_failed"])
            sh = sum(r["sigma_hat"] for r in rows) / n
            ac = sum(r["ac1"] for r in rows) / n
            dr = sum(r["dynamic_range_db"] for r in rows) / n
            extra = f"funcFail={ff:2d}/{n} sigHat={sh:.3f} ac1={ac:.3f} dynR={dr:5.2f}dB"
        else:
            rmse = sum(r["post_shift_rmse"] for r in rows) / n
            minr = sum(r["min_reserve"] for r in rows) / n
            extra = f"postRMSE={rmse:.3f} minR={minr:5.2f}"
        print(f"  {arm_id:36s} coll={coll:2d}/{n} {extra}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Computational Neuroscience N1-N4 Boundary Trial Runner")
    parser.add_argument("mode", choices=("calibrate", "freeze", "heldout"))
    args = parser.parse_args(argv)

    if args.mode == "freeze":
        spec = write_freeze_spec()
        print(json.dumps({"status": "frozen", "freeze_sha256": sha256_file(FREEZE_PATH), "spec": spec}, indent=2))
        return 0
    if args.mode == "calibrate":
        payload = run_cohort("calibrate", CALIBRATION_SEEDS, None)
        summarize_console(payload)
        return 0

    spec, freeze_sha = verify_freeze_spec()
    _require(
        tuple(spec["heldout_seeds"]) == HELDOUT_SEEDS,
        "Freeze manifest heldout_seeds disagree with runner HELDOUT_SEEDS",
    )
    payload = run_cohort("heldout", HELDOUT_SEEDS, freeze_sha)
    summarize_console(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
