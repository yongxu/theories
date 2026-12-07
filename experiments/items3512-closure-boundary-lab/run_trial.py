#!/usr/bin/env python3
"""Runner for pre-registered Items 3, 5, 12 closure boundary lab.

Pure Python 3 stdlib, strictly `-B -O`-safe (zero bare `assert`).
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

CALIBRATION_SEEDS: tuple[int, ...] = tuple(range(101, 111))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(80001, 80051))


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
        "study_id": "items3512-closure-boundary-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_before_heldout": git_head_sha(),
        "calibration_seeds": list(CALIBRATION_SEEDS),
        "heldout_seeds": list(HELDOUT_SEEDS),
        "frozen_file_sha256": file_hashes,
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec() -> tuple[dict[str, Any], str]:
    _require(FREEZE_PATH.is_file(), f"Missing freeze manifest: {FREEZE_PATH.name}")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    _require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    _require(
        spec.get("qualia_claim") == "PARAM_INDEP_UNDECIDABLE",
        "Missing PARAM_INDEP_UNDECIDABLE",
    )
    file_hashes = spec.get("frozen_file_sha256") or {}
    _require(set(file_hashes.keys()) == set(FROZEN_FILES), "Frozen file mismatch")
    for rel, expected in file_hashes.items():
        actual = sha256_file(HERE / rel)
        _require(actual == expected, f"SHA-256 mismatch on {rel}")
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
        "study_id": "items3512-closure-boundary-v1",
        "mode": mode,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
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
    (RESULTS_DIR / out_name).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return {
        "mode": mode,
        "out": str(RESULTS_DIR / out_name),
        "trials": len(trials),
        "wall_seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pre-registered Items 3, 5, 12 boundary lab runner")
    parser.add_argument("action", choices=("freeze", "calibrate", "heldout"))
    args = parser.parse_args(argv)

    if args.action == "freeze":
        spec = write_freeze_spec()
        print(json.dumps({"action": "freeze", "freeze_sha256": sha256_file(FREEZE_PATH), "spec": spec}, indent=2))
        return 0
    if args.action == "calibrate":
        print(json.dumps(run_cohort("calibrate", CALIBRATION_SEEDS, None), indent=2))
        return 0
    _spec, freeze_sha = verify_freeze_spec()
    print(json.dumps(run_cohort("heldout", HELDOUT_SEEDS, freeze_sha), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
