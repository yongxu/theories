#!/usr/bin/env python3
"""Runner for pre-registered PyTorch Transformer Attention Dynamics Lab (Fronts A, B, C + Fog 1).

Strictly `-B -O`-safe (zero bare `assert`s, zero home-path literals).
Modes:
  calibrate  Run calibration seeds 201..205 (n = 5) before freezing.
  freeze     Emit FREEZE-SPEC.json locking SHA-256s of PROTOCOL.md, models.py, run_lab.py, score_lab.py.
  heldout    Verify FREEZE-SPEC.json SHA-256s, then execute disjoint held-out seeds 30001..30020 (n = 20).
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
    "run_lab.py",
    "score_lab.py",
)

CALIBRATION_SEEDS: tuple[int, ...] = tuple(range(201, 206))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(30001, 30021))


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
        "study_id": "transformer-attention-dynamics-lab-v1",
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
    import torch  # noqa: E402
    import models  # noqa: E402
    import score_lab  # noqa: E402

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    trials: list[dict[str, Any]] = []
    for seed in seeds:
        trials.extend(models.run_all_arms_for_seed(seed))
    elapsed = round(time.monotonic() - t0, 3)

    arm_ids = (
        [c.arm_id for c in models.TRACK_A_ARMS]
        + [c.arm_id for c in models.TRACK_B_ARMS]
        + [c.arm_id for c in models.TRACK_C_ARMS]
    )
    payload: dict[str, Any] = {
        "schema_version": 1,
        "study_id": "transformer-attention-dynamics-lab-v1",
        "mode": mode,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "executed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_sha": git_head_sha(),
        "freeze_spec_sha256": freeze_sha,
        "python_version": platform.python_version(),
        "torch_version": str(torch.__version__),
        "seed_count": len(seeds),
        "seeds": list(seeds),
        "arms": arm_ids,
        "wall_seconds": elapsed,
        "trials": trials,
    }
    payload["summary"] = score_lab.score_payload(payload)
    out_name = "calibration_results.json" if mode == "calibrate" else "heldout_results.json"
    out_path = RESULTS_DIR / out_name
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Transformer Attention Dynamics Lab Runner")
    parser.add_argument("mode", choices=("calibrate", "freeze", "heldout"))
    args = parser.parse_args(argv)

    if args.mode == "freeze":
        spec = write_freeze_spec()
        print(json.dumps({"status": "frozen", "freeze_sha256": sha256_file(FREEZE_PATH), "spec": spec}, indent=2))
        return 0
    if args.mode == "calibrate":
        payload = run_cohort("calibrate", CALIBRATION_SEEDS, None)
        print(json.dumps(payload["summary"], indent=2))
        return 0

    _, freeze_sha = verify_freeze_spec()
    payload = run_cohort("heldout", HELDOUT_SEEDS, freeze_sha)
    print(json.dumps(payload["summary"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
