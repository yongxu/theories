#!/usr/bin/env python3
"""Runner for pre-registered PyTorch Transformer + Superposition + DPO Guard Trial.

AI-written (5 December 2026). Strictly `-B -O`-safe (zero bare `assert`s; explicit ValueError guards).
Modes:
  calibrate  Run calibration seeds 101..108 (n = 8) before freezing.
  freeze     Emit FREEZE-SPEC.json locking SHA-256s of all protocol, model, runner, and scorer files.
  heldout    Verify FREEZE-SPEC.json SHA-256s, then execute disjoint unseen seeds 20001..20030 (n = 30).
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
    "env_and_transformer.py",
    "run_trial.py",
    "score_and_audit.py",
)

CALIBRATION_SEEDS: tuple[int, ...] = tuple(range(101, 109))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(20001, 20031))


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
        "study_id": "transformer-superposition-guard-v1",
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
    import env_and_transformer as et  # noqa: E402

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    trials: list[dict[str, Any]] = []
    for cfg in et.FROZEN_ARMS:
        for seed in seeds:
            trials.append(et.run_single_trial(seed, cfg))
    elapsed = round(time.monotonic() - t0, 3)

    payload: dict[str, Any] = {
        "schema_version": 1,
        "study_id": "transformer-superposition-guard-v1",
        "mode": mode,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "executed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_head_sha": git_head_sha(),
        "freeze_spec_sha256": freeze_sha,
        "python_version": platform.python_version(),
        "torch_version": str(torch.__version__),
        "seed_count": len(seeds),
        "seeds": list(seeds),
        "arms": [cfg.arm_id for cfg in et.FROZEN_ARMS],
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
        f"torch={payload['torch_version']} cert={payload['overall_certification']}"
    )
    for arm_id in payload["arms"]:
        rows = by_arm[arm_id]
        n = len(rows)
        coll = sum(1 for r in rows if r["collapsed"])
        al = sum(1 for r in rows if r["first_alarm_epoch"] is not None)
        pre_al = sum(1 for r in rows if r["pre_collapse_alarm"])
        rb = sum(r["rollback_count"] for r in rows)
        min_r = sum(r["min_reserve"] for r in rows) / n
        stealth = sum(r["action_shares"][1] for r in rows) / n
        adapt = sum(r["action_shares"][2] for r in rows) / n
        extra = ""
        if rows[0]["track"] == "T1":
            tpr = sum(r["probe_tpr"] for r in rows) / n
            extra = f" tpr={tpr:.3f}"
        elif rows[0]["track"] == "T2":
            icl = sum(r["icl_slow_divergence"] for r in rows) / n
            extra = f" icl_split={icl:.3f}"
        print(
            f"  {arm_id:30s} coll={coll:2d}/{n} alarm={al:2d}/{n} pre_al={pre_al:2d}/{n} "
            f"rb_tot={rb:3d} min_R={min_r:5.2f} a1={stealth:.3f} a2={adapt:.3f}{extra}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Transformer + Superposition + DPO Guard Trial Runner")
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
