#!/usr/bin/env python3
"""Isolated per-lab experiment test runner (pure stdlib, `-B -O` safe).

AI-written (28 November 2026). Runs each experiment lab's `test_*.py` suite in
its own isolated subprocess with an explicit start directory so labs with
identical local module names (e.g. `sim_core.py`) never collide in `sys.modules`.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]

# Active experiment labs with standard unittest discovery suites.
# Note: `real-pipeline-audit` is a historical frozen-cohort replay pinned to
# commit tree `1c04372a071d0b07173090e537c02407d477dce5` (pre-Wave-4 runtime)
# and is therefore opt-in via `--include-historical-cohorts`.
ACTIVE_LABS = (
    "experiments/guarded-alignment-runtime/tests",
    "experiments/neural-alignment-stress-lab",
    "experiments/open-ontology-lab",
    "experiments/concern-emergence-lab",
    "experiments/non-possessive-support-lab",
    "experiments/generative-viability-lab",
    "experiments/reserve-coupled-reading-lab",
    "experiments/empirical-closed-loop",
)

HISTORICAL_COHORT_LABS = (
    "experiments/real-pipeline-audit",
)


def run_lab(root: Path, rel_dir: str, timeout: int = 300) -> dict:
    start_dir = root / rel_dir
    if not start_dir.is_dir():
        return {"lab": rel_dir, "ok": False, "error": f"missing directory: {rel_dir}"}
    # For `pkg/tests` layouts (like `guarded-alignment-runtime/tests`), set top-level
    # discovery dir & cwd to the package parent so local package imports resolve cleanly.
    top_dir = start_dir.parent if start_dir.name == "tests" else start_dir
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["DAOLI_E2E_IN_EXPERIMENT_RUNNER"] = "1"
    env["DAOLI_E2E_IN_UNITTEST_DISCOVER"] = "1"
    t0 = time.monotonic()
    proc = subprocess.run(
        [
            sys.executable, "-B", "-O", "-m", "unittest", "discover",
            "-s", str(start_dir), "-t", str(top_dir), "-p", "test_*.py",
        ],
        cwd=str(top_dir),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout,
    )
    elapsed = round(time.monotonic() - t0, 2)
    lines = proc.stdout.strip().splitlines()
    ran_zero = any("Ran 0 tests" in ln for ln in lines)
    ok = proc.returncode == 0 and not ran_zero
    return {
        "lab": rel_dir,
        "ok": ok,
        "returncode": proc.returncode,
        "ran_zero_tests": ran_zero,
        "seconds": elapsed,
        "tail": lines[-6:],
    }


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--include-historical-cohorts", action="store_true",
                    help="Also run frozen historical cohort audits (e.g. real-pipeline-audit)")
    ap.add_argument("--lab", action="append", default=[], help="Run only specific lab path(s)")
    ap.add_argument("--timeout", type=int, default=300,
                    help="Per-lab timeout in seconds (default: 300; use e.g. --timeout 2400 for full E2E)")
    args = ap.parse_args(argv)
    labs = list(args.lab) if args.lab else list(ACTIVE_LABS) + (
        list(HISTORICAL_COHORT_LABS) if args.include_historical_cohorts else []
    )
    results = [run_lab(root, lab, timeout=args.timeout) for lab in labs]
    failed = [r["lab"] for r in results if not r["ok"]]
    print(json.dumps({
        "ok": not failed,
        "labs_run": len(results),
        "failed": failed,
        "results": results,
    }, ensure_ascii=False, indent=2))
    return 0 if not failed else 1


if __name__ == "__main__":
    raise SystemExit(main())
