#!/usr/bin/env python3
"""Verification tests for multipolar-airgap-bootstrap (`python3 -B -O` safe, no bare asserts)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

LAB_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(LAB_DIR))
import run_bootstrap_phase_lab as lab  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def main() -> int:
    spec = lab.verify_freeze()
    require(lab.SUMMARY_PATH.exists(), "results/phase_summary.json missing")
    summary = json.loads(lab.SUMMARY_PATH.read_text(encoding="utf-8"))
    require(summary["overall_certification"] == "NEVER_CERTIFIED_BY_FINITE_LOGS", "missing boundary lock")
    require(summary["sha256"] == spec["sha256"], "sha256 record mismatch")

    # Determinism check across two arms
    arms = lab.build_arms(spec)
    a0_1 = lab.simulate_episode(arms[0], 86101)
    a0_2 = lab.simulate_episode(arms[0], 86101)
    require(a0_1 == a0_2, "non-deterministic Arm0 replay")
    a1_1 = lab.simulate_episode(arms[1], 86101)
    a1_2 = lab.simulate_episode(arms[1], 86101)
    require(a1_1 == a1_2, "non-deterministic Arm1 replay")

    print(f"MAB1 test_lab.py PASS (all_passed={summary['all_passed']}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
