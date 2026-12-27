#!/usr/bin/env python3
"""Unit tests for empirical/harness_self_check.py (zero-dep, -O safe)."""

from __future__ import annotations

import builtins
import json
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from empirical import harness_self_check as hsc


def _good_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    if case.get("qnew") == case.get("qold"):
        return {"ok": False, "verdict": "INVALID_NON_STRICT_REFINEMENT"}
    extras = case.get("extra_observers") or {}
    for k in extras:
        if k in hsc.DEFAULT_RESERVED_KEYS:
            raise ValueError(f"reserved observer key shadow: {k}")
    return {"ok": True, "verdict": "PASS"}


def _buggy_identity_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    # Mirrors q14-prospective-qold-benchmark-v2 evaluator.py defect:
    # silently accepts qnew := qold.
    return {"ok": True, "verdict": "PASS"}


def _buggy_collision_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    # Mirrors q14-prospective-qold-benchmark-v2 extra_observers overwrite bug.
    merged = dict(case)
    merged.update(case.get("extra_observers") or {})
    return {"ok": True, "verdict": "PASS", "seen_label": merged.get("label")}


def _good_safe_builtins() -> dict[str, Any]:
    return {
        "__build_class__": builtins.__build_class__,
        "Exception": builtins.Exception,
        "super": builtins.super,
        "object": builtins.object,
    }


def _bad_safe_builtins_no_build_class() -> dict[str, Any]:
    # Mirrors Q11-REAL-OSS-V1 verifier.py SAFE_BUILTINS omitting __build_class__.
    return {
        "Exception": builtins.Exception,
        "super": builtins.super,
        "object": builtins.object,
    }


class TestHarnessSelfCheck(unittest.TestCase):
    def setUp(self) -> None:
        self.sample_case: dict[str, Any] = {
            "qold": ("a", "a"),
            "qnew": ("a", "b"),
            "pred_qold": (0, 0),
            "pred_qnew": (0, 1),
            "label": 1,
            "extra_observers": {"aux": (1, 0)},
        }

    def test_identity_refinement_trap_rejects_bad_and_accepts_good(self) -> None:
        good = hsc.check_identity_refinement_trap(
            _good_evaluator, sample_case=self.sample_case
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.failures, ())

        bad = hsc.check_identity_refinement_trap(
            _buggy_identity_evaluator, sample_case=self.sample_case
        )
        self.assertFalse(bad.passed)
        self.assertTrue(any("qnew := qold" in f for f in bad.failures))

    def test_identity_refinement_trap_handles_missing_qold_key(self) -> None:
        res = hsc.check_identity_refinement_trap(
            _good_evaluator, sample_case={"qnew": 1}
        )
        self.assertFalse(res.passed)
        self.assertTrue(any("missing qold_key" in f for f in res.failures))

    def test_reserved_observer_collision_trap(self) -> None:
        good = hsc.check_reserved_observer_collision_trap(
            _good_evaluator, sample_case=self.sample_case
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["accepted_collisions"], [])

        bad = hsc.check_reserved_observer_collision_trap(
            _buggy_collision_evaluator, sample_case=self.sample_case
        )
        self.assertFalse(bad.passed)
        self.assertEqual(
            bad.details["accepted_collisions"], list(hsc.DEFAULT_RESERVED_KEYS)
        )

    def test_safe_builtins_smoke_catches_missing_build_class(self) -> None:
        good = hsc.check_safe_builtins_smoke(_good_safe_builtins())
        self.assertTrue(good.passed)
        self.assertEqual(good.details["snippet_results"]["custom_exception_class"], "OK")
        self.assertEqual(good.details["snippet_results"]["plain_class_and_closure"], "OK")

        bad = hsc.check_safe_builtins_smoke(_bad_safe_builtins_no_build_class())
        self.assertFalse(bad.passed)
        self.assertTrue(any("__build_class__" in f for f in bad.failures))
        self.assertEqual(
            bad.details["snippet_results"]["custom_exception_class"],
            "ERR:NameError",
        )

    def test_column_balance_shortcut_detects_pc_4_to_0_and_control_cue(self) -> None:
        # Balanced rows pass
        balanced = [
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 1, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 0, "pc": 1},
            {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
        ]
        good = hsc.check_column_balance_shortcut(
            balanced, probe_columns=("pa", "pb", "pc")
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["constant_columns"], [])
        self.assertFalse(good.details["uniform_cue_leakage"])

        # Mirrors q14-genesis-v2 track_b_open pc=4:0 zero-output shortcut
        # AND 100% uniform-row control cue.
        shortcut_rows = [
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "control", "pa": 0, "pb": 0, "pc": 0},
            {"kind": "control", "pa": 1, "pb": 1, "pc": 1},
        ]
        bad = hsc.check_column_balance_shortcut(
            shortcut_rows, probe_columns=("pa", "pb", "pc")
        )
        self.assertFalse(bad.passed)
        self.assertEqual(bad.details["constant_columns"], ["pc"])
        self.assertTrue(bad.details["uniform_cue_leakage"])
        self.assertEqual(bad.details["control_uniform_fraction"], "1")
        self.assertEqual(bad.details["twin_uniform_fraction"], "0")

    def test_run_all_checks_zero_floats_and_cli_self_test(self) -> None:
        report = hsc.run_all_checks(
            evaluate_fn=_good_evaluator,
            sample_case=self.sample_case,
            safe_builtins=_good_safe_builtins(),
            rows=[
                {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
                {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
                {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
                {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
            ],
            probe_columns=("pa", "pb", "pc"),
        )
        self.assertTrue(report["overall_ok"])
        self.assertEqual(report["pass_fraction"], "1")
        hsc._ensure_no_floats(report)

        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(REPO_ROOT / "empirical/harness_self_check.py"), "--self-test"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        parsed = json.loads(proc.stdout)
        self.assertTrue(parsed["overall_ok"])
        self.assertEqual(parsed["passed_count"], 4)
        self.assertEqual(parsed["total_count"], 4)


if __name__ == "__main__":
    unittest.main()
