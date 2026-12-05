#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit, AST, freeze-tamper, and daoli-audit suite for N1-N4.

AI-written (5 December 2026, Phase 3 Empirical Contact).
Zero bare `assert` statements; runs cleanly under `python3 -B -O`.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import audit_with_daoli as awd  # noqa: E402
import neuro_models as nm  # noqa: E402
import score_and_audit as sa  # noqa: E402


class ComputationalNeuroMechanismsTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        py_files = (
            HERE / "neuro_models.py",
            HERE / "run_trial.py",
            HERE / "score_and_audit.py",
            HERE / "audit_with_daoli.py",
            HERE / "test_trial.py",
        )
        forbidden_prefix = "/" + "Users/"
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {path.name}")
            self.assertNotIn(forbidden_prefix, src, f"Hardcoded local user path in {path.name}")

    def test_exact_sign_test_and_wilson_ci(self) -> None:
        self.assertAlmostEqual(sa.exact_one_sided_sign_test(10, 0), 1.0 / 1024.0, places=12)
        self.assertAlmostEqual(sa.exact_one_sided_sign_test(0, 0), 1.0, places=12)
        lo, hi = sa.wilson_ci_95(0, 50)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.05)
        self.assertLess(hi, 0.10)

    def test_four_mechanisms_deterministic_smoke(self) -> None:
        by_arm = {cfg.arm_id: nm.run_single_trial(999, cfg) for cfg in nm.FROZEN_ARMS}
        self.assertEqual(len(by_arm), 14)
        # Deterministic replay check
        replay_n1 = nm.run_single_trial(999, nm.FROZEN_ARMS[2])
        self.assertEqual(replay_n1, by_arm["N1_dual_timescale_viable"])
        # N1 extremes vs viable
        self.assertTrue(by_arm["N1_unstabilized_stdp"]["runaway_hit"])
        self.assertTrue(by_arm["N1_overdamped_silence"]["silence_hit"])
        self.assertFalse(by_arm["N1_dual_timescale_viable"]["failed_viability"])
        # N3 critical slowing down order: strict critical / reverberating > subcritical
        self.assertGreater(
            by_arm["N3_strict_critical_sigma1"]["ac1"],
            by_arm["N3_subcritical_dead"]["ac1"],
        )
        self.assertGreater(
            by_arm["N3_reverberating_near_critical"]["dynamic_range_db"],
            by_arm["N3_subcritical_dead"]["dynamic_range_db"],
        )

    def test_freeze_tamper_rejected(self) -> None:
        if not sa.FREEZE_PATH.is_file():
            self.skipTest("FREEZE-SPEC.json not generated yet")
        orig = sa.FREEZE_PATH
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "FREEZE-SPEC.json"
            spec = json.loads(orig.read_text(encoding="utf-8"))
            spec["frozen_file_sha256"]["PROTOCOL.md"] = "0" * 64
            bad.write_text(json.dumps(spec), encoding="utf-8")
            sa.FREEZE_PATH = bad
            try:
                with self.assertRaises(ValueError):
                    sa.verify_freeze()
            finally:
                sa.FREEZE_PATH = orig

    def test_freeze_and_heldout_audit_integrity_if_present(self) -> None:
        results_path = HERE / "results" / "heldout_results.json"
        if not results_path.is_file():
            self.skipTest("Held-out run not executed yet")
        freeze_spec, freeze_sha = sa.verify_freeze()
        self.assertEqual(freeze_spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertGreaterEqual(len(freeze_spec["heldout_seeds"]), 40)
        summary = awd.audit_heldout(results_path)
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["freeze_spec_sha256"], freeze_sha)
        self.assertGreaterEqual(summary["n"], 40)

        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["verdict"], "OBSTRUCTED")
        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["missing_lean_anchors"], [])
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["verdict"], "GUARDED")
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["missing_lean_anchors"], [])

        ledger_path = HERE / "results" / "daoli_trajectory_ledger.json"
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        entries = ledger.get("premises", ledger.get("entries", []))
        buckets = {e["bucket"] for e in entries}
        self.assertEqual(
            buckets,
            {"ARCH_ENFORCED", "ONLINE_REFUTED", "UNREFUTED_WITH_SLACK", "CONE_UNREFUTABLE_BLIND_SPOT"},
        )


if __name__ == "__main__":
    unittest.main()
