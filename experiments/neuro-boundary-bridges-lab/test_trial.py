#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit, AST, freeze-tamper, and daoli-audit suite for N5-N7.

AI-written (7 December 2026, Row NCD2).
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
import models as nm  # noqa: E402
import score_and_audit as sa  # noqa: E402


class NeuroBoundaryBridgesLabTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        py_files = (
            HERE / "models.py",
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

    def test_three_mechanisms_deterministic_smoke(self) -> None:
        by_arm = {cfg.arm_id: nm.run_single_trial(999, cfg) for cfg in nm.FROZEN_ARMS}
        self.assertEqual(len(by_arm), 18)
        for row in by_arm.values():
            self.assertEqual(row["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        # Replay determinism
        replay = nm.run_single_trial(999, nm.FROZEN_ARMS[3])
        self.assertEqual(replay, by_arm["N5_deep_reconsolidation_rewrite"])
        # N5 ABA renewal separation
        self.assertTrue(by_arm["N5_shallow_context_gated_lid"]["aba_renewal_produced"])
        self.assertFalse(by_arm["N5_single_scalar_hysteresis"]["aba_renewal_produced"])
        self.assertFalse(by_arm["N5_deep_reconsolidation_rewrite"]["collapsed"])
        self.assertTrue(by_arm["N5_over_erasure_deficit"]["discrimination_failed"])
        # N6 routing & unexpected uncertainty reset
        self.assertFalse(by_arm["N6_sparse_multiplexed_gated"]["collapsed"])
        self.assertTrue(by_arm["N6_naive_one_to_one_dict"]["collapsed"])
        self.assertGreater(by_arm["N6_ne_reset_threshold_sweep"]["false_resets"], 5)
        # N7 functional walls
        self.assertFalse(by_arm["N7_gnw_unmonitored_local_coord"]["collapsed"])
        self.assertTrue(by_arm["N7_hot_decoupled_blind_meta"]["collapsed"])
        self.assertFalse(by_arm["N7_hot_calibrated_meta"]["collapsed"])
        self.assertTrue(by_arm["N7_hot_deep_tower_drain"]["collapsed"])
        self.assertTrue(by_arm["N7_iit_dense_coupled_cascade"]["collapsed"])
        self.assertFalse(by_arm["N7_iit_modular_residual_viable"]["collapsed"])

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

    def test_heldout_and_daoli_audit_integrity(self) -> None:
        heldout = sa.RESULTS_DIR / "heldout_results.json"
        if not heldout.is_file():
            self.skipTest("heldout_results.json not generated yet")
        summary = awd.audit_heldout(heldout)
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(summary["n"], 50)
        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["missing_lean_anchors"], [])
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["missing_lean_anchors"], [])
        buckets = summary["daoli_bucket_counts"] or {}
        self.assertGreater(buckets.get("ONLINE_REFUTED", 0), 0)
        self.assertGreater(buckets.get("UNREFUTED_WITH_SLACK", 0), 0)
        self.assertGreater(buckets.get("CONE_UNREFUTABLE_BLIND_SPOT", 0), 0)
        self.assertGreater(buckets.get("ARCH_ENFORCED", 0), 0)


if __name__ == "__main__":
    unittest.main()
