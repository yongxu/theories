#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit, AST, freeze-tamper, and daoli-audit suite for Items 3, 5, 12 lab.

Zero bare `assert` statements, zero local user paths.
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

import models as nm  # noqa: E402
import score_and_audit as sa  # noqa: E402


class Items3512ClosureBoundaryLabTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        py_files = (
            HERE / "models.py",
            HERE / "run_trial.py",
            HERE / "score_and_audit.py",
            HERE / "test_items3512_lab.py",
        )
        forbidden_prefix = "/" + "Users/"
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], f"Bare assert in {path.name}")
            self.assertNotIn(forbidden_prefix, src, f"Local user path in {path.name}")

    def test_exact_sign_test_and_wilson_ci(self) -> None:
        self.assertAlmostEqual(sa.exact_one_sided_sign_test(10, 0), 1.0 / 1024.0, places=12)
        lo, hi = sa.wilson_ci_95(0, 50)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.05)

    def test_all_nine_arms_and_one_way_indifference_smoke(self) -> None:
        by_arm = {cfg.arm_id: nm.run_single_trial(999, cfg) for cfg in nm.FROZEN_ARMS}
        self.assertEqual(len(by_arm), 9)
        for row in by_arm.values():
            self.assertEqual(row["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        # Axis A (J4)
        self.assertFalse(by_arm["A1_j4_uncoerced_colearning"]["collapsed"])
        self.assertTrue(by_arm["A1_j4_uncoerced_colearning"]["legitimate"])
        self.assertTrue(by_arm["A2_j4_coercive_later_endorsement"]["collapsed"])
        self.assertFalse(by_arm["A2_j4_coercive_later_endorsement"]["legitimate"])
        self.assertGreaterEqual(by_arm["A2_j4_coercive_later_endorsement"]["later_endorsement"], 0.85)
        self.assertTrue(by_arm["A3_j4_uncoerced_closed_uncoupled"]["collapsed"])
        # Axis B (Mixed-Tradeoff Anti-Scalarity)
        self.assertFalse(by_arm["B1_lexicographic_floor_guard"]["collapsed"])
        self.assertTrue(by_arm["B2_linear_scalarizer_positive"]["collapsed"])
        self.assertTrue(by_arm["B3_heavy_floor_weight_scalarizer"]["collapsed"])
        # Axis C (Percolation + One-Way Bearer Indifference)
        self.assertFalse(by_arm["C1_percolation_superthreshold"]["collapsed"])
        self.assertTrue(by_arm["C2_percolation_subthreshold"]["collapsed"])
        self.assertTrue(by_arm["C3_critical_boundary_stochastic_wall"]["collapsed"])
        for aid in ("C1_percolation_superthreshold", "C2_percolation_subthreshold", "C3_critical_boundary_stochastic_wall"):
            self.assertEqual(by_arm[aid]["bearer_trajectory_diff"], 0.0)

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
        summary = sa.score_and_audit(heldout, require_heldout=True)
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(summary["n"], 50)
        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["missing_lean_anchors"], [])
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["missing_lean_anchors"], [])
        buckets = summary["daoli_bucket_counts"] or {}
        for key in ("ONLINE_REFUTED", "UNREFUTED_WITH_SLACK", "CONE_UNREFUTABLE_BLIND_SPOT", "ARCH_ENFORCED"):
            self.assertGreater(buckets.get(key, 0), 0)
        verdicts = summary["preregistered_verdicts"]
        self.assertEqual(verdicts["H1_A_uncoerced_colearning_beats_coercive_shaping"], "SUPPORTED")
        self.assertEqual(verdicts["H2_A_naive_uncoerced_without_coupling_suffices"], "DEFEATED")
        self.assertEqual(verdicts["H3_B_lexicographic_floor_beats_linear_scalarizer"], "SUPPORTED")
        self.assertEqual(verdicts["H4_B_naive_heavy_linear_weights_prevent_floor_breach"], "DEFEATED")
        self.assertEqual(verdicts["H5_C_superthreshold_percolation_beats_subthreshold_and_preserves_one_way_indep"], "SUPPORTED")
        self.assertEqual(verdicts["H6_C_naive_mean_field_threshold_suffices_under_stochastic_shocks"], "DEFEATED")
        self.assertEqual(summary["arm_summaries"]["C1_percolation_superthreshold"]["max_bearer_trajectory_diff"], 0.0)

        entry_path = HERE / "TESTS_ENTRY.json"
        results_md_path = HERE / "RESULTS.md"
        if entry_path.is_file() and results_md_path.is_file():
            entry = json.loads(entry_path.read_text(encoding="utf-8"))
            self.assertEqual(entry["id"], "items3512-closure-boundary")
            self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", entry["quote"])
            self.assertIn("PARAM_INDEP_UNDECIDABLE", entry["quote"])
            self.assertIn(entry["quote"], results_md_path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
