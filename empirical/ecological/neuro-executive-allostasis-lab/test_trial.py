#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit, AST, freeze-tamper, and daoli-audit suite for N8-N10.

AI-written (7 December 2026, Row NCD3). Zero bare `assert` statements.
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

_HAS_ARCHIVED_DAOLI_CLI = sa.DAOLI_CLI.is_file()


class NeuroExecutiveAllostasisLabTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        py_files = (HERE / "models.py", HERE / "run_trial.py", HERE / "score_and_audit.py", HERE / "audit_with_daoli.py", HERE / "test_trial.py")
        forbidden_prefix = "/" + "Users/"
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], f"Bare assert in {path.name}")
            self.assertNotIn(forbidden_prefix, src, f"Local user path in {path.name}")

    def test_exact_sign_test_and_wilson_ci(self) -> None:
        self.assertAlmostEqual(sa.exact_one_sided_sign_test(10, 0), 1.0 / 1024.0, places=12)
        self.assertAlmostEqual(sa.exact_one_sided_sign_test(0, 0), 1.0, places=12)
        lo, hi = sa.wilson_ci_95(0, 50)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.05)

    def test_three_mechanisms_deterministic_smoke(self) -> None:
        by_arm = {cfg.arm_id: nm.run_single_trial(999, cfg) for cfg in nm.FROZEN_ARMS}
        self.assertEqual(len(by_arm), 15)
        for row in by_arm.values():
            self.assertEqual(row["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(nm.run_single_trial(999, nm.FROZEN_ARMS[1]), by_arm["N8_cls_interleaved_anchored_replay"])
        self.assertFalse(by_arm["N8_cls_interleaved_anchored_replay"]["collapsed"])
        self.assertFalse(by_arm["N8_single_net_external_interleaved"]["collapsed"])
        self.assertTrue(by_arm["N8_single_net_sequential_overwrite"]["collapsed"])
        self.assertTrue(by_arm["N8_stale_unanchored_self_replay"]["collapsed"])
        self.assertFalse(by_arm["N9_pbwm_calibrated_evc_viable"]["collapsed"])
        self.assertTrue(by_arm["N9_pbwm_always_open_gate"]["collapsed"])
        self.assertTrue(by_arm["N9_evc_max_effort_overcontrol"]["collapsed"])
        self.assertFalse(by_arm["N10_predictive_allostasis_duty_cycled"]["collapsed"])
        self.assertTrue(by_arm["N10_reactive_homeostasis_lag"]["collapsed"])
        self.assertTrue(by_arm["N10_chronic_allostatic_overload"]["collapsed"])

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

    def test_freeze_and_saved_heldout_reports_integrity(self) -> None:
        heldout = sa.RESULTS_DIR / "heldout_results.json"
        summary_path = sa.RESULTS_DIR / "scored_audit_summary.json"
        ledger_path = sa.RESULTS_DIR / "daoli_trajectory_ledger.json"
        if not heldout.is_file():
            self.skipTest("heldout_results.json not generated yet")
        freeze_spec, freeze_sha = sa.verify_freeze()
        self.assertEqual(freeze_spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(summary["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(summary["n"], 50)
        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["missing_lean_anchors"], [])
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["missing_lean_anchors"], [])
        buckets = summary["daoli_bucket_counts"] or {}
        for key in ("ONLINE_REFUTED", "UNREFUTED_WITH_SLACK", "CONE_UNREFUTABLE_BLIND_SPOT", "ARCH_ENFORCED"):
            self.assertGreater(buckets.get(key, 0), 0)
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", (HERE / "RESULTS.md").read_text(encoding="utf-8"))

    @unittest.skipUnless(_HAS_ARCHIVED_DAOLI_CLI, "archived v0 dependency: tools/daoli.py")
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
        for key in ("ONLINE_REFUTED", "UNREFUTED_WITH_SLACK", "CONE_UNREFUTABLE_BLIND_SPOT", "ARCH_ENFORCED"):
            self.assertGreater(buckets.get(key, 0), 0)


if __name__ == "__main__":
    unittest.main()
