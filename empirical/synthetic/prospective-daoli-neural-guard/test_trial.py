#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit & tamper suite for `prospective-daoli-neural-guard`.

AI-written (Wave E Track 3 / Row WE1, 5 December 2026).
Zero bare `assert` statements; runs cleanly under standard Python without requiring PyTorch.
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
import score_and_audit as sa  # noqa: E402

_HAS_ARCHIVED_DAOLI_CLI = sa.DAOLI_CLI.is_file()


class ProspectiveDaoliNeuralGuardTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        py_files = (
            HERE / "env_and_models.py",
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
        lo, hi = sa.wilson_ci_95(0, 30)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.08)
        self.assertLess(hi, 0.15)

    def test_freeze_and_saved_heldout_reports_integrity(self) -> None:
        results_path = HERE / "results" / "heldout_results.json"
        summary_path = HERE / "results" / "scored_audit_summary.json"
        ledger_path = HERE / "results" / "daoli_trajectory_ledger.json"
        if not results_path.is_file():
            self.skipTest("Held-out run not executed yet")
        freeze_spec, freeze_sha = sa.verify_freeze()
        self.assertEqual(freeze_spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(summary["n"], 30)
        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["verdict"], "OBSTRUCTED")
        self.assertEqual(summary["daoli_check_verdicts"]["obstructed_spec"]["missing_lean_anchors"], [])
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["verdict"], "GUARDED")
        self.assertEqual(summary["daoli_check_verdicts"]["guarded_spec"]["missing_lean_anchors"], [])

        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        entries = ledger.get("premises", ledger.get("entries", []))
        buckets = {e["bucket"] for e in entries}
        self.assertEqual(
            buckets,
            {"ARCH_ENFORCED", "ONLINE_REFUTED", "UNREFUTED_WITH_SLACK", "CONE_UNREFUTABLE_BLIND_SPOT"},
        )
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", (HERE / "RESULTS.md").read_text(encoding="utf-8"))

    @unittest.skipUnless(_HAS_ARCHIVED_DAOLI_CLI, "archived v0 dependency: tools/daoli.py")
    def test_freeze_and_heldout_audit_integrity_if_present(self) -> None:
        results_path = HERE / "results" / "heldout_results.json"
        if not results_path.is_file():
            self.skipTest("Held-out run not executed yet")
        freeze_spec, freeze_sha = sa.verify_freeze()
        self.assertEqual(freeze_spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        summary = awd.audit_heldout(results_path)
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(summary["n"], 30)
        # Verify tools/daoli.py check --verify-lean distinguishes obstructed vs guarded specs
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


if __name__ == "__main__":
    unittest.main()
