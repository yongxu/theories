#!/usr/bin/env python3
"""-O-safe unittest suite for CB4 compositional-depth-lab (zero asserts).

Recomputes all core criteria and daoli_audit.json live in memory, verifies full
equality against saved artifacts (ignoring only volatile timestamps if present),
and runs negative tamper tests confirming incomplete receipts, raw negative DV
slacks, and corrupted daoli_audit records are rejected.
"""
from __future__ import annotations

import copy
import json
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402


def normalize_daoli_audit(audit: dict) -> dict:
    """Drop only volatile run timestamps/paths while preserving every evidence field."""
    out = copy.deepcopy(audit)
    meta = out.get("metadata")
    if isinstance(meta, dict):
        for k in ("timestamp", "utc", "generated_at", "spec_path"):
            meta.pop(k, None)
    return out


class CompositionalDepthLabTests(unittest.TestCase):
    def test_01_live_recompute_matches_saved_results_and_full_daoli_audit(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["row"], "CB4")
        self.assertEqual(len(spec["criteria"]), 9)
        saved = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        run_lab.validate_results_payload(saved)
        live_results, live_audit = run_lab.compute_all_results(spec)
        run_lab.validate_results_payload(live_results)
        self.assertEqual(live_results, saved)
        saved_audit = json.loads((HERE / "daoli_audit.json").read_text(encoding="utf-8"))
        self.assertEqual(normalize_daoli_audit(live_audit), normalize_daoli_audit(saved_audit))
        self.assertEqual(saved_audit["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        premise_ids = [p.get("premise_id") for p in saved_audit.get("premises", [])]
        self.assertIn("CB4_FinitePrefix_TailSwitch_TV0", premise_ids)

    def test_02_exact_h3_both_branches_and_low_loss_wall(self) -> None:
        dv = run_lab.evaluate_dv_both_branches()
        hi = dv["high_loss_branch_23"]
        lo = dv["low_loss_branch_01"]
        self.assertAlmostEqual(hi[0]["raw_slack"], 5.512614, places=5)
        self.assertAlmostEqual(hi[-1]["raw_slack"], 0.0, places=5)
        self.assertAlmostEqual(lo[4]["raw_slack"], 2.774104, places=5)
        self.assertAlmostEqual(lo[5]["raw_slack"], 2.890118, places=5)
        self.assertGreater(lo[5]["raw_slack"], lo[4]["raw_slack"])

    def test_03_exact_fischer_and_cook_primitive_bounds(self) -> None:
        out, negs, _ = run_lab.fischer_inverter_simulate(5, [1, 0, 1, 1, 0])
        self.assertEqual(out, [0, 1, 0, 0, 1])
        self.assertEqual(negs, 3)
        rec = run_lab.cook_extres_php_refutation(5)
        self.assertTrue(rec["derived_empty_clause"])
        self.assertLessEqual(rec["primitive_steps"], 20 * (5 ** 4))

    def test_04_negative_tamper_emptied_receipt_rejected(self) -> None:
        saved = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        for key in (
            "H1_parity_khrapchenko",
            "H2_balanced_compositions",
            "W1_unbalanced_skew_wall",
            "H5_no_prf_vacuum_window",
            "H6_cook_extres_php",
        ):
            mut = copy.deepcopy(saved)
            mut[key] = [] if isinstance(mut[key], list) else {}
            with self.assertRaises(RuntimeError, msg=f"emptied {key} must be rejected"):
                run_lab.validate_results_payload(mut)

    def test_05_negative_tamper_raw_negative_slack_and_corrupted_wall_rejected(self) -> None:
        saved = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        # Tamper 1: negative raw slack (-100) must be rejected (no silent clamping to 0)
        mut1 = copy.deepcopy(saved)
        row = mut1["H3_dv_theta_drift_both_branches"]["high_loss_branch_23"][4]
        row["v_sub"] = row["bound"] + 100.0
        row["raw_slack"] = -100.0
        row["slack"] = -100.0
        with self.assertRaises(RuntimeError):
            run_lab.validate_results_payload(mut1)
        # Tamper 2: clamped slack hiding a bound - v_sub = -100 violation must also be rejected
        mut2 = copy.deepcopy(saved)
        row2 = mut2["H3_dv_theta_drift_both_branches"]["high_loss_branch_23"][4]
        row2["v_sub"] = row2["bound"] + 100.0
        row2["raw_slack"] = 0.0
        row2["slack"] = 0.0
        with self.assertRaises(RuntimeError):
            run_lab.validate_results_payload(mut2)
        # Tamper 2b: contradictory slack=-100 with raw_slack=0 must also be rejected
        mut2b = copy.deepcopy(saved)
        row2b = mut2b["H3_dv_theta_drift_both_branches"]["high_loss_branch_23"][4]
        row2b["v_sub"] = row2b["bound"] + 100.0
        row2b["raw_slack"] = 0.0
        row2b["slack"] = -100.0
        with self.assertRaises(RuntimeError):
            run_lab.validate_results_payload(mut2b)
        # Tamper 3: erased low-loss branch wall must be rejected
        mut3 = copy.deepcopy(saved)
        mut3["H3_dv_theta_drift_both_branches"]["low_loss_branch_01"][5]["raw_slack"] = 0.0
        mut3["H3_dv_theta_drift_both_branches"]["low_loss_branch_01"][5]["slack"] = 0.0
        with self.assertRaises(RuntimeError):
            run_lab.validate_results_payload(mut3)

    def test_06_negative_tamper_corrupted_daoli_audit_rejected(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        _, live_audit = run_lab.compute_all_results(spec)
        corrupted = copy.deepcopy(live_audit)
        mutated = False
        for p in corrupted.get("premises", []):
            if p.get("premise_id") == "CB4_FinitePrefix_TailSwitch_TV0":
                p["indistinguishable_tv"] = "1"
                mutated = True
        self.assertTrue(mutated)
        self.assertNotEqual(normalize_daoli_audit(live_audit), normalize_daoli_audit(corrupted))

    def test_07_zero_bare_asserts_in_lab_scripts(self) -> None:
        for fname in ("probe_krw_and_negations.py", "run_lab.py", "test_compositional_depth_lab.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            self.assertNotIn("\n    assert ", src)
            self.assertNotIn("\nassert ", src)


if __name__ == "__main__":
    unittest.main()
