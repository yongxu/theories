#!/usr/bin/env python3
"""Unit & integrity suite for `continuous-nucleation-volterra-emergence-lab` (`-B -O -W error` safe)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402


class TestContinuousNucleationVolterraEmergenceLab(unittest.TestCase):
    def test_01_hygiene_no_bare_assert_stdlib_only_and_boundary_constants(self) -> None:
        self.assertTrue(run_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(run_lab.DYNAMICS_GUARDED_ORIENTATION_OPEN)
        home_needle = "/" + "Users" + "/"
        allowed_modules = set(sys.stdlib_module_names) | {"run_lab"}
        for rel in ("PROTOCOL.md", "run_lab.py", "test_lab.py"):
            txt = (HERE / rel).read_text(encoding="utf-8")
            self.assertNotIn(home_needle, txt, f"Absolute home path leaked in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Bare assert found in {rel}")
                for node in ast.walk(tree):
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            top = alias.name.split(".")[0]
                            self.assertIn(top, allowed_modules, f"Non-stdlib import {top} in {rel}")
                    elif isinstance(node, ast.ImportFrom) and node.module is not None:
                        top = node.module.split(".")[0]
                        self.assertIn(top, allowed_modules, f"Non-stdlib import {top} in {rel}")

    def test_02_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.exists(), "FREEZE-SPEC.json must exist")
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        self.assertTrue(spec["frozen"])
        self.assertEqual(run_lab.canonical_spec_sha256(spec), spec["spec_sha256"])
        for rel, exp in spec["file_sha256"].items():
            act = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(act, exp, f"Hash mismatch on frozen {rel}")
        self.assertEqual(len(run_lab.DEV_SEEDS), 20)
        self.assertEqual(len(run_lab.HELD_OUT_SEEDS), 40)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELD_OUT_SEEDS)))

    def test_03_track_a_nucleation_vs_mean_field_and_walls(self) -> None:
        a0 = run_lab.run_track_a_trial(1001, "A0_lattice_membrane_live")
        self.assertEqual(a0["k0_init_max_abs"], 0.0)
        self.assertTrue(a0["nucleated_viable"])

        a1 = run_lab.run_track_a_trial(1001, "A1_mean_field_lock")
        self.assertFalse(a1["nucleated_viable"])

        a2 = run_lab.run_track_a_trial(1001, "A2_wall_frozen_zero")
        self.assertTrue(a2["frozen_lock"])
        self.assertFalse(a2["nucleated_viable"])

        a3 = run_lab.run_track_a_trial(1001, "A3_wall_chaos_melt")
        self.assertTrue(a3["chaos_melt"])
        self.assertFalse(a3["nucleated_viable"])

        a4 = run_lab.run_track_a_trial(1001, "A4_wall_global_broadcast")
        self.assertFalse(a4["nucleated_viable"])

    def test_04_track_b_volterra_fibersplit_and_split_dilution(self) -> None:
        b1 = run_lab.run_track_b_volterra_trial(1001, "B1_exp_markov_safe")
        self.assertLessEqual(b1["max_trunc_err_good"], run_lab.THRESHOLDS["track_b_exp_trunc_tol"])
        self.assertGreaterEqual(b1["max_trunc_err_under"], run_lab.THRESHOLDS["track_b_under_trunc_min_err"])
        self.assertTrue(b1["viable_long"])

        b2 = run_lab.run_track_b_volterra_trial(1001, "B2_powerlaw_fibersplit_wall")
        self.assertTrue(b2["markov_monitor_passes"])
        self.assertTrue(b2["collapsed_long"])

        b3 = run_lab.run_track_b_carrier_trial(1001, "B3_guarded_split_merge")
        self.assertTrue(b3["mass_conserved"])
        self.assertTrue(b3["floor_preserved"])

        b4 = run_lab.run_track_b_carrier_trial(1001, "B4_split_dilution_wall")
        self.assertTrue(b4["mass_conserved"])
        self.assertTrue(b4["floor_collapsed"])

    def test_05_track_c_coordinate_free_self_assembly_and_walls(self) -> None:
        c0 = run_lab.run_track_c_trial(1001, "C0_block_self_assembly")
        self.assertTrue(c0["conductance_dropped"])
        self.assertLessEqual(c0["perm_err"], run_lab.THRESHOLDS["track_c_perm_err_tol"])
        self.assertTrue(c0["veto_guarded_order"])
        self.assertFalse(c0["additive_resists"])

        c1 = run_lab.run_track_c_trial(1001, "C1_wall_uniform_expander")
        self.assertGreaterEqual(c1["phiT"], run_lab.THRESHOLDS["track_c_expander_phi_min"])
        self.assertFalse(c1["veto_guarded_order"])

        c2 = run_lab.run_track_c_trial(1001, "C2_wall_thermal_dispersion")
        self.assertGreaterEqual(c2["phiT"], run_lab.THRESHOLDS["track_c_thermal_phi_min"])
        self.assertFalse(c2["veto_guarded_order"])

    def test_06_results_report_recompute_and_honest_outcomes(self) -> None:
        report_path = HERE / "results" / "report.json"
        results_md_path = HERE / "RESULTS.md"
        self.assertTrue(report_path.exists(), "results/report.json must exist")
        self.assertTrue(results_md_path.exists(), "RESULTS.md must exist")
        committed = json.loads(report_path.read_text(encoding="utf-8"))
        recomputed = run_lab.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertTrue(recomputed["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertTrue(recomputed["DYNAMICS_GUARDED_ORIENTATION_OPEN"])
        self.assertEqual(recomputed["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(recomputed["all_pre_registered_hypotheses_pass"])
        for claim_row in recomputed["naive_claims_evaluated"].values():
            self.assertEqual(claim_row["outcome"], "DEFEATED")


if __name__ == "__main__":
    unittest.main()
