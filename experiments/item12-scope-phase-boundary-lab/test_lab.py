#!/usr/bin/env python3
"""Pre-registered unit & integrity suite for `item12-scope-phase-boundary-lab` (`-B -O -W error` safe)."""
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
from sim import (  # noqa: E402
    run_coupling_evolution_trial,
    run_olg_crux_trial,
    run_stochastic_threshold_trial,
)


class TestItem12ScopePhaseBoundaryLab(unittest.TestCase):
    def test_01_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.exists())
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        for rel, exp in spec["file_sha256"].items():
            act = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(act, exp, f"Hash mismatch on frozen {rel}")
        self.assertEqual(run_lab.HELD_OUT_SEEDS[0], 79101)
        self.assertEqual(run_lab.HELD_OUT_SEEDS[-1], 79180)
        self.assertEqual(len(run_lab.HELD_OUT_SEEDS), 80)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELD_OUT_SEEDS)))

    def test_02_hygiene_no_bare_assert_no_home_paths(self) -> None:
        home_needle = "/" + "Users" + "/"
        for rel in ("sim.py", "run_lab.py", "test_lab.py", "PROTOCOL.md"):
            txt = (HERE / rel).read_text(encoding="utf-8")
            self.assertNotIn(home_needle, txt)
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Bare assert found in {rel}")

    def test_03_exp1_coupling_lock_vs_decoupling_trap_and_hysteresis(self) -> None:
        r_lock = run_coupling_evolution_trial(1001, "P1_1_reciprocal_lock_above_threshold")
        self.assertTrue(r_lock["increasing_in_own_locked"])
        self.assertFalse(r_lock["collapsed"])
        r_wall = run_coupling_evolution_trial(1001, "P1_2_wall_it12_1_decoupling_trap")
        self.assertTrue(r_wall["ever_severed"])
        self.assertTrue(r_wall["collapsed"])
        r_hyst = run_coupling_evolution_trial(1001, "P1_3_hysteresis_irreversible_wall")
        self.assertFalse(r_hyst["restored"])
        self.assertFalse(r_hyst["coupled_at_end"])

    def test_04_exp2_stochastic_subthreshold_vs_sprt_and_dpi(self) -> None:
        r_supra = run_stochastic_threshold_trial(1001, "P2_2_suprathreshold_sprt_emergence")
        self.assertTrue(r_supra["pre_breach_switch"])
        self.assertFalse(r_supra["sprt_error"])
        r_coarse = run_stochastic_threshold_trial(1002, "P2_3_coarse_quantized_dpi_loss")
        self.assertTrue(r_coarse["kl_dpi_holds"])
        self.assertLess(float(r_coarse["kl_used"]), float(r_coarse["kl_fine"]))

    def test_05_exp3_olg_transitive_lift_vs_terminal_cutoff_and_crux(self) -> None:
        r_unb = run_olg_crux_trial(1001, "P3_0_olg_unbounded_handoff")
        self.assertTrue(r_unb["downstream_unbounded_preserved"])
        self.assertTrue(r_unb["crux_agrees_with_invariance"])
        r_cut = run_olg_crux_trial(1001, "P3_1_wall_it12_3_terminal_cutoff")
        self.assertTrue(r_cut["pre_cutoff_preserved"])
        self.assertTrue(r_cut["post_terminal_dropped"])
        r_crux = run_olg_crux_trial(1001, "P3_2_crux_equivalence_and_indep_check")
        self.assertTrue(r_crux["identical_pre_cutoff_orbits"])

    def test_06_results_recompute_and_criteria_pass(self) -> None:
        results_path = HERE / "results.json"
        self.assertTrue(results_path.exists())
        committed = json.loads(results_path.read_text(encoding="utf-8"))
        recomputed = run_lab.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertEqual(recomputed["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(recomputed["all_criteria_pass"], f"Criteria failed: {recomputed['criteria']}")


if __name__ == "__main__":
    unittest.main()
