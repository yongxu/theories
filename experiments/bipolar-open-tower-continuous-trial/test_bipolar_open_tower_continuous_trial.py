#!/usr/bin/env python3
"""Unit tests for the BOT2 BipolarOpenTowerContinuous deterministic trial (-B -O -W error safe)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_trial  # noqa: E402


class BipolarOpenTowerContinuousTrialTests(unittest.TestCase):
    def test_deterministic_and_all_eight_checks_pass(self) -> None:
        r1 = run_trial.run_all()
        r2 = run_trial.run_all()
        self.assertEqual(r1, r2)
        self.assertEqual(r1["trial_id"], "BOT2-BIPOLAR-OPEN-TOWER-CONTINUOUS-TRIAL-v1")
        self.assertEqual(r1["horizon"], 60)
        self.assertEqual(r1["dt"], 0.25)
        self.assertEqual(r1["regime_count"], 8)
        self.assertTrue(r1["all_checks_passed"], r1["pre_registered_checks"])
        self.assertTrue(r1["never_certified_by_finite_logs"])
        self.assertFalse(r1["dynamics_entails_external_stance"])

    def test_continuous_viable_four_wall_cone_holds(self) -> None:
        r = run_trial.run_all()
        viable = r["outcomes"]["continuous_viable_four_wall_cone"]
        self.assertEqual(viable["horizon"], 60)
        self.assertEqual(viable["dt"], 0.25)
        self.assertEqual(viable["t_end"], 15.0)
        self.assertTrue(viable["unified_headroom_lhs_holds"])
        self.assertTrue(viable["unified_headroom_rhs_holds"])
        self.assertTrue(viable["unified_headroom_holds"])
        self.assertTrue(viable["holds_floor_over_horizon"])
        self.assertIsNone(viable["breach_step"])
        self.assertGreaterEqual(viable["min_post_draw_reserve"], viable["floor"])

    def test_real_surgical_single_wall_breaches(self) -> None:
        r = run_trial.run_all()
        cases = [
            ("real_breach_coarse_only", "coarse"),
            ("real_breach_interface_only", "interface"),
            ("real_breach_lag_only", "lag"),
        ]
        for regime_name, failing_key in cases:
            out = r["outcomes"][regime_name]
            self.assertTrue(out["other_three_fit_individually"], regime_name)
            self.assertTrue(out["other_three_fit_jointly"], regime_name)
            self.assertFalse(out["unified_headroom_holds"], regime_name)
            self.assertFalse(out["holds_floor_over_horizon"], regime_name)
            self.assertEqual(out["breach_step"], 0, regime_name)
            for wall_key, fitted in out["individual_wall_fit"].items():
                if wall_key == failing_key:
                    self.assertFalse(fitted, (regime_name, wall_key))
                else:
                    self.assertTrue(fitted, (regime_name, wall_key))

    def test_willems_small_gain_stable_vs_runaway(self) -> None:
        r = run_trial.run_all()
        sg = r["outcomes"]["willems_small_gain_stable_vs_runaway"]
        stable = sg["stable_branch"]
        runaway = sg["runaway_branch"]
        self.assertAlmostEqual(stable["gain_product"], 0.8, places=12)
        self.assertLessEqual(stable["gain_product"], 1.0)
        self.assertTrue(stable["monotone_nonincreasing"])
        self.assertTrue(stable["stays_in_sublevel"])
        self.assertIsNone(stable["first_escape_step"])

        self.assertAlmostEqual(runaway["gain_product"], 1.25, places=12)
        self.assertGreater(runaway["gain_product"], 1.0)
        self.assertFalse(runaway["stays_in_sublevel"])
        self.assertIsNotNone(runaway["first_escape_step"])
        self.assertGreater(runaway["step2_storage"], runaway["sublevel_R"])

    def test_continuous_gronwall_bound_vs_ode(self) -> None:
        r = run_trial.run_all()
        gron = r["outcomes"]["continuous_gronwall_bound_vs_ode"]
        self.assertEqual(gron["interval"], [0.0, 4.0])
        self.assertEqual(gron["sample_count"], 17)
        self.assertLess(gron["max_saturation_abs_error"], 1e-12)
        self.assertTrue(gron["rk4_within_gronwall_all_grid"])
        self.assertGreater(gron["min_positive_rk4_margin"], 0.0)
        self.assertTrue(gron["antitone_monotone_nonincreasing"])
        self.assertLess(gron["max_antitone_bound_error"], 1e-12)

    def test_base_dist_isometry_vs_mixing_contraction(self) -> None:
        r = run_trial.run_all()
        bd = r["outcomes"]["baseDist_isometry_vs_mixing_contraction"]
        iso = bd["isometry_branch"]
        mix = bd["mixing_branch"]
        self.assertEqual(iso["step1_delta_d"], 0.0)
        self.assertLess(iso["max_isometry_abs_delta"], 1e-12)
        self.assertTrue(iso["two_sided_inverse_exact"])

        self.assertGreater(mix["step1_delta_d"], 0.0)
        self.assertAlmostEqual(mix["step1_baseDist"], 0.75 * bd["initial_baseDist"], places=12)
        self.assertTrue(mix["strictly_contracting_all_steps"])
        self.assertLess(mix["max_scaling_formula_error"], 1e-12)
        self.assertTrue(mix["left_inverse_blocked_by_dpi"])

    def test_operational_seat_tube_absorbing_vs_supercritical(self) -> None:
        r = run_trial.run_all()
        st = r["outcomes"]["operational_seat_tube_absorbing_vs_supercritical"]
        abs_b = st["absorbing_branch"]
        sup_b = st["supercritical_branch"]
        self.assertAlmostEqual(abs_b["eps"], 0.2, places=12)
        self.assertAlmostEqual(abs_b["absorbing_threshold"], 0.4, places=12)
        self.assertTrue(abs_b["iff_consistent"])
        self.assertTrue(abs_b["absorbing_rhs_holds"])
        self.assertTrue(abs_b["from_boundary"]["stays_within_radius"])
        self.assertTrue(abs_b["from_origin"]["stays_within_radius"])

        self.assertAlmostEqual(sup_b["eps"], 0.5, places=12)
        self.assertTrue(sup_b["iff_consistent"])
        self.assertFalse(sup_b["absorbing_rhs_holds"])
        self.assertFalse(sup_b["from_boundary"]["stays_within_radius"])
        self.assertEqual(sup_b["from_boundary"]["escape_step"], 1)
        self.assertFalse(sup_b["from_origin"]["stays_within_radius"])
        self.assertEqual(sup_b["from_origin"]["escape_step"], 4)

    def test_results_json_matches_live_run_and_no_bare_checks_or_leaks(self) -> None:
        results_path = HERE / "RESULTS.json"
        self.assertTrue(results_path.is_file(), "Missing RESULTS.json")
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(saved, run_trial.run_all())

        home_prefix = "/" + "Users/"
        for filename in ("run_trial.py", "test_bipolar_open_tower_continuous_trial.py"):
            text = (HERE / filename).read_text(encoding="utf-8")
            self.assertNotIn(home_prefix, text, filename)
            tree = ast.parse(text, filename=filename)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], (filename, bare_asserts))
        self.assertFalse((HERE / "__pycache__").exists())


if __name__ == "__main__":
    unittest.main()
