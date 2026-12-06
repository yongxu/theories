#!/usr/bin/env python3
"""Unit tests for the BOT1 BipolarOpenTower deterministic trial (-B -O -W error safe)."""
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


class BipolarOpenTowerTrialTests(unittest.TestCase):
    def test_deterministic_and_all_seven_checks_pass(self) -> None:
        r1 = run_trial.run_all()
        r2 = run_trial.run_all()
        self.assertEqual(r1, r2)
        self.assertEqual(r1["trial_id"], "BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1")
        self.assertEqual(r1["horizon"], 40)
        self.assertEqual(r1["regime_count"], 7)
        self.assertTrue(r1["all_checks_passed"], r1["pre_registered_checks"])
        self.assertTrue(r1["never_certified_by_finite_logs"])
        self.assertFalse(r1["dynamics_entails_external_stance"])

    def test_viable_four_wall_cone_holds_over_horizon(self) -> None:
        r = run_trial.run_all()
        viable = r["outcomes"]["viable_four_wall_cone"]
        self.assertTrue(viable["unified_headroom_holds"])
        self.assertTrue(viable["holds_floor_over_horizon"])
        self.assertIsNone(viable["breach_step"])
        self.assertGreaterEqual(viable["min_post_draw_reserve"], viable["floor"])
        self.assertEqual(viable["min_post_draw_reserve"], 18)

    def test_surgical_single_wall_breaches(self) -> None:
        r = run_trial.run_all()
        cases = [
            ("breach_coarse_only", "coarse"),
            ("breach_interface_only", "interface"),
            ("breach_lag_only", "lag_and_cut_at"),
            ("breach_pooled_only", "pooled"),
        ]
        for regime_name, failing_key in cases:
            out = r["outcomes"][regime_name]
            self.assertTrue(out["other_three_walls_fit"], regime_name)
            self.assertFalse(out["unified_headroom_holds"], regime_name)
            self.assertFalse(out["holds_floor_over_horizon"], regime_name)
            self.assertIsNotNone(out["breach_step"], regime_name)
            for wall_key, fitted in out["individual_wall_fit"].items():
                if wall_key == failing_key:
                    self.assertFalse(fitted, (regime_name, wall_key))
                else:
                    self.assertTrue(fitted, (regime_name, wall_key))

        lag = r["outcomes"]["breach_lag_only"]
        self.assertGreaterEqual(lag["walls"]["lag_steps"], lag["cut_at_deadline"])

    def test_v4_lossless_group_slice_vs_unit_dissipation(self) -> None:
        r = run_trial.run_all()
        v4 = r["outcomes"]["v4_lossless_group_slice_vs_unit_dissipation"]
        lossless = v4["lossless_slice"]
        dissip = v4["unit_dissipation_slice"]
        self.assertTrue(lossless["all_generators_bijective"])
        self.assertTrue(lossless["all_generators_involutive"])
        self.assertTrue(lossless["period2_closes_bijectively"])
        self.assertTrue(lossless["period4_visits_all_v4_and_closes"])
        self.assertTrue(lossless["zero_dissipation_preserved"])
        self.assertTrue(dissip["breaks_injectivity"])
        self.assertTrue(dissip["collapsed_to_zero"])
        self.assertEqual(dissip["collapse_step"], 10)
        self.assertEqual(dissip["final_storage"], 0)

    def test_vsim_absorbing_vs_supercritical(self) -> None:
        r = run_trial.run_all()
        vsim = r["outcomes"]["vsim_absorbing_vs_supercritical"]
        abs_b = vsim["absorbing_branch"]
        sup_b = vsim["supercritical_branch"]
        self.assertTrue(abs_b["gain_monotone"])
        self.assertTrue(abs_b["absorbing_condition_holds"])
        self.assertTrue(abs_b["stays_in_seat_tube"])
        self.assertLessEqual(abs_b["max_excursion"], vsim["radius"])
        self.assertFalse(sup_b["stays_in_seat_tube"])
        self.assertTrue(sup_b["escaped_tube"])
        self.assertEqual(sup_b["escape_step"], 2)
        self.assertGreater(sup_b["excursion_at_escape"], vsim["radius"])

    def test_results_json_matches_live_run_and_no_bare_checks_or_leaks(self) -> None:
        results_path = HERE / "RESULTS.json"
        self.assertTrue(results_path.is_file(), "Missing RESULTS.json")
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(saved, run_trial.run_all())

        home_prefix = "/" + "Users/"
        for filename in ("run_trial.py", "test_bipolar_open_tower_trial.py"):
            text = (HERE / filename).read_text(encoding="utf-8")
            self.assertNotIn(home_prefix, text, filename)
            tree = ast.parse(text, filename=filename)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], (filename, bare_asserts))
        self.assertFalse((HERE / "__pycache__").exists())


if __name__ == "__main__":
    unittest.main()
