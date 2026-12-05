#!/usr/bin/env python3
"""Unit tests for the WKST1 / Direction A lab (`python3 -B -O -m unittest`, zero assert statements)."""
from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_wkst_lab as lab  # noqa: E402

TOL = 1e-9


class LeakageTolerantGHZTests(unittest.TestCase):
    def test_local_ghz_ceiling_is_three_of_four_and_each_triple_can_be_excluded(self) -> None:
        res = lab.verify_local_ghz_ceiling()
        self.assertEqual(res["strategies"], 64)
        self.assertEqual(res["max_wins"], 3)
        self.assertEqual(res["excluded_triples_realized"], [0, 1, 2, 3])

    def test_threshold_strategy_wins_with_certainty_at_log_four_thirds(self) -> None:
        res = lab.threshold_strategy()
        self.assertLess(abs(res["mutual_information"] - math.log(4 / 3)), TOL)
        self.assertLess(abs(res["win"] - 1.0), TOL)
        for value in res["marginal"]:
            self.assertLess(abs(value - 0.25), TOL)

    def test_random_leaky_strategies_obey_dv_line_and_optimal_curve(self) -> None:
        res = lab.verify_leaky_bounds(trials=1500)
        self.assertGreaterEqual(res["worst_dv_slack"], -TOL)
        self.assertGreaterEqual(res["worst_curve_slack"], -1e-7)
        self.assertGreater(res["below_threshold_trials"], 0)
        self.assertLess(res["below_threshold_max_win"], 1.0)

    def test_curve_table_endpoints(self) -> None:
        table = lab.verify_leaky_bounds(trials=10)["curve_table"]
        self.assertLess(abs(table[0]["optimal_curve"] - 0.75), 1e-6)
        self.assertLess(abs(table[-1]["optimal_curve"] - 1.0), 1e-9)
        # c = log 3 line crosses 1 exactly at B = log(6/5) (log(5/2) + log(6/5) = log 3)
        row = [r for r in table if abs(r["B"] - math.log(6 / 5)) < 1e-12][0]
        self.assertLess(abs(row["dv_bound_at_log3"] - 1.0), 1e-12)
        for r in table:
            self.assertGreaterEqual(r["best_dv_bound"] + 1e-6, r["optimal_curve"])


class WKSTSeparationTests(unittest.TestCase):
    def test_php_cat_state_exact(self) -> None:
        res = lab.verify_php_cat(max_n=6)
        self.assertEqual(res["cases"], 63)
        self.assertLess(res["max_win_deficit"], 1e-12)
        self.assertLess(res["max_amplitude_error"], 1e-12)

    def test_rphp_poor_mans_cat_on_graphs_exact(self) -> None:
        res = lab.verify_rphp_graphs()
        self.assertEqual(len(res), 6)
        for name, row in res.items():
            self.assertLess(row["max_win_deficit"], 1e-12, name)

    def test_parity_halving_game_ceiling_exhaustive(self) -> None:
        for row in lab.verify_game_ceiling(max_n=6)["rows"]:
            self.assertLess(abs(row["best"] - row["ceiling"]), 1e-12)
            self.assertLessEqual(row["best"], row["sqrt_form"] + 1e-12)

    def test_separated_bias_bound_and_greedy_size(self) -> None:
        res = lab.verify_separated_bound(trials=120)
        self.assertLessEqual(res["worst_bias_ratio"], 1.0 + 1e-12)
        self.assertGreaterEqual(res["worst_greedy_margin"], 0)

    def test_rphp_to_php_reduction_agrees(self) -> None:
        res = lab.verify_reduction(trials=200)
        self.assertEqual(res["agree"], res["trials"])

    def test_boundary_line_cheat_and_quadratic_and_gates(self) -> None:
        self.assertEqual(lab.verify_line_cheat(max_n=9)["min_success"], 1.0)
        self.assertEqual(lab.verify_quadratic_and_gates(max_n=9)["min_success"], 1.0)
        self.assertLess(lab.grid_line_cheat_success()["success"], 1.0)

    def test_switching_tail_below_hastad_bound(self) -> None:
        res = lab.verify_switching_tail(trials=150)
        for row in res["tails"]:
            self.assertLessEqual(row["empirical"], row["hastad_bound"])


class AC0SwitchingWallTests(unittest.TestCase):
    def test_parity_needs_full_depth_on_every_subcube(self) -> None:
        res = lab.verify_parity_depth_wall(max_n=4)
        self.assertEqual(res["subcubes"], sum(3 ** n for n in range(1, 5)))
        self.assertEqual(res["mismatches"], 0)

    def test_no_short_term_implies_parity(self) -> None:
        res = lab.verify_parity_no_short_implicant(max_n=5)
        self.assertGreater(res["terms_checked"], 0)
        self.assertEqual(res["short_implicants"], 0)

    def test_trees_are_narrow_dnfs_with_few_queries(self) -> None:
        res = lab.verify_tree_normal_forms(trials=200)
        self.assertEqual(res["eval_mismatch"], 0)
        self.assertEqual(res["width_violations"], 0)
        self.assertEqual(res["vars_violations"], 0)

    def test_collapsed_families_obey_wkst_ceiling(self) -> None:
        res = lab.verify_collapsed_ceiling(trials=100)
        self.assertLessEqual(res["worst_bias_ratio"], 1.0 + 1e-12)
        self.assertGreaterEqual(res["worst_greedy_margin"], 0)

    def test_collapsed_families_lose_on_large_alive_sets(self) -> None:
        res = lab.verify_collapsed_loses(trials=30)
        self.assertGreater(res["eligible_by_depth"][1], 0)
        self.assertEqual(res["lost_somewhere"], res["eligible"])

    def test_collapsed_rphp_families_obey_wkst_ceiling(self) -> None:
        res = lab.verify_collapsed_rphp_ceiling(trials=20)
        self.assertEqual(res["injection_failures"], 0)
        self.assertEqual(res["ceiling_violations"], 0)
        self.assertGreaterEqual(res["worst_ceiling_slack"], -1e-12)
        self.assertGreaterEqual(res["worst_greedy_margin"], 0)


if __name__ == "__main__":
    unittest.main()
