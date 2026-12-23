#!/usr/bin/env python3
"""Fast deterministic dev unit tests for Frontier 1 Total-Cost Phase Map.

Zero bare `assert` statements (safe under `python3 -B -O`).
"""
from __future__ import annotations

from fractions import Fraction
import math
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import frontier1_phase_map as f1  # noqa: E402


class TestFrontier1PhaseMap(unittest.TestCase):
    def test_all_codecs_lossless_roundtrip_and_conservation(self) -> None:
        roots, depth, mod_base = 3, 2, 5
        table, weights = f1.build_compositional_world(roots, depth, mod_base, seed=42)
        queries = f1.all_queries(roots, depth)
        core = queries[:4] * 10
        novel = queries[4:] * 5
        costs = f1.evaluate_architectures(
            roots=roots, depth=depth, mod_base=mod_base,
            core_stream=core, novel_stream=novel,
            table=table, root_weights=weights,
            drift_steps=2, shift_steps=1, bias=3, probe=1,
            cache_size=2,
        )
        for name, c in costs.items():
            self.assertTrue(c.roundtrip_ok, f"{name} failed lossless roundtrip")
            expected = (
                Fraction(c.wire_cost + c.learn_cost + c.ground_cost + c.repair_cost)
                + c.distortion_cost
            )
            self.assertEqual(c.total, expected, f"{name} violated cost conservation")

    def test_regime_a_stationary_selects_opaque(self) -> None:
        res = f1.score_regime_a()
        self.assertEqual(res["winner"], "opaque_niche")
        costs = res["costs"]
        self.assertTrue(costs["opaque_niche"]["total_float"] < costs["pure_compositional"]["total_float"])

    def test_regime_b_drift_and_novelty_selects_compositional(self) -> None:
        res_b = f1.score_regime_b()
        res_c = f1.score_regime_c()
        self.assertEqual(res_b["cache_maint_unit"], res_c["cache_maint_unit"])
        self.assertEqual(res_b["winner"], "pure_compositional")
        costs = res_b["costs"]
        self.assertTrue(costs["pure_compositional"]["total_float"] < costs["opaque_niche"]["total_float"])
        self.assertTrue(costs["pure_compositional"]["total_float"] < costs["flat_quotient"]["total_float"])

    def test_regime_c_mixed_selects_two_speed_hybrid(self) -> None:
        res = f1.score_regime_c()
        self.assertEqual(res["winner"], "two_speed_hybrid")
        costs = res["costs"]
        self.assertTrue(costs["two_speed_hybrid"]["total_float"] < costs["opaque_niche"]["total_float"])
        self.assertTrue(costs["two_speed_hybrid"]["total_float"] < costs["pure_compositional"]["total_float"])

    def test_two_speed_loses_when_maintenance_exceeds_savings(self) -> None:
        roots, depth, mod_base = 4, 3, 7
        table, weights = f1.build_compositional_world(roots, depth, mod_base, seed=77)
        queries = f1.all_queries(roots, depth)
        costs = f1.evaluate_architectures(
            roots=roots, depth=depth, mod_base=mod_base,
            core_stream=queries[:2] * 5, novel_stream=queries[2:10] * 3,
            table=table, root_weights=weights,
            drift_steps=10, shift_steps=10, bias=0, probe=0,
            cache_size=2,
            cache_maint_unit=20,
        )
        self.assertLess(costs["pure_compositional"].total, costs["two_speed_hybrid"].total)

    def test_regime_d_strategic_conflict_and_probe(self) -> None:
        res = f1.score_regime_d()
        sweep = res["sweep"]
        self.assertGreater(len(sweep), 4)
        # Check exact Crawford-Sobel partition cap monotonicity, distortion monotonicity, and silence threshold g/d >= 1/2.
        prev_n = sweep[0]["max_words"]
        prev_dist = Fraction(-1)
        for row in sweep:
            gd = Fraction(row["g_over_d"])
            n = row["max_words"]
            self.assertLessEqual(n, prev_n)
            prev_n = n
            self.assertLess(gd * (n * (n - 1)), 1)
            self.assertGreaterEqual(gd * ((n + 1) * n), 1)
            if gd >= Fraction(1, 2):
                self.assertEqual(n, 1)
                self.assertTrue(row["collapsed_to_single_word"])
                self.assertAlmostEqual(row["mi_loss_floor_nats"], math.log(16), places=12)
            # Adequate probe eliminates distortion penalty; no-probe distortion strictly rises with g/d.
            no_probe = Fraction(row["no_probe_distortion"])
            self.assertEqual(Fraction(row["with_probe_distortion"]), 0)
            self.assertGreater(no_probe, prev_dist)
            prev_dist = no_probe

    def test_crawford_sobel_partition_and_mse_exact(self) -> None:
        gd = Fraction(1, 13)
        n_star = f1.crawford_sobel_max_words(gd)
        self.assertEqual(n_star, 4)
        cuts, answers = f1.crawford_sobel_partition(gd, n_star)
        self.assertEqual(cuts[0], 0)
        self.assertEqual(cuts[-1], 1)
        for i in range(n_star):
            self.assertLess(cuts[i], cuts[i + 1])
            self.assertEqual(answers[i], (cuts[i] + cuts[i + 1]) / 2)
        for i in range(n_star - 1):
            w_prev = cuts[i + 1] - cuts[i]
            w_next = cuts[i + 2] - cuts[i + 1]
            self.assertEqual(w_next - w_prev, 2 * gd)
        mse = f1.crawford_sobel_mse(gd, n_star)
        expected_mse = Fraction(1, 12 * n_star * n_star) + (gd * gd) * (n_star * n_star - 1) / 12
        self.assertEqual(mse, expected_mse)

    def test_regime_e_scrambled_world_reverses_advantage(self) -> None:
        res = f1.score_regime_e()
        costs = res["costs"]
        self.assertNotEqual(res["winner"], "pure_compositional")
        self.assertGreater(
            costs["pure_compositional"]["total_float"],
            costs["opaque_niche"]["total_float"],
        )
        self.assertGreater(
            costs["pure_compositional"]["total_float"],
            costs["flat_quotient"]["total_float"],
        )
        self.assertTrue(costs["pure_compositional"]["roundtrip_ok"])

    def test_determinism(self) -> None:
        r1 = f1.run_phase_map(seed_base=100)
        r2 = f1.run_phase_map(seed_base=100)
        self.assertEqual(r1, r2)


if __name__ == "__main__":
    unittest.main()
