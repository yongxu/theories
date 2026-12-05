#!/usr/bin/env python3
"""Unit tests for `t3_frustration_gluing` (`-O`-safe; dev seeds `98301..98304` only)."""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
import re
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

DEV = run_lab.UNIT_TEST_SEEDS
TRIANGLE = [(0, 1), (1, 2), (2, 0)]


def cycle_edges(length: int) -> list[tuple[int, int]]:
    return [(k, (k + 1) % length) for k in range(length)]


class TestCycleHolonomy(unittest.TestCase):
    def test_01_closing_vector_closes_onto_the_holonomy(self) -> None:
        for seed in DEV:
            h = sim.seed_holonomy(seed)
            self.assertTrue(0.5 <= abs(h) <= 3.0)
            for length in sim.CYCLE_LENGTHS:
                e = sim.closing_vector(sim.sub_rng(seed, 100 + length), length, h)
                self.assertEqual(len(e), length)
                self.assertAlmostEqual(math.fsum(e), h, places=10)

    def test_02_floor_equal_spread_and_wolf_at_every_length(self) -> None:
        for seed in DEV:
            for length in sim.CYCLE_LENGTHS:
                row = sim.evaluate_cycle(seed, length)
                self.assertTrue(row["floor_respected"])
                self.assertTrue(row["equal_attains"])
                self.assertTrue(row["wolf_ratio_is_length"])
                self.assertAlmostEqual(row["wolf_ratio"], float(length), places=9)
                self.assertGreaterEqual(row["random_ratio"], 1.0 - 1e-12)

    def test_03_descent_ends_at_the_floor_and_never_crosses_it(self) -> None:
        for length in sim.CYCLE_LENGTHS:
            row = sim.evaluate_cycle(DEV[0], length)
            self.assertTrue(row["descent_reaches_floor"])
            self.assertGreaterEqual(row["descent_ratio"], 1.0 - 1e-9)
            self.assertLess(row["descent_closure_error"], 1e-9)

    def test_04_twelve_cycle_is_the_general_case_at_twelve(self) -> None:
        comma = 1200.0 * math.log2(3.0 ** 12 / 2.0 ** 19)
        equal = [comma / 12.0] * 12
        wolf = [0.0] * 11 + [comma]
        self.assertAlmostEqual(math.fsum(equal), comma, places=9)
        self.assertAlmostEqual(sim.worst_edge(equal), comma / 12.0, places=12)
        self.assertAlmostEqual(sim.worst_edge(wolf) / (comma / 12.0), 12.0, places=9)
        self.assertAlmostEqual(comma, 23.460010, places=5)

    def test_05_a_cycle_needs_two_edges(self) -> None:
        with self.assertRaises(RuntimeError):
            sim.evaluate_cycle(DEV[0], 1)


class TestParityConstraints(unittest.TestCase):
    def test_06_frustrated_triangle_has_no_zero_discrepancy(self) -> None:
        counts = []
        for bits in itertools.product((0, 1), repeat=3):
            counts.append(sim.unsat_count(TRIANGLE, [1, 1, 1], list(bits)))
        self.assertEqual(min(counts), 1)
        self.assertEqual(sorted(counts), [1, 1, 1, 1, 1, 1, 3, 3])
        frustrated, _potential = sim.frustrated_fundamental_cycles(3, TRIANGLE, [1, 1, 1])
        self.assertEqual(frustrated, 1)

    def test_07_zero_holonomy_iff_potential_on_small_cycles(self) -> None:
        for length in (3, 4, 5, 6):
            edges = cycle_edges(length)
            for defects in itertools.product((0, 1), repeat=length):
                minimum = sim.brute_force_ground(length, edges, list(defects))
                holonomy_odd = sum(defects) % 2 == 1
                self.assertEqual(minimum == 0, not holonomy_odd)
                self.assertEqual(minimum, 1 if holonomy_odd else 0)

    def test_08_cubic_graph_generator(self) -> None:
        for seed in DEV:
            edges = sim.random_cubic_graph(sim.sub_rng(seed, 21))
            self.assertEqual(len(edges), sim.GRAPH_N * sim.GRAPH_DEGREE // 2)
            self.assertEqual(len(set(edges)), len(edges))
            degree = [0] * sim.GRAPH_N
            for u, v in edges:
                self.assertNotEqual(u, v)
                degree[u] += 1
                degree[v] += 1
            self.assertEqual(degree, [sim.GRAPH_DEGREE] * sim.GRAPH_N)
            self.assertTrue(sim.is_connected(sim.GRAPH_N, edges))

    def test_09_gray_enumeration_matches_brute_force(self) -> None:
        rng = sim.sub_rng(DEV[1], 77)
        edges = sim.random_cubic_graph(rng, 8)
        for _ in range(6):
            defects = [rng.randrange(2) for _ in edges]
            minimum, states = sim.exact_ground(8, edges, defects)
            self.assertEqual(minimum, sim.brute_force_ground(8, edges, defects))
            self.assertEqual(len(set(states)), len(states))
            for mask in states:
                self.assertEqual(mask & 1, 0)
                x = [(mask >> v) & 1 for v in range(8)]
                self.assertEqual(sim.unsat_count(edges, defects, x), minimum)

    def test_10_holonomy_potential_agreement_on_dev_seeds(self) -> None:
        for seed in DEV:
            for arm in sim.GRAPH_ARMS:
                row = sim.evaluate_graph_instance(seed, arm)
                self.assertTrue(row["holonomy_potential_agree"])
                self.assertTrue(row["min_le_frustrated_cycles"])
                self.assertTrue(row["tree_unsat_equals_cycles"])
            planted = sim.evaluate_graph_instance(seed, "gauge_planted")
            self.assertEqual(planted["min_unsat"], 0)
            self.assertEqual(planted["frustrated_cycles"], 0)

    def test_11_odd_cycle_exact_minimum_is_one(self) -> None:
        for length in (3, 5, 7, 12):
            edges, defects = sim.odd_cycle_instance(DEV[2], length)
            self.assertEqual(sum(defects) % 2, 1)
            self.assertEqual(sim.brute_force_ground(length, edges, defects), 1)
            states = {sim.cycle_ground_state(length, defects, k) for k in range(length)}
            self.assertEqual(len(states), length)


class TestInterpolation(unittest.TestCase):
    @staticmethod
    def surface(x: float, y: float) -> float:
        return sim.mean_field_energy(TRIANGLE, [1, 1, 1], [x, y, -1.0])

    def test_12_mean_field_triangle_matches_the_proved_surface(self) -> None:
        for x, y in itertools.product((-1.0, -0.4, 0.0, 0.3, 1.0), repeat=2):
            self.assertAlmostEqual(self.surface(x, y), 1.0 + (1.0 - x) * (1.0 - y) / 2.0, places=12)
            self.assertGreaterEqual(self.surface(x, y), 1.0 - 1e-12)
            on_valley = x == 1.0 or y == 1.0
            self.assertEqual(abs(self.surface(x, y) - 1.0) <= 1e-12, on_valley)
        for a, b in ((0.5, 0.5), (0.25, 0.75), (0.9, 0.1), (1.0, 0.0), (0.0, 1.0)):
            self.assertAlmostEqual(self.surface(a - b, b - a), (3.0 - (a - b) ** 2) / 2.0, places=12)
        self.assertAlmostEqual(self.surface(0.0, 0.0), 1.5, places=12)
        self.assertLess(self.surface(3.0, -3.0), 1.0)

    def test_13_pinned_triangle_spike_and_flat_copy_under_the_global_flip(self) -> None:
        mask_a = 0b110  # spins (+1, -1, -1)
        mask_b = 0b101  # spins (-1, +1, -1)
        pinned = sim.interpolation_spike(3, TRIANGLE, [1, 1, 1], mask_a, mask_b, gauge_reduce=False)
        self.assertEqual(pinned["distance"], 2)
        self.assertAlmostEqual(pinned["energy_mid"], 1.5, places=12)
        self.assertAlmostEqual(pinned["spike"], 0.5, places=12)
        self.assertAlmostEqual(pinned["predicted"], 0.5, places=12)
        reduced = sim.interpolation_spike(3, TRIANGLE, [1, 1, 1], mask_a, mask_b)
        self.assertEqual(reduced["distance"], 1)
        self.assertAlmostEqual(reduced["spike"], 0.0, places=12)

    def test_14_spike_formula_on_dev_cubic_instances(self) -> None:
        for seed in DEV:
            row = sim.evaluate_interpolation(seed)
            self.assertLessEqual(row["formula_max_error"], sim.TOL)
            self.assertGreaterEqual(row["min_spike"], -sim.TOL)
            self.assertTrue(row["endpoints_at_ground"])
            self.assertFalse(row["ground_states_truncated"])
            if row["has_far_pair"]:
                self.assertGreaterEqual(row["far_distance"], 2)

    def test_15_cycle_spike_law_and_flat_neighbours(self) -> None:
        for length in sim.CYCLE_LENGTHS:
            row = sim.evaluate_cycle_interpolation(DEV[3], length)
            self.assertTrue(row["ground_energy_one"])
            self.assertEqual(row["distinct_ground_states"], length)
            self.assertTrue(row["adjacent_all_distance_one"])
            self.assertTrue(row["adjacent_flat"])
            self.assertEqual(row["far_distance"], length // 2)
            self.assertAlmostEqual(row["far_spike"], (length // 2 - 1) / 2.0, places=9)
            self.assertTrue(row["extra_law_holds"])

    def test_16_gauge_nearest_never_exceeds_half(self) -> None:
        rng = sim.sub_rng(DEV[0], 88)
        for _ in range(50):
            a = rng.randrange(1 << 14)
            b = rng.randrange(1 << 14)
            copy, distance = sim.gauge_nearest(a, b, 14)
            self.assertLessEqual(2 * distance, 14)
            self.assertEqual(sim.popcount(a ^ copy), distance)


class TestBlockRing(unittest.TestCase):
    def test_17_small_ring_exact_minimum_is_one(self) -> None:
        for seed in DEV:
            system = sim.build_block_ring(sim.sub_rng(seed, 51), blocks=3, size=2)
            self.assertEqual(system["n"], 6)
            minimum = sim.brute_force_ground(system["n"], system["edges"], system["defects"])
            self.assertEqual(minimum, 1)

    def test_18_ring_holonomy_is_odd(self) -> None:
        for seed in DEV:
            system = sim.build_block_ring(sim.sub_rng(seed, 51))
            self.assertEqual(system["n"], sim.RING_BLOCKS * sim.BLOCK_SIZE)
            ring = [system["defects"][idx] for idx in system["ring_edges"]]
            self.assertEqual(len(ring), sim.RING_BLOCKS)
            self.assertEqual(sum(ring) % 2, 1)

    def test_19_arms_on_dev_seeds(self) -> None:
        for seed in DEV:
            row = sim.evaluate_block_ring(seed)
            arms = row["arms"]
            for arm in sim.RING_ARMS:
                self.assertGreaterEqual(arms[arm]["energy"], 1)
                self.assertTrue(arms[arm]["consensus"])
                self.assertEqual(arms[arm]["energy"], arms[arm]["walls"])
                self.assertEqual(arms[arm]["walls"] % 2, 1)
            self.assertTrue(arms["cluster_full"]["ground"])
            self.assertLessEqual(
                arms["cluster_bounded_J1"]["energy"], arms["greedy_single_flip"]["energy"]
            )
            if not arms["cluster_bounded_J1"]["ground"]:
                self.assertGreaterEqual(arms["cluster_bounded_J1"]["walls"], 3)
                self.assertGreaterEqual(arms["cluster_bounded_J1"]["min_wall_gap"], 2)

    def test_20_wall_gap(self) -> None:
        self.assertEqual(sim.min_wall_gap([4], 13), 13)
        self.assertEqual(sim.min_wall_gap([0, 12], 13), 1)
        self.assertEqual(sim.min_wall_gap([1, 5, 9], 13), 4)
        self.assertEqual(sim.min_wall_gap([0, 2, 11], 13), 2)

    def test_21_pair_move_cannot_improve_a_cubic_local_minimum(self) -> None:
        for seed in DEV:
            inst = sim.build_graph_instance(seed, "antiferro")
            adj = sim.adjacency(inst["n"], inst["edges"])
            rng = sim.sub_rng(seed, 99)
            for _ in range(5):
                x0 = [rng.randrange(2) for _ in range(inst["n"])]
                x, _moves = sim.greedy_single_flip(adj, inst["defects"], x0)
                for v in range(inst["n"]):
                    self.assertLessEqual(sim.flip_gain(adj, inst["defects"], x, v), 0)
                for u, v in inst["edges"]:
                    self.assertLessEqual(
                        sim.cluster_gain(inst["edges"], inst["defects"], x, {u, v}), 0
                    )
            natural = sim.natural_glass_metrics(seed)
            self.assertFalse(natural["pair_rescued"])
            self.assertGreaterEqual(natural["greedy_energy"], natural["min_unsat"])


class TestProtocol(unittest.TestCase):
    def test_22_mcnemar_exact(self) -> None:
        self.assertAlmostEqual(sim.mcnemar_exact_p(80, 0), 2.0 * 0.5 ** 80, places=30)
        self.assertEqual(sim.mcnemar_exact_p(0, 0), 1.0)
        self.assertEqual(sim.mcnemar_exact_p(5, 5), 1.0)
        self.assertAlmostEqual(sim.mcnemar_exact_p(1, 0), 1.0, places=12)
        self.assertAlmostEqual(sim.mcnemar_exact_p(10, 1), 2.0 * 12.0 / 2048.0, places=12)

    def test_23_median(self) -> None:
        self.assertEqual(sim.median([3.0, 1.0, 2.0]), 2.0)
        self.assertEqual(sim.median([4.0, 1.0, 2.0, 3.0]), 2.5)
        with self.assertRaises(RuntimeError):
            sim.median([])

    def test_24_require_raises(self) -> None:
        with self.assertRaises(RuntimeError):
            sim.require(False, "expected")
        with self.assertRaises(RuntimeError):
            run_lab.require(False, "expected")
        sim.require(True, "not raised")

    def test_25_seed_ranges_are_disjoint(self) -> None:
        held = set(run_lab.held_out_seeds())
        self.assertEqual(len(held), run_lab.N_PER_ARM)
        self.assertEqual(min(held), 75301)
        self.assertEqual(max(held), 75380)
        self.assertEqual(DEV, [98301, 98302, 98303, 98304])
        self.assertFalse(held & set(DEV))
        self.assertFalse(held & set(run_lab.calibration_seeds()))
        self.assertFalse(set(DEV) & set(run_lab.calibration_seeds()))

    def test_26_judge_reports_unmet_checks(self) -> None:
        metrics = run_lab.compute_metrics(DEV)
        verdicts = run_lab.judge(metrics, run_lab.PRE_REGISTERED)
        self.assertEqual(sorted(verdicts), ["H-T3-1", "H-T3-2", "H-T3-3", "H-T3-4"])
        # Four dev seeds cannot reach the 40 eligible instances the frozen criterion asks for.
        self.assertEqual(verdicts["H-T3-3"]["status"], "UNEXPECTED")
        self.assertIn("enough_eligible_instances", verdicts["H-T3-3"]["failed_checks"])
        for verdict in verdicts.values():
            self.assertIn(verdict["status"], ("SUPPORTED", "UNEXPECTED"))
            self.assertEqual(
                verdict["failed_checks"],
                sorted(name for name, ok in verdict["checks"].items() if not ok),
            )
        self.assertEqual(metrics["H-T3-1"]["floor_violations"], 0)
        self.assertEqual(metrics["H-T3-2"]["holonomy_potential_agreement"], 1.0)
        self.assertEqual(metrics["H-T3-4"]["energy_floor_rate"], 1.0)

    def test_27_lab_files_are_optimisation_safe_and_portable(self) -> None:
        bare_check = re.compile("\\b" + "ass" + "ert" + "\\b")
        home_path = "/" + "Users" + "/"
        for path in sorted(HERE.iterdir()):
            if path.suffix not in (".py", ".md", ".json"):
                continue
            text = path.read_text(encoding="utf-8")
            self.assertIsNone(bare_check.search(text), path.name)
            self.assertNotIn(home_path, text, path.name)

    def test_28_freeze_spec_matches_the_frozen_files(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        if not freeze_path.exists():
            self.skipTest("not frozen yet")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        self.assertEqual(sorted(spec["frozen_file_sha256"]), sorted(run_lab.FROZEN_FILES))
        for fname, expected in spec["frozen_file_sha256"].items():
            self.assertEqual(run_lab.sha256_file(HERE / fname), expected, fname)
        self.assertEqual(spec["pre_registered_criteria"], run_lab.PRE_REGISTERED)
        self.assertEqual(spec["seeds"]["held_out_start"], 75301)
        self.assertEqual(spec["seeds"]["dev_unit_test_seeds_disjoint"], DEV)

    def test_29_results_point_at_the_freeze(self) -> None:
        results_path = HERE / "results.json"
        if not results_path.exists():
            self.skipTest("held-out run not executed yet")
        results = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(
            results["freeze_spec_sha256"], run_lab.sha256_file(HERE / "FREEZE-SPEC.json")
        )
        self.assertEqual(results["criteria_total"], 4)
        self.assertEqual(results["held_out_seeds"], [75301, 75380])
        self.assertLessEqual(results["frozen_utc"], results["executed_utc"])
        matched = sum(1 for v in results["verdicts"].values() if v["status"] == "SUPPORTED")
        self.assertEqual(results["criteria_matched"], matched)
        self.assertEqual(
            results["verdicts"],
            run_lab.judge(results["metrics"], run_lab.PRE_REGISTERED),
        )


if __name__ == "__main__":
    unittest.main()
