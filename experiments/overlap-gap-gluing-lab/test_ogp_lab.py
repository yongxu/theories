#!/usr/bin/env python3
"""-O-safe unittest suite for the OGP1 overlap-gap-gluing lab (zero bare asserts).

Run:  python3 -B -O test_ogp_lab.py -v
"""
from __future__ import annotations

import copy
import json
import random
import subprocess
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_ogp_lab as lab  # noqa: E402

_SUMMARY: dict | None = None


def summary() -> dict:
    global _SUMMARY
    if _SUMMARY is None:
        _SUMMARY = lab.compute_summary()
    return _SUMMARY


class Layer1GluingTests(unittest.TestCase):
    def test_01_odd_parity_cycle_ceiling_vs_context_indexed(self) -> None:
        l1 = summary()["layer1_gluing"]
        self.assertAlmostEqual(l1["odd_3_cycle_global_ceiling"], 2 / 3, places=9)
        self.assertEqual(l1["odd_3_cycle_context_indexed"], 1.0)
        for c in l1["cycles"]:
            if c["total_parity"] == 1:
                m = c["cycle_length"]
                self.assertFalse(c["glues"])
                self.assertAlmostEqual(c["best_global_fraction"], (m - 1) / m, places=9)
                self.assertEqual(c["context_indexed_fraction"], 1.0)

    def test_02_even_parity_cycle_glues(self) -> None:
        for c in summary()["layer1_gluing"]["cycles"]:
            if c["total_parity"] == 0:
                self.assertTrue(c["glues"])
                self.assertEqual(c["best_global_fraction"], 1.0)


class Layer2LightConeTests(unittest.TestCase):
    def test_03_manhattan_ball_exact_count_and_box_bound(self) -> None:
        for t in range(0, 20):
            size = lab.manhattan_ball_size(t)
            self.assertEqual(size, 2 * t * t + 2 * t + 1)
            self.assertLessEqual(size, (2 * t + 1) ** 2)

    def test_04_abstract_log_depth_vs_physical_linear_horizon(self) -> None:
        for h in summary()["layer2_light_cone"]["horizons"]:
            L = h["L"]
            self.assertEqual(h["physical_2d_min_T"], L - 1)
            self.assertGreaterEqual(2 * h["physical_2d_min_T"], h["corner_dist1"])
            self.assertLess(2 * (h["physical_2d_min_T"] - 1), h["corner_dist1"])
            d = h["abstract_K2_depth_for_all_L2_inputs"]
            self.assertGreaterEqual(2 ** d, L * L)
            self.assertLess(2 ** (d - 1), L * L)
        big = summary()["layer2_light_cone"]["horizons"][-1]
        self.assertGreater(big["physical_2d_min_T"], 4 * big["abstract_K2_depth_for_all_L2_inputs"])


class Layer3OverlapGapTests(unittest.TestCase):
    def test_05_two_island_instances_and_forbidden_band(self) -> None:
        for n in lab.N_VALUES:
            prof = lab.instance_profile(n)
            self.assertTrue(prof["forbidden_band_0_n_exclusive"])
            self.assertEqual(prof["constraints_changed_per_step"], [1])
            counts = prof["solution_counts"]
            self.assertEqual(counts[n], 2)
            self.assertTrue(all(c == 1 for i, c in enumerate(counts) if i != n))
        # brute-force: islands are exactly {all-0, all-1} at the middle step
        n = 8
        self.assertEqual(lab.solution_set_small(n, lab.instance(n, n)), [0, (1 << n) - 1])

    def test_06_delta1_stable_local_evolution_hits_gap(self) -> None:
        for n in lab.N_VALUES:
            w = lab.stable_walk(n, 1)
            self.assertLess(w["pass_rate"], 1.0)
            self.assertEqual(w["max_hamming_step"], 1)
            self.assertEqual(w["first_invalid_step"], n + 1)
            self.assertTrue(w["first_invalid_in_band"])
            self.assertEqual(w["steps_in_forbidden_band"], n - 1)

    def test_07_every_delta_below_n_fails(self) -> None:
        for n in (8, 12):
            for delta in range(1, n):
                w = lab.stable_walk(n, delta)
                self.assertLessEqual(w["max_hamming_step"], delta)
                self.assertLess(w["pass_rate"], 1.0, msg=f"n={n} delta={delta}")

    def test_08_local_readout_l1_bound_and_failure_when_B_below_n(self) -> None:
        for n in lab.N_VALUES:
            for r in range(0, n):
                rec = lab.local_readout(n, r)
                self.assertLessEqual(rec["max_l1_step"], 2 * rec["B"])
                self.assertLessEqual(rec["max_hamming_step"], rec["B"])
                if rec["B"] < n:
                    self.assertLess(rec["pass_rate"], 1.0)
                    self.assertGreater(rec["steps_in_forbidden_band"], 0)
            whole = lab.local_readout(n, n - 1)
            self.assertEqual(whole["pass_rate"], 1.0)
            self.assertEqual(whole["max_hamming_step"], n)

    def test_09_gaussian_gf2_jump_solves_every_step(self) -> None:
        for n in lab.N_VALUES:
            g = lab.gaussian_path(n)
            self.assertEqual(g["pass_rate"], 1.0)
            self.assertEqual(g["nonzero_jumps"], [{"from_step": n, "to_step": n + 1, "hamming": n}])
            self.assertEqual(g["steps_in_forbidden_band"], 0)

    def test_10_gf2_solver_agrees_with_brute_force_on_random_systems(self) -> None:
        rng = random.Random(20261206)
        n = 7
        for _ in range(200):
            rows = [(rng.randrange(1, 1 << n), rng.randrange(2)) for _ in range(rng.randrange(1, 10))]
            sols = lab.solution_set_small(n, rows)
            x = lab.gf2_solve(n, rows)
            if sols:
                self.assertIsNotNone(x)
                self.assertIn(x, sols)
                self.assertEqual(len(sols), 2 ** (n - lab.gf2_rank(n, rows)))
            else:
                self.assertIsNone(x)


class InvarianceTests(unittest.TestCase):
    def test_11_invariance_under_variable_relabeling(self) -> None:
        """Permuting variable names preserves solution counts and the band."""
        rng = random.Random(7)
        n = 8
        perm = list(range(n))
        rng.shuffle(perm)

        def relabel(mask: int) -> int:
            return sum(1 << perm[i] for i in range(n) if mask >> i & 1)

        full = (1 << n) - 1
        for t in range(lab.path_length(n) + 1):
            rows = lab.instance(n, t)
            moved = [(relabel(m), r) for m, r in rows]
            a = lab.solution_set_small(n, rows)
            b = lab.solution_set_small(n, moved)
            self.assertEqual(sorted(relabel(x) for x in a), b)
            self.assertTrue(set(b) <= {0, full})
            xa, xb = lab.gf2_solve(n, rows), lab.gf2_solve(n, moved)
            self.assertEqual(relabel(xa), xb)

    def test_12_invariance_under_global_bit_flip_gauge(self) -> None:
        """x -> x xor 1^n maps I_t to the reversed path's islands; the band is symmetric."""
        n = 8
        full = (1 << n) - 1
        T = lab.path_length(n)
        for t in range(T + 1):
            a = lab.solution_set_small(n, lab.instance(n, t))
            b = lab.solution_set_small(n, lab.instance(n, T - t))
            self.assertEqual(sorted(x ^ full for x in a), sorted(b))


class ValidationWallTests(unittest.TestCase):
    def test_13_validate_accepts_live_summary(self) -> None:
        lab.validate_summary(summary())

    def test_14_tampered_summaries_rejected(self) -> None:
        base = summary()
        tampers = []
        t1 = copy.deepcopy(base)
        t1["layer1_gluing"]["odd_3_cycle_global_ceiling"] = 1.0
        tampers.append(t1)
        t2 = copy.deepcopy(base)
        t2["layer3_overlap_gap"]["8"]["stable_local_delta1"]["pass_rate"] = 1.0
        t2["layer3_overlap_gap"]["8"]["stable_walks"][0]["pass_rate"] = 1.0
        tampers.append(t2)
        t3 = copy.deepcopy(base)
        t3["layer3_overlap_gap"]["12"]["gaussian_gf2"]["pass_rate"] = 0.9
        tampers.append(t3)
        t4 = copy.deepcopy(base)
        t4["layer3_overlap_gap"]["16"]["gaussian_gf2"]["nonzero_jumps"] = []
        tampers.append(t4)
        t5 = copy.deepcopy(base)
        t5["layer2_light_cone"]["manhattan_balls"][3]["ball_size"] += 1
        tampers.append(t5)
        t6 = copy.deepcopy(base)
        t6["honesty_boundaries"].pop("ogp_not_entails_p_ne_np")
        tampers.append(t6)
        t7 = copy.deepcopy(base)
        rec = t7["layer3_overlap_gap"]["8"]["local_readouts"][0]
        rec["max_l1_step"] = 2 * rec["B"] + 1
        tampers.append(t7)
        t8 = copy.deepcopy(base)
        t8["layer3_overlap_gap"]["8"]["stable_walks"] = []
        tampers.append(t8)
        t9 = copy.deepcopy(base)
        del t9["layer2_light_cone"]
        tampers.append(t9)
        for i, bad in enumerate(tampers):
            with self.assertRaises(RuntimeError, msg=f"tamper {i + 1} must be rejected"):
                lab.validate_summary(bad)

    def test_15_cli_prints_json_and_exits_zero_under_O(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "run_ogp_lab.py")],
            capture_output=True, text=True, timeout=600, cwd=str(HERE),
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        out = json.loads(proc.stdout)
        self.assertEqual(out["row"], "OGP1")
        self.assertTrue(out["validated"])
        self.assertEqual(set(out["layer3"]), {"8", "12", "16"})
        for n, rec in out["layer3"].items():
            self.assertTrue(rec["local_readouts_B_lt_n_all_fail"])
            self.assertEqual(rec["gaussian_gf2"]["max_hamming_step"], int(n))
            self.assertLess(rec["stable_local_delta1"]["pass_rate"], 1.0)

    def test_16_zero_bare_asserts_in_lab_scripts(self) -> None:
        for fname in ("run_ogp_lab.py", "test_ogp_lab.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            for line in src.splitlines():
                self.assertFalse(line.lstrip().startswith("assert "), msg=f"{fname}: {line}")


if __name__ == "__main__":
    unittest.main()
