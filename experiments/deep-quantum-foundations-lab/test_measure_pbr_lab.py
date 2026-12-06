"""Unit tests for measure_pbr_lab.py (-B -O safe, zero bare asserts)."""

from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import measure_pbr_lab as lab  # noqa: E402


class TestMeasurePBRLab(unittest.TestCase):
    def test_single_copy_continuous_epistemic_model(self) -> None:
        res = lab.single_copy_metrics(grid_points=3000)
        self.assertAlmostEqual(res["mass0"], 1.0, places=12)
        self.assertAlmostEqual(res["mass1"], 1.0, places=12)
        self.assertAlmostEqual(res["continuous_overlap"], 0.5, places=12)

        born_z = res["born_z"]
        born_x = res["born_x"]
        self.assertAlmostEqual(born_z[(0, True)], 1.0, places=12)
        self.assertAlmostEqual(born_z[(0, False)], 0.0, places=12)
        self.assertAlmostEqual(born_z[(1, True)], 0.5, places=12)
        self.assertAlmostEqual(born_z[(1, False)], 0.5, places=12)

        self.assertAlmostEqual(born_x[(0, True)], 0.5, places=12)
        self.assertAlmostEqual(born_x[(0, False)], 0.5, places=12)
        self.assertAlmostEqual(born_x[(1, True)], 1.0, places=12)
        self.assertAlmostEqual(born_x[(1, False)], 0.0, places=12)

    def test_general_angle_antidistinguishability(self) -> None:
        for t in (1.0, 0.85, 0.5, 0.3, 0.15):
            res = lab.verify_antidistinguishability(t)
            self.assertGreaterEqual(res["n"], 1)
            self.assertGreater(res["n"] * t, 1.0)
            self.assertAlmostEqual(res["abs_z"], 1.0, places=10)
            self.assertLess(res["max_unitary_err"], 1e-10)
            self.assertLess(res["max_antidist_prob"], 1e-20)

    def test_multi_copy_overlap_decay_and_collapse(self) -> None:
        res = lab.multi_copy_overlap_decay(max_n=8, grid_per_dim=18)
        analytic = res["analytic_decay"]
        quad = res["quadrature_overlap"]
        for n in (1, 2, 3):
            self.assertAlmostEqual(quad[n], analytic[n], places=12)
        self.assertLess(analytic[8], 0.005)
        for row in res["pbr_collapse_check"]:
            self.assertGreater(row["epistemic_floor"], 0.0)
            self.assertLess(row["forced_overlap_upper"], 1e-5)
            self.assertLess(row["forced_overlap_upper"], row["epistemic_floor"] * 1e-3)

    def test_fgm_copula_failure_wall_n2(self) -> None:
        res = lab.fgm_copula_failure_wall(grid_per_dim=180)
        self.assertGreaterEqual(res["min_density_fgm"], 0.0)
        for prep, mass in res["masses_fgm"].items():
            self.assertAlmostEqual(mass, 1.0, places=10, msg=f"Bad mass for {prep}")
        self.assertLess(res["marginal_max_err_fgm"], 1e-10)
        self.assertAlmostEqual(res["indep_4way_overlap"], 0.25, places=10)
        self.assertAlmostEqual(res["fgm_4way_overlap"], res["fgm_analytic_overlap"], places=4)
        self.assertLess(res["fgm_4way_overlap"], res["indep_4way_overlap"])
        self.assertAlmostEqual(res["extremal_4way_overlap"], 0.0, places=12)

    def test_validation_guards_work_under_O(self) -> None:
        with self.assertRaises(ValueError):
            lab.require(False, "expected failure")
        with self.assertRaises(ValueError):
            lab.find_n_and_phase(0.0)
        with self.assertRaises(ValueError):
            lab.fgm_joint_density(0, 0, 0.5, 0.5, 1.5)


if __name__ == "__main__":
    unittest.main()
