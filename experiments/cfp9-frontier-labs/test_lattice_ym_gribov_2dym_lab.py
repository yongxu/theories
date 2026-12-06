#!/usr/bin/env python3
"""Unit tests for CFP9b Lattice YM, Gribov Obstruction, & 2D Migdal-Witten Lab (`-B -O` safe)."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import lattice_ym_gribov_2dym_lab as lab


class TestLatticeYMGribov2DYMLab(unittest.TestCase):
    def test_su2_quaternion_group_and_wilson_gauge_invariance(self) -> None:
        res = lab.verify_su2_local_gauge_invariance(lt=4, lx=4, beta=1.7, seed=11)
        self.assertLess(res["action_gauge_err"], 1e-12)
        self.assertLess(res["wilson_loop_gauge_err"], 1e-13)

    def test_osterwalder_schrader_reflection_positivity_and_finite_a_gap(self) -> None:
        res = lab.verify_osterwalder_schrader_positivity(beta=1.4, n_grid=16)
        self.assertGreaterEqual(float(res["u1_transfer_min_eig"]), -1e-12)
        self.assertGreaterEqual(float(res["os_gram_min_eig"]), -1e-13)
        self.assertGreater(float(res["u1_finite_a_mass_gap"]), 0.0)
        self.assertGreater(float(res["su2_finite_a_mass_gap"]), 0.0)
        self.assertGreater(float(res["su2_lambda_0"]), float(res["su2_lambda_half"]))
        self.assertGreater(float(res["su2_lambda_half"]), float(res["su2_lambda_1"]))

    def test_strong_coupling_su2_wilson_loop_area_law_decay(self) -> None:
        res = lab.verify_strong_coupling_area_law(beta=0.85, lt=8, lx=8, n_therm=40, n_meas=90, seed=123)
        sigma = float(res["sigma_exact"])
        self.assertGreater(sigma, 0.5)
        rows = res["loops"]
        self.assertEqual(len(rows), 4)
        for idx in range(len(rows) - 1):
            self.assertGreater(float(rows[idx]["mc_wilson_loop"]), float(rows[idx + 1]["mc_wilson_loop"]))
        for row in rows:
            self.assertLess(float(row["abs_diff"]), 0.05)

    def test_lattice_landau_gauge_gribov_copies_same_orbit_distinct_minima(self) -> None:
        res = lab.verify_lattice_landau_gribov_copies(n_sites=8)
        self.assertLess(float(res["copy_0_landau_residual"]), 1e-11)
        self.assertLess(float(res["copy_1_landau_residual"]), 1e-11)
        self.assertGreater(float(res["copy_0_min_fp_cos"]), 0.0)
        self.assertGreater(float(res["copy_1_min_fp_cos"]), 0.0)
        self.assertLess(float(res["orbit_holonomy_diff"]), 1e-12)
        self.assertGreater(float(res["functional_gap"]), 0.1)

    def test_patch_gluing_obstruction_nonzero_chern_forces_seam_defect(self) -> None:
        res = lab.verify_patch_gluing_obstruction(chern_charge=2, n_theta=64)
        self.assertTrue(bool(res["north_pole_regular"]))
        self.assertTrue(bool(res["south_pole_regular"]))
        self.assertLess(float(res["overlap_transition_err"]), 1e-14)
        self.assertLess(float(res["three_patch_cocycle_err"]), 1e-14)
        self.assertAlmostEqual(float(res["global_section_seam_defect"]), 4.0 * math.pi, places=12)

    def test_migdal_witten_genus_scaling_and_subdivision_invariance(self) -> None:
        z_s2 = lab.migdal_witten_su2_partition_function(0, area=2.0, e2=1.0)
        z_t2 = lab.migdal_witten_su2_partition_function(1, area=2.0, e2=1.0)
        self.assertGreater(z_s2, z_t2)
        res = lab.verify_2d_migdal_witten_exact_area_law(e2=1.2)
        self.assertLess(float(res["subdivision_gluing_err"]), 1e-13)
        self.assertLess(float(res["trivial_rep_norm_err"]), 1e-13)

    def test_migdal_witten_planar_exact_area_law_and_casimir_scaling(self) -> None:
        res = lab.verify_2d_migdal_witten_exact_area_law(e2=1.2)
        self.assertLess(float(res["fund_s2_vs_planar_err"]), 1e-12)
        self.assertLess(float(res["adj_s2_vs_planar_err"]), 1e-12)
        self.assertAlmostEqual(float(res["casimir_ratio"]), 8.0 / 3.0, places=11)
        self.assertAlmostEqual(float(res["sigma_fundamental"]), 0.5 * 1.2 * 0.75, places=11)

    def test_4d_continuum_and_mass_gap_explicitly_unproved(self) -> None:
        res = lab.verify_2d_migdal_witten_exact_area_law(e2=1.0)
        self.assertFalse(bool(res["four_d_continuum_certified"]))
        self.assertIn("4D", str(res["four_d_limitation"]))
        self.assertIn("mass gap", str(res["four_d_limitation"]))

    def test_bessel_i_and_run_all_trials(self) -> None:
        self.assertAlmostEqual(lab.bessel_i(0, 0.0), 1.0, places=14)
        self.assertAlmostEqual(lab.bessel_i(1, 0.0), 0.0, places=14)
        self.assertGreater(lab.bessel_i(0, 1.5), lab.bessel_i(1, 1.5))
        full = lab.run_all_trials()
        self.assertEqual(full["epistemic_note"], lab.NEVER_CERTIFIED_BY_FINITE_LOGS)


if __name__ == "__main__":
    unittest.main(verbosity=2)
