#!/usr/bin/env python3
"""Unit tests for CFP7 Pillar 2 High-Dimensional Quantum Reconstruction Lab (`-B -O` safe)."""
from __future__ import annotations

import random
import sys
import unittest

sys.dont_write_bytecode = True

import highdim_recon_lab as lab


class TestHighDimReconLab(unittest.TestCase):
    def test_tomo_dim_two_qubit_refutations_and_complex(self) -> None:
        self.assertEqual(lab.tomo_dim(1, 2), 3)
        self.assertEqual(lab.tomo_dim(1, 4), 10)
        self.assertEqual(lab.tomo_gap(1, 2, 2), 1)
        self.assertEqual(lab.tomo_dim(2, 2), 4)
        self.assertEqual(lab.tomo_dim(2, 4), 16)
        self.assertEqual(lab.tomo_gap(2, 2, 2), 0)
        self.assertEqual(lab.tomo_dim(4, 2), 6)
        self.assertEqual(lab.tomo_dim(4, 4), 28)
        self.assertEqual(lab.tomo_gap(4, 2, 2), -8)

    def test_tomo_grid_selection_d_2_to_12_r_1_to_6(self) -> None:
        rows = lab.scan_tomo_grid(d_min=2, d_max=12, r_min=1, r_max=6)
        self.assertEqual(len(rows), 6 * 11 * 11)
        local_rs = {row["r"] for row in rows if row["local_tomographic"]}
        self.assertEqual(local_rs, {2})
        for row in rows:
            r = int(row["r"])
            gap = int(row["gap"])
            if r == 1:
                self.assertGreater(gap, 0)
            elif r == 2:
                self.assertEqual(gap, 0)
            else:
                self.assertLess(gap, 0)

    def test_two_qubit_real_vs_complex_blindness(self) -> None:
        res = lab.simulate_two_qubit_real_blindness()
        self.assertEqual(res["num_real_local_correlators"], 9)
        self.assertEqual(res["num_imaginary_single_y"], 6)
        self.assertEqual(res["num_hidden_real_nonlocal"], 1)
        self.assertAlmostEqual(float(res["yy_expectation_plus"]), 1.0, places=12)
        self.assertAlmostEqual(float(res["yy_expectation_minus"]), -1.0, places=12)
        self.assertAlmostEqual(float(res["complex_local_povm_prob_plus"]), 0.5, places=12)
        self.assertAlmostEqual(float(res["complex_local_povm_prob_minus"]), 0.0, places=12)
        self.assertAlmostEqual(float(res["purity_plus"]), 0.5, places=12)
        self.assertAlmostEqual(float(res["purity_minus"]), 0.5, places=12)

    def test_kronecker_purity_multiplicativity(self) -> None:
        rng = random.Random(2026)
        for d_a, d_b in ((2, 3), (3, 2), (2, 4), (3, 3)):
            rho_a = lab.random_density_matrix(d_a, rng)
            rho_b = lab.random_density_matrix(d_b, rng)
            rho_ab = lab.mat_kron(rho_a, rho_b)
            p_a = lab.density_purity(rho_a)
            p_b = lab.density_purity(rho_b)
            p_ab = lab.density_purity(rho_ab)
            self.assertAlmostEqual(p_ab, p_a * p_b, places=11)
            self.assertGreaterEqual(p_ab, 1.0 / (d_a * d_b) - 1e-11)
            self.assertLessEqual(p_ab, 1.0 + 1e-11)

    def test_gell_mann_bloch_purity_d3_and_d4(self) -> None:
        d3 = lab.verify_gell_mann_bloch_and_purity(3)
        self.assertEqual(int(d3["num_generators"]), 8)
        self.assertAlmostEqual(d3["min_purity"], 1.0 / 3.0, places=11)
        self.assertAlmostEqual(d3["max_purity"], 1.0, places=11)
        self.assertLess(d3["max_recon_err"], 1e-11)
        self.assertLess(d3["max_bloch_purity_err"], 1e-11)
        self.assertLess(d3["non_psd_sphere_min_eig"], -1e-6)

        d4 = lab.verify_gell_mann_bloch_and_purity(4)
        self.assertEqual(int(d4["num_generators"]), 15)
        self.assertAlmostEqual(d4["min_purity"], 0.25, places=11)
        self.assertAlmostEqual(d4["max_purity"], 1.0, places=11)
        self.assertLess(d4["max_recon_err"], 1e-11)
        self.assertLess(d4["max_bloch_purity_err"], 1e-11)
        self.assertLess(d4["non_psd_sphere_min_eig"], -1e-6)

    def test_busch_born_uniqueness_d3_d4_and_d2_wall(self) -> None:
        b3 = lab.busch_born_tomographic_reconstruction(3)
        self.assertLess(b3["recon_err"], 1e-11)
        self.assertLess(b3["max_fresh_povm_err"], 1e-11)

        b4 = lab.busch_born_tomographic_reconstruction(4)
        self.assertLess(b4["recon_err"], 1e-11)
        self.assertLess(b4["max_fresh_povm_err"], 1e-11)

        wall = lab.verify_d2_non_born_wall()
        self.assertGreaterEqual(int(wall["tested_projectors"]), 20)
        self.assertEqual(wall["v_projZ0"], 1.0)
        self.assertEqual(wall["v_projXPlus"], 1.0)
        self.assertFalse(bool(wall["born_compatible"]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
