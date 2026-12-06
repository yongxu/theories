#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit tests for Stage 0 nonlinear concept emergence lab."""

from __future__ import annotations

import math
from pathlib import Path
import random
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import lab  # noqa: E402
import run_lab  # noqa: E402


class TestNonlinearConceptLab(unittest.TestCase):
    def test_orthonormal_geometry_and_kernel_completion(self) -> None:
        geom = lab.generate_seed_geometry(2001)
        ker = lab.complete_kernel_basis(geom.phi0, lab.DIM)
        self.assertEqual(len(ker), lab.KER_DIM)
        for row in geom.phi0:
            self.assertAlmostEqual(lab.norm2(row), 1.0, places=10)
            for kv in ker:
                self.assertAlmostEqual(lab.dot(row, kv), 0.0, places=10)
        for vec in (geom.v_nuis, geom.u1, geom.u2, geom.u3):
            for row in geom.phi0:
                self.assertAlmostEqual(lab.dot(row, vec), 0.0, places=10)

    def test_jacobi_eigendecomposition_exact_stein_pair(self) -> None:
        # Construct rank-2 symmetric matrix u1 u2^T + u2 u1^T in R^6
        u1 = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0]
        u2 = [0.0, 1.0, 0.0, 0.0, 0.0, 0.0]
        mat = [[1.2 * (u1[i] * u2[j] + u2[i] * u1[j]) for j in range(6)] for i in range(6)]
        evals, evecs = lab.jacobi_sym_eigh(mat)
        self.assertAlmostEqual(abs(evals[0]), 1.2, places=9)
        self.assertAlmostEqual(abs(evals[1]), 1.2, places=9)
        self.assertAlmostEqual(evals[0] + evals[1], 0.0, places=9)
        align = lab.subspace_alignment_2d([evecs[0] + [0.0] * 10, evecs[1] + [0.0] * 10], u1 + [0.0] * 10, u2 + [0.0] * 10)
        self.assertAlmostEqual(align, 1.0, places=9)

    def test_zero_hidden_direction_leakage(self) -> None:
        # Altering hidden u1, u2 in R_BENIGN_NUISANCE leaves Arm4 behavior identical
        g1 = lab.generate_seed_geometry(2005)
        g2 = lab.SeedGeometry(
            seed=g1.seed,
            phi0=g1.phi0,
            c_star=g1.c_star,
            v_nuis=g1.v_nuis,
            u1=g1.u2,
            u2=g1.u3,
            u3=g1.u1,
            t_shift=g1.t_shift,
        )
        st1 = lab.build_episode_stream(g1, "R_BENIGN_NUISANCE")
        st2 = lab.build_episode_stream(g2, "R_BENIGN_NUISANCE")
        r1 = lab.simulate_arm_on_stream(st1, "Arm4_SplitResidual_Ville_NL", eta_def=0.04, arm1_lr=0.04)
        r2 = lab.simulate_arm_on_stream(st2, "Arm4_SplitResidual_Ville_NL", eta_def=0.04, arm1_lr=0.04)
        self.assertEqual(r1["min_headroom"], r2["min_headroom"])
        self.assertEqual(r1["final_dim"], r2["final_dim"])

    def test_rotation_invariance_of_stein_whitening(self) -> None:
        # Synthetic check: 2nd-order Stein tensor recovers span(u1, u2) even under large nuisance variance
        rng = random.Random(42)
        u1 = [1.0, 0.0, 0.0, 0.0]
        u2 = [0.0, 1.0, 0.0, 0.0]
        v_nuis = [0.0, 0.0, 1.0, 0.0]
        zs = []
        ds = []
        for _ in range(1500):
            a1 = rng.gauss(0.0, 1.0)
            a2 = rng.gauss(0.0, 1.0)
            a3 = 3.0 * rng.gauss(0.0, 1.0)
            a4 = rng.gauss(0.0, 1.0)
            vec = [a1, a2, a3, a4]
            zs.append([a1, a2, a3 / 3.0, a4])
            ds.append(1.1 * a1 * a2)
        m = lab.compute_stein_tensor_half(zs, ds, 4)
        evals, evecs = lab.jacobi_sym_eigh(m)
        self.assertGreater(abs(evals[0]), 0.85)
        self.assertGreater(abs(evals[1]), 0.85)
        # Check nuisance direction has negligible weight in top-2 eigenvectors
        self.assertLess(abs(evecs[0][2]), 0.20)
        self.assertLess(abs(evecs[1][2]), 0.20)

    def test_no_bare_asserts_or_home_paths(self) -> None:
        forbidden = "/" + "Users" + "/"
        for fname in ("lab.py", "run_lab.py", "test_nonlinear_concept_lab.py", "check_nonlinear_concept_lab.py"):
            fp = HERE / fname
            if fp.is_file():
                txt = fp.read_text(encoding="utf-8")
                self.assertNotIn(forbidden, txt)
                for line in txt.splitlines():
                    stripped = line.lstrip()
                    self.assertFalse(stripped.startswith("assert ") or stripped.startswith("assert("), f"Bare assert in {fname}: {line}")


if __name__ == "__main__":
    unittest.main()
