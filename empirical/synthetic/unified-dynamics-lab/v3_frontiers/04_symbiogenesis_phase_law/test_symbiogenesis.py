"""Unit tests for the Symbiogenesis vs. Replacement Phase Transition Model.

Verifies:
  1. Non-negativity (x_0 >= 0, x_Delta >= 0) and boundedness (u in [0, 1], compact absorbing bounds).
  2. Analytical vs. numerical consistency in extreme limits (kappa_comp = 0 vs kappa_comp = 1).
  3. High-asymmetry asymptotic scaling laws (pure finite friction breakdown, kappa*(Lambda), chi*(Lambda)).
  4. Deterministic random seed reproducibility.
  5. Saved metrics schema and sum-to-one consistency (if results JSON is present).
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "MKL_NUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import json
import unittest
from pathlib import Path

import numpy as np

from symbiogenesis_phase_sim import (
    PHASE_PARASITIC_COLLAPSE,
    PHASE_REPLACEMENT,
    PHASE_SUPPRESSION,
    PHASE_SYMBIOGENESIS,
    SymbiogenesisConfig,
    analytic_asymptotic_floors,
    analytic_autonomous_boundary,
    analytic_critical_chi,
    analytic_critical_kappa,
    analytic_limit_equilibria,
    analytic_suppression_boundary,
    analytic_symbiogenesis_equilibrium,
    simulate_trajectories,
)


class TestSymbiogenesisInvariants(unittest.TestCase):
    """Verify mathematical invariants, analytical limits, and determinism."""

    def setUp(self) -> None:
        self.cfg = SymbiogenesisConfig(T_horizon=60.0, dt=0.05)

    def test_nonnegativity_and_boundedness(self) -> None:
        """States remain strictly non-negative, u in [0, 1], and trajectories stay bounded."""
        lams = np.array([0.5, 1.5, 4.0, 10.0, 50.0])
        kaps = np.array([0.0, 0.25, 0.5, 0.85, 1.0])
        L, K = np.meshgrid(lams, kaps)

        for stochastic in (False, True):
            res = simulate_trajectories(
                L, K, 0.65, self.cfg, stochastic=stochastic, n_seeds=8, seed=123, record_history=True
            )
            hx0 = res["hist_x0"]
            hxd = res["hist_xd"]
            hu = res["hist_u"]

            self.assertTrue(np.all(np.isfinite(hx0)), "x0 must remain finite")
            self.assertTrue(np.all(np.isfinite(hxd)), "x_Delta must remain finite")
            self.assertTrue(np.all(np.isfinite(hu)), "u must remain finite")

            self.assertTrue(np.all(hx0 >= 0.0), "x0 must remain non-negative")
            self.assertTrue(np.all(hxd >= 0.0), "x_Delta must remain non-negative")
            self.assertTrue(np.all((hu >= 0.0) & (hu <= 1.0)), "u must remain in [0, 1]")

            # Absorbing compact bound: even at Lambda=50, biomass stays well below trivial upper bound
            self.assertLess(float(np.max(hx0)), 50.0)
            self.assertLess(float(np.max(hxd)), 200.0)

    def test_extreme_limit_kappa_zero(self) -> None:
        """At kappa_comp=0, analytical regimes (Suppression, Parasitic Collapse, Replacement) match simulation."""
        chi = 0.65
        test_cases = [
            (1.0, PHASE_SUPPRESSION),
            (2.4, PHASE_PARASITIC_COLLAPSE),
            (7.0, PHASE_REPLACEMENT),
        ]
        for lam, expected_phase in test_cases:
            ana = analytic_limit_equilibria(lam, 0.0, chi, self.cfg)
            self.assertEqual(ana["phase"], expected_phase)

            sim = simulate_trajectories(lam, 0.0, chi, self.cfg, stochastic=False)
            self.assertEqual(int(sim["phase"][0]), expected_phase)
            self.assertAlmostEqual(float(sim["x0"][0]), ana["x0"], places=3)
            self.assertAlmostEqual(float(sim["xd"][0]), ana["xd"], places=3)
            self.assertAlmostEqual(float(sim["u"][0]), ana["u"], places=3)

    def test_extreme_limit_kappa_one(self) -> None:
        """At kappa_comp=1, analytical symbiogenesis equilibrium matches deterministic trajectory."""
        chi = 0.65
        # Low Lambda -> Suppression
        ana_low = analytic_limit_equilibria(1.0, 1.0, chi, self.cfg)
        self.assertEqual(ana_low["phase"], PHASE_SUPPRESSION)
        sim_low = simulate_trajectories(1.0, 1.0, chi, self.cfg, stochastic=False)
        self.assertEqual(int(sim_low["phase"][0]), PHASE_SUPPRESSION)
        self.assertAlmostEqual(float(sim_low["x0"][0]), ana_low["x0"], places=3)
        self.assertLess(float(sim_low["xd"][0]), 1e-3)

        # Moderate & high Lambda -> Symbiogenetic Integration with exact fixed-point match
        for lam in (3.0, 7.0, 20.0):
            ana_sym = analytic_limit_equilibria(lam, 1.0, chi, self.cfg)
            self.assertEqual(ana_sym["phase"], PHASE_SYMBIOGENESIS)
            sim_sym = simulate_trajectories(lam, 1.0, chi, self.cfg, stochastic=False)
            self.assertEqual(int(sim_sym["phase"][0]), PHASE_SYMBIOGENESIS)
            self.assertAlmostEqual(float(sim_sym["x0"][0]), ana_sym["x0"], places=3)
            self.assertAlmostEqual(float(sim_sym["xd"][0]), ana_sym["xd"], places=3)
            self.assertAlmostEqual(float(sim_sym["u"][0]), 1.0, places=4)
            # Lane-Martin superlinear capacity expansion: x0* > K0 and ratio > 1
            self.assertGreater(float(sim_sym["x0"][0]), self.cfg.K0)
            self.assertGreater(float(sim_sym["superlinear_ratio"][0]), 1.5)

    def test_high_asymmetry_friction_breakdown_and_critical_boundaries(self) -> None:
        """Verify finite switching friction fails at high Lambda and kappa*, chi* converge asymptotically."""
        floors = analytic_asymptotic_floors(0.99, self.cfg)
        lam_break = floors["lambda_fric_breakdown"]
        # Even with chi=0.99 and kappa=0, Lambda > lam_break cannot sustain symbiogenesis
        res_fail = simulate_trajectories(
            np.array([2.0, 5.0, 25.0]), 0.0, 0.99, self.cfg, stochastic=True, n_seeds=8, seed=77
        )
        self.assertGreater(2.0, lam_break)
        self.assertTrue(np.all(res_fail["phase"] != PHASE_SYMBIOGENESIS))

        # Monotonic convergence of kappa*(Lambda) to kappa*(inf)
        lams = np.array([2.0, 5.0, 10.0, 50.0, 500.0])
        k_curve = analytic_critical_kappa(lams, 0.65, self.cfg, psi=1.0)
        self.assertTrue(np.all(np.diff(k_curve) > 0.0), "kappa*(Lambda) must increase monotonically")
        k_inf = analytic_asymptotic_floors(0.65, self.cfg)["kappa_star_inf"]
        self.assertAlmostEqual(float(k_curve[-1]), k_inf, places=2)

        # Bracketing test: just below kappa*(10) -> no symbiogenesis; just above -> symbiogenesis
        k10 = float(analytic_critical_kappa(10.0, 0.65, self.cfg))
        sim_below = simulate_trajectories(10.0, k10 - 0.06, 0.65, self.cfg, stochastic=False)
        sim_above = simulate_trajectories(10.0, k10 + 0.06, 0.65, self.cfg, stochastic=False)
        self.assertEqual(int(sim_below["phase"][0]), PHASE_REPLACEMENT)
        self.assertEqual(int(sim_above["phase"][0]), PHASE_SYMBIOGENESIS)

        # chi*(Lambda, kappa=0.55) bracketing at Lambda=10
        chi10 = float(analytic_critical_chi(10.0, 0.55, self.cfg, psi=0.96))
        self.assertGreater(chi10, 0.0)
        self.assertLess(chi10, 1.0)
        sim_chi_lo = simulate_trajectories(10.0, 0.55, chi10 - 0.08, self.cfg, stochastic=False)
        sim_chi_hi = simulate_trajectories(10.0, 0.55, chi10 + 0.08, self.cfg, stochastic=False)
        self.assertEqual(int(sim_chi_lo["phase"][0]), PHASE_REPLACEMENT)
        self.assertEqual(int(sim_chi_hi["phase"][0]), PHASE_SYMBIOGENESIS)

    def test_deterministic_seed_reproducibility(self) -> None:
        """Identical seeds yield bitwise identical trajectories; distinct seeds differ."""
        lams = np.linspace(1.0, 8.0, 8)
        kaps = np.linspace(0.1, 0.9, 8)
        r1 = simulate_trajectories(lams, kaps, 0.65, self.cfg, stochastic=True, n_seeds=8, seed=999)
        r2 = simulate_trajectories(lams, kaps, 0.65, self.cfg, stochastic=True, n_seeds=8, seed=999)
        r3 = simulate_trajectories(lams, kaps, 0.65, self.cfg, stochastic=True, n_seeds=8, seed=1000)

        np.testing.assert_array_equal(r1["x0"], r2["x0"])
        np.testing.assert_array_equal(r1["xd"], r2["xd"])
        np.testing.assert_array_equal(r1["u"], r2["u"])
        np.testing.assert_array_equal(r1["phase"], r2["phase"])
        self.assertFalse(np.array_equal(r1["x0"], r3["x0"]))

    def test_results_json_consistency(self) -> None:
        """Validate saved symbiogenesis_metrics.json invariants if already generated."""
        metrics_path = Path(__file__).resolve().parent / "results" / "symbiogenesis_metrics.json"
        if not metrics_path.exists():
            self.skipTest("Metrics JSON not yet generated")
        data = json.loads(metrics_path.read_text(encoding="utf-8"))
        self.assertGreaterEqual(data["exp_a_2d_phase_chi65"]["n_seeds"], 8)
        self.assertLess(data["runtime_seconds"], 35.0)
        fracs = data["exp_a_2d_phase_chi65"]["phase_fractions"]
        self.assertAlmostEqual(sum(fracs.values()), 1.0, places=6)
        for name, val in fracs.items():
            self.assertGreater(val, 0.05, f"Phase {name} must emerge with non-trivial area")


if __name__ == "__main__":
    unittest.main(verbosity=2)
