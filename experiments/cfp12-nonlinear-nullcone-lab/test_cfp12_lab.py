#!/usr/bin/env python3
"""Unit tests for CFP12 numerical labs (pure stdlib, -B -O -W error safe, zero bare asserts)."""
from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import nonlinear_gravity_solutions_lab as nl_lab  # noqa: E402
import nullcone_mogni_walls_lab as mg_lab  # noqa: E402

NEVER_CERTIFIED_BY_FINITE_LOGS = True
HOME_NEEDLE = "/" + "Users" + "/"


class CFP12LabTests(unittest.TestCase):
    def test_palatini_deser_split_exact(self) -> None:
        res = nl_lab.deser_palatini_split_trial()
        self.assertLess(res["abs_split_error"], 1e-14)

    def test_weak_field_ricci_second_order_convergence(self) -> None:
        res = nl_lab.weak_field_convergence_trial()
        errs = res["gauss_errors"]
        self.assertEqual(len(errs), 3)
        for row in errs:
            self.assertLess(row["err_over_eps2"], 5.0)
        self.assertLess(errs[1]["abs_err"] / errs[0]["abs_err"], 0.30)
        self.assertLess(errs[2]["abs_err"] / errs[1]["abs_err"], 0.30)
        self.assertLess(abs(res["point_mass_R00"]), 1e-7)

    def test_schwarzschild_exact_vacuum_and_kretschmann(self) -> None:
        res = nl_lab.schwarzschild_exact_trial()
        self.assertLess(res["max_ricci"], 1e-7)
        self.assertLess(res["max_einstein"], 1e-7)
        self.assertLess(res["kretschmann_rel_err"], 1e-4)
        self.assertLess(res["max_bianchi_div"], 1e-5)
        self.assertAlmostEqual(res["r_photon_sphere"], 1.5 * res["r_horizon"])

    def test_pp_wave_quadrupole_vs_nonharmonic(self) -> None:
        res = nl_lab.pp_wave_brinkmann_trial()
        self.assertLess(res["quadrupole_max_einstein"], 1e-7)
        self.assertAlmostEqual(res["nonharmonic_R_uu"], res["nonharmonic_expected_R_uu"], places=5)
        self.assertGreater(res["nonharmonic_R_uu"], 1.0)

    def test_flrw_and_bondi_dissipation(self) -> None:
        res = nl_lab.flrw_and_bondi_trial()
        self.assertLess(res["flrw_G00_err"], 1e-6)
        self.assertLess(abs(res["flrw_G11_dust_pressure"]), 1e-6)
        self.assertLess(res["flrw_max_bianchi_div"], 1e-5)
        self.assertTrue(res["bondi_monotone_nonincreasing"])
        self.assertLess(res["bondi_final_mass"], res["bondi_initial_mass"])

    def test_finite_gn_uv_damping_vs_perturbative(self) -> None:
        res = mg_lab.finite_gn_uv_damping_trial()
        self.assertTrue(res["uv_suppressed"])
        self.assertTrue(res["pert_flat_one"])

    def test_mogni_three_walls(self) -> None:
        w1 = mg_lab.mogni_wall1_clock_cap_trial()
        self.assertTrue(w1["large_N_empty_below_cap"])
        w2 = mg_lab.mogni_wall2_shear_commutator_trial()
        self.assertTrue(w2["focuses_at_zero_comm"])
        self.assertTrue(w2["defocuses_past_threshold"])
        w3 = mg_lab.mogni_wall3_identity_gluing_trial()
        self.assertTrue(w3["agree_on_prefix"])
        self.assertTrue(w3["split_past_prefix"])
        self.assertGreater(len(w3["dims_exceeding_B"]), 0)

    def test_python_hygiene_and_boundary_flags(self) -> None:
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(nl_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(mg_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        for py in (
            HERE / "nonlinear_gravity_solutions_lab.py",
            HERE / "nullcone_mogni_walls_lab.py",
            Path(__file__).resolve(),
        ):
            src = py.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py.name)
            tree = ast.parse(src, filename=str(py))
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], py.name)


if __name__ == "__main__":
    unittest.main()
