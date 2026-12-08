#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unittest suite for PGA4 Track 3 SI-Unit QG Predictions."""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import si_unit_qg_predictions_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


class PGA4SIUnitQGPredictionsTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)

    def test_preregistration_schema_and_sha256_integrity(self) -> None:
        prereg, sha = lab.load_preregistration()
        self.assertTrue(prereg["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(len(sha), 64)
        self.assertEqual(len(prereg["predictions"]), 9)
        results = lab.run_all()
        self.assertEqual(results["preregistration_sha256"], sha)

    def test_codata_planck_scales(self) -> None:
        prereg, _ = lab.load_preregistration()
        planck = lab.derived_planck_scales(prereg["codata_constants_si"])
        self.assertAlmostEqual(planck["l_P_m"], 1.616255e-35, delta=1e-40)
        self.assertAlmostEqual(planck["t_P_s"], 5.391247e-44, delta=1e-49)
        self.assertAlmostEqual(planck["m_P_kg"], 2.176434e-8, delta=1e-13)
        self.assertAlmostEqual(planck["E_P_GeV"], 1.220890e19, delta=1e14)

    def test_bmv_compactness_scaling_and_unobservability(self) -> None:
        results = lab.run_all()
        bmv = results["regimes"]["bmv_2mass_3mass"]
        nom = bmv["nominal"]
        self.assertGreater(nom["delta_phi_N_rad"], 0.5)
        self.assertLess(nom["delta_phi_N_rad"], 1.0)
        self.assertGreater(nom["delta_phi_N_3mass_min_pair_rad"], 0.3)
        self.assertLessEqual(nom["rel_err_compactness_ratio"], 1e-14)
        self.assertGreater(nom["compactness"], 1e-38)
        self.assertLess(nom["compactness"], 1e-36)
        self.assertLess(bmv["max_sweep_delta_phi_NA_rad"], 1e-33)

    def test_atom_interferometer_redshift_vs_causal_set_bound(self) -> None:
        results = lab.run_all()
        atom = results["regimes"]["atom_interferometer"]
        self.assertGreater(atom["delta_phi_redshift_100m_rad"], 40.0)
        self.assertGreater(atom["delta_phi_qrf_1cm_rad"], 4e-3)
        self.assertGreater(atom["qrf_1cm_snr_over_phase_floor"], 400.0)
        self.assertLess(atom["poisson_strain_n4_inv_sqrt"], 1e-70)
        self.assertLess(atom["poisson_strain_beam_inv_sqrt"], 1e-70)
        self.assertLess(atom["linear_planck_strain"], 1e-36)

    def test_bbh_horizon_compactness_lift_and_echoes(self) -> None:
        results = lab.run_all()
        bbh = results["regimes"]["bbh_ringdown"]
        self.assertEqual(bbh["compactness"], 0.5)
        self.assertGreater(bbh["compactness_lift_vs_bmv"], 1e37)
        self.assertGreaterEqual(bbh["dt_echo_30msun_s"], 0.04)
        self.assertLessEqual(bbh["dt_echo_30msun_s"], 0.08)
        self.assertGreaterEqual(bbh["dt_echo_1e6msun_s"], 1500.0)
        self.assertLessEqual(bbh["dt_echo_1e6msun_s"], 2500.0)
        self.assertGreater(bbh["min_echo_over_tau_qnm"], 30.0)
        self.assertGreater(bbh["inv_ln_rs_lp_1e6msun"], 1.0 / bbh["lisa_mbhb_ringdown_snr"])
        self.assertLess(bbh["max_local_planck_qnm_shift"], 1e-78)

    def test_grb_simpson_convergence_and_liv_exclusion(self) -> None:
        i_coarse = lab._simpson_cosmological_liv_integral(0.903, 0.315, 0.685, steps=500)
        i_fine = lab._simpson_cosmological_liv_integral(0.903, 0.315, 0.685, steps=4000)
        self.assertLess(abs(i_coarse - i_fine), 1e-12)

        results = lab.run_all()
        grb = results["regimes"]["grb_dispersion"]
        self.assertEqual(grb["fermi_grb090510"]["dt_cs_s"], 0.0)
        self.assertEqual(grb["lhaaso_grb221009a"]["dt_cs_s"], 0.0)
        self.assertGreater(grb["fermi_grb090510"]["e_qg1_over_E_P"], 1.3)
        self.assertGreater(grb["lhaaso_grb221009a"]["e_qg1_over_E_P"], 10.0)
        self.assertFalse(grb["fermi_grb090510"]["naive_liv1_survived"])
        self.assertFalse(grb["lhaaso_grb221009a"]["naive_liv1_survived"])

    def test_3qubit_qrf_holonomy_exact_8x8_and_abelian_control(self) -> None:
        for g in (0.05, 0.1, 0.25, 0.5):
            non_ab = lab.exact_3qubit_qrf_holonomy(g, abelian_control=False)
            ab = lab.exact_3qubit_qrf_holonomy(g, abelian_control=True)
            self.assertLess(non_ab["abs_diff_vs_analytic"], 1e-14)
            self.assertAlmostEqual(ab["D_hol_exact"], 0.0, places=15)
            self.assertGreater(non_ab["D_hol_exact"], g)

        results = lab.run_all()
        sim = results["regimes"]["analogue_simulators"]
        self.assertLess(sim["max_qnec_tau_over_t2"], 0.05)
        self.assertGreaterEqual(sim["min_holonomy_d_geff005"], 0.05)
        self.assertGreaterEqual(sim["min_snr_geff005"], 1.2)
        self.assertGreaterEqual(sim["min_snr_geff05"], 10.0)

    def test_results_files_match_and_preserve_defeats(self) -> None:
        results = lab.run_all()
        self.assertEqual(results["scoreboard"], {"supported": 5, "defeated": 4, "total": 9})
        verdict_map = {v["id"]: v["verdict"] for v in results["verdicts"]}
        self.assertEqual(
            verdict_map,
            {
                "P_SI_1A": "SUPPORTED",
                "P_SI_1B": "DEFEATED",
                "P_SI_2A": "SUPPORTED",
                "P_SI_2B": "DEFEATED",
                "P_SI_3A": "SUPPORTED",
                "P_SI_3B": "DEFEATED",
                "P_SI_4A": "SUPPORTED",
                "P_SI_4B": "DEFEATED",
                "P_SI_5": "SUPPORTED",
            },
        )
        self.assertTrue(lab.RESULTS_JSON_PATH.exists(), "Run --write before unit tests")
        self.assertTrue(lab.RESULTS_MD_PATH.exists(), "Run --write before unit tests")
        written = json.loads(lab.RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        self.assertEqual(written["preregistration_sha256"], results["preregistration_sha256"])
        self.assertEqual(written["scoreboard"], results["scoreboard"])
        self.assertTrue(written["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        md_text = lab.RESULTS_MD_PATH.read_text(encoding="utf-8")
        self.assertNotIn(HOME_NEEDLE, md_text)
        self.assertIn(results["preregistration_sha256"], md_text)
        for pid in ("P_SI_1B", "P_SI_2B", "P_SI_3B", "P_SI_4B"):
            self.assertIn(pid, md_text)
            self.assertIn("DEFEATED", md_text)


if __name__ == "__main__":
    unittest.main()
