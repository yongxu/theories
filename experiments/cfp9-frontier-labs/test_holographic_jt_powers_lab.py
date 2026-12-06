#!/usr/bin/env python3
"""Unit tests for CFP9b Holographic JT, Powers Type III_lambda, & QEC Lab (`-B -O` safe)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import holographic_jt_powers_lab as lab


class TestHolographicJTPowersLab(unittest.TestCase):
    def test_powers_r_lambda_kms_strip_balance_beta_one(self) -> None:
        res = lab.verify_powers_r_lambda_kms_and_dpi(lam=0.35, max_sites=6, t_strip=0.65)
        self.assertEqual(float(res["beta_kms"]), 1.0)
        self.assertLess(float(res["kms_strip_error"]), 1e-12)

    def test_powers_tracial_divergence_vs_finite_araki_dpi(self) -> None:
        res = lab.verify_powers_r_lambda_kms_and_dpi(lam=0.4, max_sites=8)
        rows = res["slice_scaling"]
        self.assertEqual(len(rows), 8)
        self.assertGreater(float(rows[-1]["vn_entropy"]), 7.0 * float(rows[0]["vn_entropy"]))
        d0 = float(rows[0]["araki_rel_ent"])
        for row in rows:
            self.assertAlmostEqual(float(row["araki_rel_ent"]), d0, places=12)
        self.assertGreater(float(res["dpi_contraction"]), 1e-3)
        self.assertLess(float(res["araki_after_channel"]), float(res["araki_before_channel"]))

    def test_jt_page_curve_crossover_and_unitarity_restoration(self) -> None:
        res = lab.verify_jt_page_curve_saddles()
        t_page = float(res["t_page"])
        self.assertGreater(t_page, 1.0)
        self.assertLess(float(res["crossover_gap_at_t_page"]), 1e-12)
        curve = res["curve"]
        pre = [row for row in curve if float(row["t"]) < t_page - 1e-9]
        post = [row for row in curve if float(row["t"]) > t_page + 1e-9]
        self.assertTrue(len(pre) >= 5 and len(post) >= 5)
        for row in pre:
            self.assertAlmostEqual(float(row["s_gen"]), float(row["s_hawking"]), places=12)
            self.assertLess(float(row["s_hawking"]), float(row["s_island"]))
        for row in post:
            self.assertAlmostEqual(float(row["s_gen"]), float(row["s_island"]), places=12)
            self.assertLess(float(row["s_island"]), float(row["s_hawking"]))

    def test_jt_perturbative_hawking_runaway_and_replica_smoothing(self) -> None:
        res = lab.verify_jt_page_curve_saddles()
        self.assertGreater(float(res["perturbative_runaway_excess"]), 1.0)
        self.assertGreater(float(res["hawking_at_t_max"]), float(res["island_at_t_max"]))
        # At t_Page, 2-saddle replica sum Z_2 = 2 e^{-S_Page} gives S_2 = S_Page - ln(2)
        self.assertGreater(float(res["replica_smoothing_at_t_page"]), 0.5)

    def test_min_cut_ryu_takayanagi_strong_subadditivity_and_complementarity(self) -> None:
        res = lab.verify_min_cut_ryu_takayanagi_ssa()
        self.assertGreater(float(res["s_rt_a"]), 0.0)
        self.assertGreater(float(res["s_rt_b"]), 0.0)
        self.assertGreaterEqual(float(res["ssa_slack"]), -1e-11)
        self.assertLess(float(res["complementarity_err"]), 1e-12)

    def test_three_qutrit_code_one_site_blindness_vs_two_site_wedge_recovery(self) -> None:
        res = lab.verify_three_qutrit_holographic_qec_wedge()
        self.assertTrue(bool(res["one_site_blind"]))
        self.assertTrue(bool(res["two_site_recoverable"]))
        for err in res["one_site_max_mixed_errors"].values():
            self.assertLess(float(err), 1e-13)
        for fid in res["two_site_wedge_fidelities"].values():
            self.assertAlmostEqual(float(fid), 1.0, places=12)

    def test_clpw_crossed_product_trace_and_clock_shift_invariance(self) -> None:
        res = lab.verify_clpw_clock_shift_invariance(c_shifts=(0.0, 1.75, -3.25))
        self.assertLess(float(res["shift_invariance_error"]), 1e-12)
        trials = res["shift_trials"]
        self.assertEqual(len(trials), 3)
        for row in trials:
            self.assertAlmostEqual(float(row["tau_ren"]), 1.0, places=8)
            self.assertGreater(float(row["delta_s_gen"]), 0.0)
        self.assertAlmostEqual(
            float(res["gsl_sigma_production"]),
            float(res["gsl_mutual_info"]) + float(res["gsl_bath_rel_ent"]),
            places=12,
        )

    def test_powers_rejects_invalid_lambda_and_epistemic_wall(self) -> None:
        with self.assertRaises(ValueError):
            lab.powers_site_state(1.0)
        with self.assertRaises(ValueError):
            lab.powers_site_state(0.0)
        self.assertIn("Rule 2", lab.NEVER_CERTIFIED_BY_FINITE_LOGS)

    def test_run_all_trials_complete(self) -> None:
        full = lab.run_all_trials()
        self.assertEqual(full["epistemic_note"], lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertIn("three_qutrit_qec_wedge", full)
        self.assertIn("jt_page_curve", full)


if __name__ == "__main__":
    unittest.main(verbosity=2)
