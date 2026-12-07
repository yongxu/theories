#!/usr/bin/env python3
"""Unit tests for CFP14 Approximate HSMI & Two-Sided Effective Window Lab."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import approx_hsmi_window_lab as lab


class TestApproxHSMIWindowLab(unittest.TestCase):
    def test_epistemic_exports_and_hygiene(self) -> None:
        self.assertIs(lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        self.assertEqual(lab.OVERALL_CERTIFICATION, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for filename in ("approx_hsmi_window_lab.py", "test_approx_hsmi_window_lab.py"):
            text = (Path(_HERE) / filename).read_text(encoding="utf-8")
            self.assertNotIn("/" + "Users/", text)
            for line in text.splitlines():
                stripped = line.lstrip()
                self.assertFalse(
                    stripped.startswith("assert ") or stripped.startswith("assert("),
                    f"bare assert found in {filename}: {stripped}",
                )

    def test_sheared_l2_approx_hsmi_scaling(self) -> None:
        res = lab.verify_sheared_l2_approx_hsmi()
        self.assertLess(float(res["zero_defect_err"]), 1e-12)
        self.assertLess(float(res["max_unitarity_err"]), 1e-11)
        self.assertIs(bool(res["all_bounded_by_approx_hsmi"]), True)
        rows = res["dx_scaling"]
        self.assertEqual(len(rows), 5)
        positive_rows = [r for r in rows if float(r["delta_x"]) > 0.0]
        for idx in range(len(positive_rows) - 1):
            self.assertGreater(
                float(positive_rows[idx + 1]["normalized_defect"]),
                float(positive_rows[idx]["normalized_defect"]),
            )
        # Quadratic scaling in delta_x: defect / dx^2 stays tightly clustered
        self.assertLess(float(res["max_dx_sq_ratio_spread"]), 0.05)
        # Linear scaling in perturbation amplitude
        sweep = res["perturbation_sweep"]
        ratios = [float(r["defect_over_eps_ir"]) for r in sweep]
        self.assertLess(max(ratios) - min(ratios), 0.05)

    def test_weakly_curved_clpw_focusing_phase_and_cshift(self) -> None:
        res = lab.verify_weakly_curved_clpw_focusing_phase()
        self.assertLess(float(res["max_tau_c_err"]), 1e-8)
        self.assertLess(float(res["max_cshift_d2_drift"]), 1e-10)
        self.assertIs(bool(res["below_l_curv_all_survive"]), True)
        self.assertIs(bool(res["above_l_curv_all_break"]), True)
        rows = res["phase_diagram"]
        self.assertEqual(len(rows), 18)
        # At exact L_curv boundary, eps_ir == shear_margin and s_gen_d2 <= 1e-12
        boundary_rows = [r for r in rows if abs(float(r["dx_over_l_curv"]) - 1.0) < 1e-12]
        self.assertEqual(len(boundary_rows), 3)
        for row in boundary_rows:
            self.assertAlmostEqual(
                float(row["eps_ir"]), float(row["shear_margin"]), places=12
            )
            self.assertLessEqual(float(row["s_gen_d2"]), 1e-9)

    def test_finite_capacity_uv_remainder_and_countermodels(self) -> None:
        res = lab.verify_finite_capacity_uv_remainder()
        self.assertLess(float(res["planck_sq_identity_err"]), 1e-15)
        cap_rows = res["capacity_scaling"]
        for idx in range(len(cap_rows) - 1):
            self.assertLess(
                float(cap_rows[idx + 1]["ell_p"]), float(cap_rows[idx]["ell_p"])
            )
        self.assertIs(bool(res["coarse_uv_all_hold"]), True)
        self.assertIs(bool(res["coarse_uv_monotone_decay"]), True)

        sub = res["sub_planck_countermodel"]
        self.assertIs(bool(sub["black_hole_localization_wall"]), True)
        self.assertGreater(float(sub["r_s_over_dx"]), 1.0)
        self.assertLess(float(sub["discrete_s_rel_d2"]), 0.0)

        kr = res["kr_phase_countermodel"]
        self.assertLess(float(kr["supercritical_final_ratio"]), 1e-6)
        self.assertIs(bool(kr["subcritical_destroys_window"]), True)
        self.assertGreater(float(kr["subcritical_final_ratio"]), 1e6)

    def test_two_sided_u_shaped_window_optimum_and_nonemptiness(self) -> None:
        res = lab.verify_two_sided_u_shaped_window()
        self.assertLess(float(res["dx_rel_err"]), 1e-8)
        self.assertLess(float(res["eps_rel_err"]), 1e-12)
        self.assertIs(bool(res["u_shape_strict"]), True)
        self.assertIs(bool(res["deriv_neg_below_star"]), True)
        self.assertIs(bool(res["deriv_pos_above_star"]), True)
        self.assertIs(bool(res["tau_below_empty"]), True)
        self.assertIs(bool(res["tau_exact_achievable"]), True)
        win = res["tau_above_window"]
        self.assertLess(float(win["dx_minus"]), float(res["dx_star_analytic"]))
        self.assertGreater(float(win["dx_plus"]), float(res["dx_star_analytic"]))
        self.assertAlmostEqual(
            float(win["defect_at_dx_minus"]), float(win["tau"]), places=12
        )
        self.assertAlmostEqual(
            float(win["defect_at_dx_plus"]), float(win["tau"]), places=12
        )
        self.assertIs(bool(win["midpoint_inside"]), True)

    def test_finite_window_prefix_counterexample(self) -> None:
        res = lab.verify_finite_window_prefix_counterexample()
        self.assertIs(res["never_certified_by_finite_logs"], True)
        self.assertIs(res["certified_by_prefix"], False)
        self.assertEqual(float(res["max_prefix_log_diff"]), 0.0)
        self.assertIs(bool(res["prefix_all_within_tau"]), True)
        self.assertIs(bool(res["blind_breaches_window_and_qnec"]), True)
        self.assertLess(float(res["safe_post_defect"]), float(res["tau"]))
        self.assertGreater(float(res["blind_post_defect"]), float(res["tau"]))
        self.assertGreater(float(res["safe_post_d2"]), 0.0)
        self.assertLess(float(res["blind_post_d2"]), -float(res["tau"]))

    def test_invalid_inputs_and_run_all_trials(self) -> None:
        with self.assertRaises(ValueError):
            lab.horizon_newton_constant(1.0, 0.0)
        with self.assertRaises(ValueError):
            lab.total_window_defect(0.5, 0.2, 0.01, 10.0, 0.0)
        full = lab.run_all_trials()
        self.assertIs(full["never_certified_by_finite_logs"], True)
        self.assertEqual(full["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("two_sided_u_shaped_window", full)
        self.assertIn("finite_window_prefix_counterexample", full)


if __name__ == "__main__":
    unittest.main(verbosity=2)
