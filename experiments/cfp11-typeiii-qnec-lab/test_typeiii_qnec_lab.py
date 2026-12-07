#!/usr/bin/env python3
"""Unit tests for CFP11 Type III AQFT, HSMI, Connes Cocycle, QNEC, & CLPW Lab."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import typeiii_hsmi_cocycle_lab as lab


class TestTypeIIIQNECLab(unittest.TestCase):
    def test_epistemic_exports_and_hygiene(self) -> None:
        self.assertIs(lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        self.assertEqual(lab.OVERALL_CERTIFICATION, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for filename in ("typeiii_hsmi_cocycle_lab.py", "test_typeiii_qnec_lab.py"):
            text = (Path(_HERE) / filename).read_text(encoding="utf-8")
            self.assertNotIn("/" + "Users/", text)
            for line in text.splitlines():
                stripped = line.lstrip()
                self.assertFalse(
                    stripped.startswith("assert ") or stripped.startswith("assert("),
                    f"bare assert found in {filename}: {stripped}",
                )

    def test_borchers_wiesbrock_hsmi_and_misaligned_countermodel(self) -> None:
        res = lab.verify_borchers_wiesbrock_hsmi()
        self.assertGreater(float(res["p_expectation_pos"]), 0.0)
        self.assertLess(float(res["uhp_contraction_norm_sq"]), 1.0)
        self.assertLess(float(res["commutator_err"]), 1e-12)
        self.assertLess(float(res["max_unitarity_err"]), 1e-11)
        self.assertLess(float(res["max_affine_err"]), 1e-12)
        self.assertGreater(float(res["misaligned_boost_max_err"]), 0.05)
        self.assertLess(float(res["indefinite_p_expectation"]), 0.0)
        self.assertGreater(float(res["indefinite_p_uhp_blowup_norm_sq"]), 1.2)

    def test_connes_cocycle_unitarity_nonabelian_law_and_commutant_invariance(self) -> None:
        res = lab.verify_connes_cocycle_and_powers_uv(lam=0.35, s=0.72, t=-0.48)
        self.assertLess(float(res["unitarity_err"]), 1e-12)
        self.assertGreater(float(res["noncomm_u_s_u_t"]), 1e-3)
        self.assertGreater(float(res["nonabelian_mod_gap"]), 1e-3)
        self.assertLess(float(res["cocycle_1_law_err"]), 1e-12)
        self.assertLess(float(res["intertwine_err"]), 1e-12)
        self.assertLess(float(res["purified_commutant_invariance_err"]), 1e-11)
        self.assertLess(float(res["commutant_comm_err"]), 1e-13)
        self.assertLess(float(res["dense4_cocycle_err"]), 1e-11)
        self.assertLess(float(res["dense4_rel_err"]), 1e-11)

    def test_powers_uv_cutoff_independence_while_vn_diverges(self) -> None:
        res = lab.verify_connes_cocycle_and_powers_uv(site_counts=(4, 8, 12, 16))
        rows = res["uv_scaling"]
        self.assertEqual([int(r["N"]) for r in rows], [4, 8, 12, 16])
        s_rel_ref = float(res["araki_rel_ent_uv_invariant"])
        self.assertGreater(s_rel_ref, 0.0)
        vn_vals = [float(r["s_vn_omega"]) for r in rows]
        for idx in range(len(vn_vals) - 1):
            self.assertGreater(vn_vals[idx + 1], vn_vals[idx])
        self.assertAlmostEqual(vn_vals[-1] / vn_vals[0], 4.0, places=12)
        for r in rows:
            self.assertAlmostEqual(float(r["araki_rel_ent"]), s_rel_ref, places=12)
            self.assertLess(float(r["cocycle_uv_drift"]), 1e-12)

    def test_araki_qnec_derivative_hierarchy_and_uv_stability(self) -> None:
        res = lab.verify_araki_qnec_derivative_hierarchy()
        for row in res["hierarchy"]:
            self.assertGreater(float(row["s_rel"]), 0.0)
            self.assertLess(float(row["s_rel_d1"]), 0.0)
            self.assertGreater(float(row["s_rel_d2"]), 0.0)
        for row in res["continuous_null_ray_nonzero_delta_s"]:
            self.assertGreater(float(row["s_rel"]), 0.0)
            self.assertLess(float(row["s_rel_d1"]), 0.0)
            self.assertGreater(float(row["s_rel_d2"]), 0.0)
        uv_rows = res["uv_stability"]
        self.assertEqual([int(r["N"]) for r in uv_rows], [4, 8, 12, 16])
        self.assertLess(float(res["max_uv_drift"]), 1e-8)
        self.assertAlmostEqual(float(uv_rows[-1]["s_vn_omega"]) / float(uv_rows[0]["s_vn_omega"]), 4.0, places=12)

    def test_three_qnec_countermodels(self) -> None:
        res = lab.verify_three_qnec_countermodels()
        anec = res["anec_violation"]
        self.assertLess(float(anec["p_negative_eigenvalue"]), 0.0)
        self.assertLess(float(anec["p_expectation"]), 0.0)
        self.assertLess(float(anec["anec_integral"]), -0.3)
        self.assertLess(float(anec["s_rel_d2_at_u_star"]), 0.0)

        shear = res["curved_spacetime_shear"]
        self.assertLess(float(shear["flat_zero_shear_hsmi_err"]), 1e-12)
        self.assertGreater(float(shear["curved_shear_hsmi_err"]), 0.05)

        prefix = res["finite_cut_prefix_blindness"]
        self.assertEqual(float(prefix["max_prefix_local_diff"]), 0.0)
        self.assertEqual(float(prefix["max_prefix_integrated_diff"]), 0.0)
        self.assertGreater(float(prefix["s_rel_d2_safe_post"]), 0.0)
        self.assertLess(float(prefix["s_rel_d2_blind_post"]), 0.0)
        self.assertIs(bool(prefix["certified_by_prefix"]), False)

    def test_clpw_observer_clock_qnec_qfc_cshift_invariance(self) -> None:
        res = lab.verify_clpw_qnec_qfc_cshift(c_shifts=(0.0, 2.5, -4.75))
        self.assertLess(float(res["max_equivalence_err"]), 1e-9)
        self.assertLess(float(res["max_cshift_d1_drift"]), 1e-10)
        self.assertLess(float(res["max_cshift_d2_drift"]), 1e-9)
        self.assertLess(float(res["anec_branch_s_rel_d2"]), 0.0)
        self.assertGreater(float(res["anec_branch_s_gen_d2"]), 0.0)
        self.assertLess(float(res["anec_branch_cshift_drift"]), 1e-10)
        trials = res["trials"]
        self.assertEqual(len(trials), 9)
        for row in trials:
            self.assertAlmostEqual(float(row["tau_c"]), 1.0, places=8)
            self.assertGreater(float(row["s_rel_d2"]), 0.0)
            self.assertLess(float(row["s_gen_d2"]), 0.0)
            self.assertGreater(float(row["s_gen_d1"]), 0.0)

    def test_invalid_inputs_and_run_all_trials(self) -> None:
        with self.assertRaises(ValueError):
            lab.powers_site_state(0.0)
        with self.assertRaises(ValueError):
            lab.powers_site_state(1.0)
        full = lab.run_all_trials()
        self.assertIs(full["never_certified_by_finite_logs"], True)
        self.assertEqual(full["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("borchers_wiesbrock_hsmi", full)
        self.assertIn("clpw_qnec_qfc_cshift", full)


if __name__ == "__main__":
    unittest.main(verbosity=2)
