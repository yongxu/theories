#!/usr/bin/env python3
"""Unified -O-safe test suite for experiments/pnp-frontier-lab (zero assert statements).

Verifies:
  1. Track 1 (Williams Algorithm => Lower Bound Lab):
     - Exact brute-force agreement + sub-2^n speedup for GF(2) affine and Dickson CAPP.
     - AC^0[2] Razborov-Smolensky + Williams subcube FMT speedup vs brute force, and
       high ANF degree / high error obstruction on unstructured MAJ_12 and Nonlinear_SPN_Carry.
     - Easy-Witness compression + Cook-Levin FMT consistency + all 6 Charter walls cleared.
  2. Track 2 (Meta-Complexity K^t SoI, Liu-Pass & Hirahara/CHOPRS Lab):
     - Exact Shannon SoI = 0.0 vs large positive K^t SoI defect on feistel_8r, collapsing under
       exponential fuel or exposed unkeyed round functions.
     - Liu-Pass Avg-MK^tP -> OWF inverter hitting 100% recovery at eps=0 (4x/8x speedup).
     - Hirahara DP-PRG (1.0000 distinction vs 79.5% black-box fooling) & CHOPRS Locality Barrier.
  3. Track 3 (Adaptive D-Reweighting & CKM Two-Stage Switch):
     - Mechanism A honestly KILLED on XOR_2 ⋄ MAJ_3 (M_eq) and flagged UNSOUND on single-trajectory
       resetting (96.0 > 88 on Parity_3 ⋄ Parity_3).
     - Mechanism B CKM 2-stage switch strictly beats M_compat and N^2 on Strong Composition (e.g.
       100.0 / 92.0 > 81.0 on Parity_3 ⋄ Parity_3) while hitting early Stage-1 leaves (88/88) and
       40 false-block violations on 88-leaf Standard Composition.
"""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import krw_adaptive_resampling_and_ckm_switch as track3  # noqa: E402
import meta_kt_soi_and_magnification_lab as track2  # noqa: E402
import williams_algo_to_lb_lab as track1  # noqa: E402


class TestPnPFrontierLab(unittest.TestCase):
    """Cross-track -O-safe tests verifying Phase-2 results and negative controls."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.r1 = json.loads((HERE / "results" / "williams_algo_to_lb_lab.json").read_text(encoding="utf-8"))
        cls.r2 = json.loads((HERE / "results" / "meta_kt_soi_and_magnification_lab.json").read_text(encoding="utf-8"))
        cls.r3 = json.loads((HERE / "results" / "krw_adaptive_resampling_and_ckm_switch.json").read_text(encoding="utf-8"))

    # --- Track 1: Williams ---

    def test_track1_structured_capp_speedups_and_ppoly_obstruction(self) -> None:
        for row in self.r1["part1_gf2_affine_capp"]:
            self.assertTrue(row["exact_bruteforce_match"])
            self.assertLess(row["fast_scalar_bit_ops"], row["brute_force_2n"])
            self.assertGreater(row["speedup_vs_2n_scalar"], 4.0)

        for row in self.r1["part1_gf2_quadratic_dickson_capp"]:
            self.assertTrue(row["exact_bruteforce_match"])
            self.assertLess(row["dickson_scalar_ops"], row["brute_force_2n"])

        for row in self.r1["part1_ac02_rs_williams_fmt_capp"]:
            self.assertTrue(row["fmt_matches_anf_exact"])
            self.assertGreater(row["word_speedup_vs_2n"], 1.4)
            self.assertGreater(row["bit_speedup_vs_circuit_bf"], 4.5)

        n12_ppoly = [r for r in self.r1["part1_unstructured_ppoly_obstruction"] if r["n"] == 12]
        by_circ = {r["circuit"]: r for r in n12_ppoly}
        self.assertGreaterEqual(by_circ["MAJ_n"]["exact_anf_degree"], 8)
        self.assertGreater(by_circ["MAJ_n"]["best_deg3_error"], 0.35)
        self.assertEqual(by_circ["Nonlinear_SPN_Carry"]["exact_anf_degree"], 12)
        self.assertGreater(by_circ["Nonlinear_SPN_Carry"]["best_deg3_error"], 0.25)

    def test_track1_easy_witness_cook_levin_and_six_walls(self) -> None:
        ew = self.r1["part2_easy_witness_and_cook_levin"]
        tab = ew["toy_tm_tableau"]
        self.assertTrue(tab["compressed_circuit_exact_match"])
        self.assertEqual(tab["accepting_violations"], 0)
        self.assertEqual(tab["accepting_fmt_capp_violations"], 0)
        self.assertLess(tab["accepting_fmt_word_ops"], tab["tableau_bits"])
        self.assertGreaterEqual(tab["rejecting_min_violations_small_circuits"], 1)

        audit = self.r1["part3_six_wall_audit_and_stall_points"]
        self.assertTrue(audit["all_six_walls_cleared"])
        self.assertTrue(audit["wall2_easy_control_passed"])
        self.assertEqual(len(audit["walls"]), 6)
        for w in audit["walls"]:
            self.assertEqual(w["status"], "PASS")

        # Live check of Williams subcube FMT on small k=2 width n=6 ANF {1:1, 2:1}
        cnt_live, prob_live, stats_live = track1.williams_subcube_fmt_capp(6, {1: 1, 2: 1}, 2)
        self.assertEqual(cnt_live, 32)
        self.assertAlmostEqual(prob_live, 0.5, places=6)
        self.assertLess(stats_live["fmt_word_ops"], 64)

    # --- Track 2: Meta-Complexity K^t, Liu-Pass & Hirahara ---

    def test_track2_kt_soi_defect_and_collapses(self) -> None:
        for width, exp_t in (("n=8", 12), ("n=10", 14)):
            blk = self.r2["task1_kt_soi_defect"][width]
            regimes = {(r["function"], r["regime"]): r for r in blk["regimes"]}
            id_row = regimes[("identity", "poly_opaque")]
            self.assertEqual(id_row["shannon_soi_defect_bits"], 0.0)
            self.assertEqual(id_row["mean_delta_soi"], 0.0)

            f8_row = regimes[("feistel_8r", "poly_opaque")]
            self.assertEqual(f8_row["fuel_t"], exp_t)
            self.assertEqual(f8_row["shannon_soi_defect_bits"], 0.0)
            self.assertGreater(f8_row["mean_delta_soi"], 4.0)
            self.assertGreater(f8_row["frac_positive_soi_defect"], 0.98)

            # Collapse under exponential fuel or exposed white-box round functions
            self.assertLess(blk["feistel_8r_exp_fuel_collapse"]["mean_delta_soi"], f8_row["mean_delta_soi"])
            self.assertLess(blk["feistel_8r_whitebox_unkeyed_control"]["mean_delta_soi"], f8_row["mean_delta_soi"])

        # Live check of exact Shannon SoI defect = 0.0
        sh = track2.exact_shannon_soi([x ^ ((x >> 1) & 0x55) for x in range(256)], 8)
        self.assertAlmostEqual(sh["shannon_soi_defect_bits"], 0.0, places=9)

    def test_track2_liupass_and_hirahara_choprs(self) -> None:
        lp8 = self.r2["task2_liupass_owf_inverter"]["n=8"]["functions"]
        for fname in ("identity", "gf2_linear", "feistel_1r", "feistel_4r", "feistel_8r", "random_perm"):
            eps0 = [r for r in lp8[fname] if r["eps"] == 0.0 and r["oracle_mode"] == "single_shot"][0]
            self.assertEqual(eps0["recovery_rate"], 1.0, msg=fname)
            self.assertEqual(eps0["query_speedup_vs_full_brute_force"], 4.0, msg=fname)

        f8_rows = {(r["eps"], r["oracle_mode"]): r for r in lp8["feistel_8r"]}
        self.assertGreater(f8_rows[(0.05, "majority_3x")]["recovery_rate"], f8_rows[(0.05, "single_shot")]["recovery_rate"])
        self.assertGreater(f8_rows[(0.05, "single_shot")]["recovery_rate"], f8_rows[(0.3, "single_shot")]["recovery_rate"])

        h16 = self.r2["task3_hirahara_and_locality_barrier"]["part_a_hirahara_vs_bogdanov_trevisan"]["N=16"]
        self.assertEqual(h16["non_black_box_dp_yes_distinguished_rate"], 1.0)
        self.assertEqual(h16["non_black_box_dp_no_false_positive_rate"], 0.0)
        self.assertTrue(h16["dp_catches_sparse_perturbation"])
        self.assertGreater(h16["bt_non_adaptive_3query_sparse_fooling_rate"], 0.7)

        c16 = self.r2["task3_hirahara_and_locality_barrier"]["part_b_choprs_locality_barrier"]["N=16"]
        self.assertTrue(c16["locality_barrier_triggered"])
        self.assertGreater(c16["gapmcsp_m_local_accuracy"], 0.95)
        self.assertLess(c16["parity_N_m_local_accuracy"], 0.55)

    # --- Track 3: Adaptive D-Reweighting & CKM Switch ---

    def test_track3_mechanism_a_killed_and_unsoundness_flagged(self) -> None:
        v = self.r3["mechanism_a_adaptive_d_reweighting"]["verdict"]
        self.assertEqual(v["killer_test_2_XOR2_MAJ3_Meq"], "KILLED")
        self.assertTrue(v["soundness_Parity3_tree_Z_unif_le_88"])
        self.assertTrue(v["single_traj_adaptive_Z_unif_unsound_on_Parity3_88"])
        self.assertGreater(v["Parity3_E1_A1_single_traj_leaf_lb"], 88.0)
        self.assertGreater(v["Meq_step0_max_surv_drift_bits"], 1.99)
        self.assertGreater(v["Meq_step0_mean_inner_loss_bits"], 1.20)
        self.assertGreater(v["Meq_step3_MAJ3_max_surv_drift_bits"], 1.58)

        # Live check of minimax LP helper on 50/50 split vector [0.25, 0.75]
        w_opt, regime = track3.compute_minimax_weights([0.25, 0.75])
        self.assertAlmostEqual(w_opt[0] * 0.25 + w_opt[1] * 0.75, 0.5, places=6)
        self.assertEqual(len(w_opt), 2)

    def test_track3_mechanism_b_ckm_strong_pass_vs_standard_breakdown(self) -> None:
        w5 = self.r3["mechanism_b_ckm_two_stage_switch"]["wall5_summary_comparison"]
        self.assertGreater(w5["XOR_2 ⋄ MAJ_3"]["Psi_peel_SC3"], w5["XOR_2 ⋄ MAJ_3"]["M_compat"])
        self.assertGreater(w5["XOR_2 ⋄ NAE_3"]["Psi_peel_SC3"], w5["XOR_2 ⋄ NAE_3"]["M_compat"])
        self.assertGreater(w5["XOR_2 ⋄ MUX_3"]["Psi_peel_SC3"], w5["XOR_2 ⋄ MUX_3"]["M_compat"])
        p9 = w5["Parity_3 ⋄ Parity_3"]
        self.assertGreater(p9["Strong_100_Psi_peel_SC3"], p9["N2_convex_ceiling"])
        self.assertEqual(p9["Strong_100_Psi_peel_Lg"], 100.0)
        # Explicit Standard-Composition breakdown on 88-leaf Parity_5 ^ Parity_4
        self.assertEqual(p9["Standard_88_early_leaves_before_st2"], 88)
        self.assertGreater(p9["Standard_88_rect_leaf_violations_SC3"], 0)
        self.assertGreater(p9["Standard_88_max_leaf_Psi_SC3"], 1.0)


if __name__ == "__main__":
    unittest.main()
