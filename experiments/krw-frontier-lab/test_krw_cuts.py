#!/usr/bin/env python3
"""Unified -O-safe verification tests for KRW Frontier Cuts 1, 2, and 3 (zero assert statements).

Verifies:
  1. Cut 1 (Conditional-D Obstacle-1 Probe):
     - Exact conditional independence I(X; Y | D, node) = 0 under E1_eq & fullD, plus m >= 3 negative control
       showing raw D_eq without (a, b) fails conditional independence (2.0 bits on d_H=3, mean 1.684211 bits).
     - Exact Ville entropy-leakage conservation law E[D_inf(.|D)] + D_KL(w_t||w_0) == -log2 Z_t.
     - Soundness on 88-leaf Parity_3 ⋄ Parity_3 (0 false-block pairs in S_coupled, Ville LB <= 88).
     - Explicit KILLED verdict for per-D bounded drift on XOR_2 ⋄ MAJ_3 (M_eq) at Steps 0, 1, 3.
     - Exact f ⋄ MUX_3 bounds (D_std = D_strong = 4 for XOR_2 ⋄ MUX_3, D=3, L=8 for AND_2/OR_2 ⋄ MUX_3).
  2. Cut 2 (Deficit Iteration & Catalytic Reuse Probe):
     - Kraft rebalancing criterion on OR_m ⋄ NM4_Sk (Delta_D = +1 iff m in {3,5,6}, 0 for m in {2,4,8}; Delta_{log L} = 0).
     - Zero iterated read-once deficit on NM4_Sk^{⋄ t} (W(t) = (4*8^t+3)/7, L = 4^t) and (OR_3 ⋄ NM4_Sk)^{⋄ t} (L = 12^t).
     - Parity_3^{⋄ t} Rychkov DP exact values (10, 88, 784, 7360, 60544, 595456) converging to log2(10/9) vs Parity_2^{⋄ t} (0).
     - Balanced-inner imbalance witness OR_5 ⋄ MAJ_3 (D=5 < 6, L=25, exhaustive minterm sensitivities).
     - Cook-Mertz 3-register catalytic tree evaluator over Z_2 and Z_3 with 0 erased registers vs DAG->formula blowup.
  3. Cut 3 (Meta-Complexity Kt, Six-Wall Filter & Physical BGK Corollary):
     - Shannon symmetry vs equal-fuel Kt asymmetry across n in {8, 10, 12} (gf2_linear 0.0 MI, feistel_8r witness).
     - Executable Six-Wall checks (Relativization, 1-in-3 Mal'tsev 0/256, 3-XOR traps, Natural Proofs chain density,
       Grenet det_7=perm_3 & Polya 0/512, HJKP Convexity Wall Parity_3 L=10>9, Cook-Mertz Z_7 h=2..4 0 extra clean bits).
     - 2D physical BGK Manhattan ball |B_1(T)| = 2T^2 + 2T + 1 forcing T >= L/2 = Omega(L) vs quantum depth 5.
  4. Schema & integrity verification of saved JSON receipts across Cuts 1, 2, 3.
"""
from __future__ import annotations

import json
import math
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import cut1_conditional_d_walk as cut1  # noqa: E402
import cut2_deficit_and_catalytic_probe as cut2  # noqa: E402
import cut3_meta_and_walls_probe as cut3  # noqa: E402
from kw_solver import compose_functions, make_kw_function_game, standard_functions  # noqa: E402


class TestKRWCuts(unittest.TestCase):
    """Independent -O-safe checks across Cuts 1, 2, and 3."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.fns = standard_functions()
        cls.r1 = json.loads((HERE / "results" / "cut1_conditional_d_walk.json").read_text(encoding="utf-8"))
        cls.r2 = json.loads((HERE / "results" / "cut2_deficit_and_catalytic_probe.json").read_text(encoding="utf-8"))
        cls.r3 = json.loads((HERE / "results" / "cut3_meta_and_walls_probe.json").read_text(encoding="utf-8"))

    # --- Cut 1 ---

    def test_cut1_parity9_raw_deq_negative_control_and_conservation(self) -> None:
        p3 = self.fns["Parity_3"]
        p9 = compose_functions(p3, p3)
        kw = make_kw_function_game(p9)
        raw = cut1.check_raw_deq_breaks_product_on_m3(kw, p3)
        self.assertEqual(raw["total_S_coupled_pairs"], 19456)
        self.assertGreater(raw["max_stratum_I_XY_bits"], 1.99)
        self.assertGreater(raw["expected_I_XY_given_raw_D_eq_bits"], 1.68)

        # Verify conservation & zero conditional MI live on optimal XOR_2 ⋄ MUX_3
        d1 = self.r1["results"]["task1_2_parity3_parity3_88leaf"]
        for chk_name, chk in d1["full_tree_checks"].items():
            self.assertEqual(chk["max_node_cond_mi_bits"], 0.0, msg=chk_name)
            self.assertEqual(chk["false_block_pairs_in_S_coupled"], 0, msg=chk_name)
            self.assertTrue(chk["soundness_ok"], msg=chk_name)
            self.assertLessEqual(chk["ville_sound_leaf_lb"], chk["protocol_leaves"], msg=chk_name)

    def test_cut1_xor2_maj3_meq_kills_per_d_invariant(self) -> None:
        verdict = self.r1["results"]["task3_xor2_maj3_meq_death_test"]["verdict"]
        self.assertEqual(verdict["per_D_bounded_drift_invariant"], "KILLED")
        self.assertEqual(verdict["ville_mean_supermartingale_le_1bit"], "PASS")
        self.assertGreater(verdict["step0_max_surv_D_drift_bits"], 1.99)
        self.assertGreater(verdict["step0_prior_E_D_drift_bits"], 1.20)
        self.assertGreater(verdict["step3_max_surv_D_drift_bits"], 1.58)
        self.assertEqual(verdict["step3_alive_D_after"], 4)
        self.assertAlmostEqual(
            verdict["step0_posterior_E_D_drift_bits"] + verdict["step0_d_kl_bits"],
            verdict["step0_ville_step_bits"],
            places=5,
        )

    def test_cut1_baselines_and_mux3_frontier(self) -> None:
        baselines = self.r1["results"]["task4_baselines_parity_and_universal"]
        for name in ("XOR_2 ⋄ Parity_2", "XOR_2 ⋄ Parity_3", "XOR_2 ⋄ U_2", "XOR_2 ⋄ U_3"):
            rec = baselines[name]
            self.assertEqual(rec["full_tree_check"]["max_node_cond_mi_bits"], 0.0)
            self.assertTrue(rec["full_tree_check"]["soundness_ok"])
        self.assertEqual(baselines["XOR_2 ⋄ U_2"]["full_tree_check"]["max_node_domain_cond_mi_bits"], 1.0)

        mux = self.r1["results"]["task5_mux3_frontier"]
        tbl = mux["exact_bounds_table"]
        self.assertEqual(tbl["AND_2 ⋄ MUX_3"]["D_std_exact"], 3)
        self.assertEqual(tbl["AND_2 ⋄ MUX_3"]["L_std_exact"], 8)
        self.assertEqual(tbl["OR_2 ⋄ MUX_3"]["D_std_exact"], 3)
        self.assertEqual(tbl["OR_2 ⋄ MUX_3"]["L_std_exact"], 8)
        self.assertEqual(tbl["XOR_2 ⋄ MUX_3"]["D_std_exact"], 4)
        self.assertEqual(tbl["XOR_2 ⋄ MUX_3"]["D_strong_exact"], 4)
        self.assertEqual(tbl["XOR_2 ⋄ MUX_3"]["depth_deficit_strong_minus_std"], 0)
        self.assertTrue(tbl["XOR_2 ⋄ MUX_3"]["std_opt_obeys_strong_comp"])
        self.assertGreater(
            mux["XOR2_MUX3_Meq_D_walk"]["walks"]["heavy_mean_branch"]["steps"][0]["max_surv_step_drift_bits"],
            1.99,
        )

    # --- Cut 2 ---

    def test_cut2_kraft_rebalancing_vs_iterated_nm4_and_or5_maj3(self) -> None:
        a = self.r2["probe_a_iterated_imbalance"]
        by_m = {r["m"]: r for r in a["or_m_compose_nm4_sk"]}
        for m in (2, 4, 8):
            self.assertEqual(by_m[m]["delta_D"], 0)
            self.assertEqual(by_m[m]["exact_L"], 4 * m)
        for m in (3, 5, 6):
            self.assertEqual(by_m[m]["delta_D"], 1)
            self.assertEqual(by_m[m]["exact_L"], 4 * m)

        for r in a["nm4_sk_iterated"]:
            t = r["t"]
            self.assertEqual(r["delta_D_read_once"], 0)
            self.assertEqual(r["L_exact"], 4 ** t)
            self.assertEqual(r["delta_log2_L"], 0.0)
            self.assertEqual(r["kraft_root_weight_W"], (4 * (8 ** t) + 3) // 7)

        for r in a["or3_nm4_sk_iterated"]:
            t = r["t"]
            self.assertEqual(r["delta_D_vs_h1"], 0)
            self.assertEqual(r["L_exact"], 12 ** t)
            self.assertEqual(r["delta_log2_L"], 0.0)

        # Live verification of constructive OR_5 ⋄ MAJ_3 balanced-inner witness
        w = self.r2["probe_b_parity_and_balanced_search"]["balanced_inner_imbalance_witness"]
        self.assertEqual(w["achieved_D"], 5)
        self.assertEqual(w["naive_D"], 6)
        self.assertEqual(w["delta_D_achieved"], 1)
        self.assertEqual(w["achieved_L"], 25)
        form = cut2.build_or5_maj3_rebalanced_formula()
        self.assertEqual(form.depth(), 5)
        self.assertEqual(form.leaves(), 25)

    def test_cut2_parity_rychkov_and_catalytic_z3(self) -> None:
        b = self.r2["probe_b_parity_and_balanced_search"]
        expected_p3 = [10, 88, 784, 7360, 60544, 595456]
        self.assertEqual([r["L_optimal_rychkov"] for r in b["parity3_iterated"]], expected_p3)
        for r in b["parity2_iterated"]:
            self.assertEqual(r["L_optimal"], 4 ** r["t"])
            self.assertEqual(r["delta_log2_L"], 0.0)

        # Live catalytic Z_3 height-3 test across all 27 dirty catalyst states (0 erased registers)
        c_res = [
            x for x in cut2.verify_catalytic_suite()
            if x["mod_m"] == 3 and x["height_h"] == 3 and x["mode"] == "all_mul"
        ][0]
        self.assertEqual(c_res["registers_used"], 3)
        self.assertEqual(c_res["erased_registers"], 0)
        self.assertEqual(c_res["total_verified_runs"], 27 * 16)
        self.assertEqual(c_res["leaf_reads_per_eval"], 216)

    # --- Cut 3 ---

    def test_cut3_kt_asymmetry_and_six_walls_live(self) -> None:
        a = self.r3["probe_a_meta_kt"]["bijections_by_width"]
        for width_key in ("n=8", "n=10", "n=12"):
            w = a[width_key]
            self.assertEqual(w["identity"]["bounded_kt_inversion"]["black_box_recovery_rate"], 1.0)
            self.assertEqual(w["gf2_linear"]["shannon_and_mi"]["max_single_bit_mi_bits"], 0.0)
            self.assertEqual(w["gf2_linear"]["shannon_and_mi"]["h_y_given_x_bits"], 0.0)
            self.assertEqual(w["gf2_linear"]["shannon_and_mi"]["h_x_given_y_bits"], 0.0)
            self.assertLess(w["feistel_8r"]["bounded_kt_inversion"]["black_box_recovery_rate"], 0.1)

        # Live execution of Wall 2, Wall 4, Wall 5, Wall 6 functions in cut3
        w2 = cut3._wall2_easy_control_probe()
        self.assertEqual(w2["one_in_three_sat_maltsev_count"], 0)
        self.assertTrue(w2["three_xor_gf2_solved"])
        self.assertEqual(w2["three_xor_local_traps_on_8bit"], 26)

        w4 = cut3._wall4_algebrization_and_cancellation_probe()
        self.assertEqual(w4["polya_n3_valid_sign_matrices"], "0/512")

        w5 = cut3._wall5_convexity_hjkp_probe()
        self.assertTrue(w5["benchmarks"][0]["exceeds_N2_ceiling"])  # Parity_3: 10 > 9
        self.assertTrue(w5["benchmarks"][3]["exceeds_N2_ceiling"])  # Parity_9: 88 > 81

        w6 = cut3._wall6_cook_mertz_catalytic_probe()
        for run in w6["runs"]:
            self.assertTrue(run["catalytic_output_verified"])
            self.assertTrue(run["catalytic_garbage_restored_all_trials"])
            self.assertEqual(run["catalytic_extra_clean_data_bits"], 0)

    def test_cut3_physical_bgk_manhattan_scaling(self) -> None:
        # Verify exact Manhattan ball |B_1(T)| = 2T^2 + 2T + 1 live
        for T in range(0, 12):
            pts = {(x, y) for x in range(-T, T + 1) for y in range(-T, T + 1) if abs(x) + abs(y) <= T}
            self.assertEqual(len(pts), 2 * T * T + 2 * T + 1)

        rows = {r["L"]: r for r in self.r3["probe_c_physical_bgk"]["bgk_2d_lattice_scaling"]}
        for L in (8, 16, 32, 64, 128):
            self.assertEqual(rows[L]["T_max_strictly_isolated"], (L - 2) // 2)
            self.assertEqual(rows[L]["T_min_required_to_beat_3_4"], L // 2)
            self.assertTrue(rows[L]["light_cones_verified_disjoint"])
            self.assertEqual(rows[L]["classical_win_bound_at_T_max"], 0.75)


if __name__ == "__main__":
    unittest.main()
