#!/usr/bin/env python3
"""Live regression suite for `tensor_price_boolean_transfer_lab.py`.

Pure Python stdlib, `-B -O` safe (zero bare `assert`s; uses `unittest.TestCase`),
zero home-directory path strings. Recomputes every theorem check, tensor flattening rank,
Wall 4/5/6 control, and CrossScaleUnification / OperationalSpace diagnostic live.
"""
from __future__ import annotations

import json
import math
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import tensor_price_boolean_transfer_lab as lab  # noqa: E402


class TestVnpWeaponLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.out = lab.run_all()

    def test_01_optimize_flag_and_zero_bare_asserts_check(self) -> None:
        # Ensure pure stdlib script runs cleanly even when compiled with -O
        src_lab = (_HERE / "tensor_price_boolean_transfer_lab.py").read_text(encoding="utf-8")
        src_test = (_HERE / "test_vnp_weapon_lab.py").read_text(encoding="utf-8")
        for src_name, text in [("lab", src_lab), ("test", src_test)]:
            for idx, line in enumerate(text.splitlines(), 1):
                stripped = line.lstrip()
                if stripped.startswith("#"):
                    continue
                self.assertFalse(
                    stripped.startswith("assert ") or stripped.startswith("assert("),
                    f"Bare assert found in {src_name} line {idx}",
                )
            forbidden_prefix = "/" + "Users/"
            self.assertNotIn(forbidden_prefix, text, f"Forbidden home path found in {src_name}")

    def test_02_mean_width_geometry_and_submodularity(self) -> None:
        geom = self.out["section1_mean_width_and_tensors"]["mean_width_geometry"]
        self.assertAlmostEqual(geom["equilateral_triangle_side1_W"], 1.5, places=9)
        self.assertAlmostEqual(geom["equilateral_triangle_mc_W"], 1.5, delta=0.08)
        self.assertAlmostEqual(geom["fig1_shared_bit_price"], 1.5, places=6)
        self.assertEqual(geom["fig1_three_indep_wires_price"], 3.0)
        self.assertAlmostEqual(geom["mm222_triangle_forced_star_dim_lb"], 4.0, places=6)
        self.assertEqual(geom["conv_hull_insertion_delta"], 0.0)
        self.assertGreater(geom["outside_insertion_delta"], 0.1)
        self.assertTrue(geom["submodularity_holds"])
        self.assertAlmostEqual(geom["unit_square_shared_bit_W"], 2.0, places=9)
        # Naive geometric-mean cut average breaks additivity (3.0 > 2*sqrt(2))
        self.assertGreater(
            geom["naive_cut_geom_mean_direct_sum"],
            geom["naive_cut_geom_mean_U_plus_V_sum"] + 0.1,
        )
        # 3D regular tetrahedron matches deterministic Gaussian MC
        self.assertAlmostEqual(
            geom["tetrahedron_edge1_exact_W"],
            geom["tetrahedron_edge1_mc_W"],
            delta=0.08,
        )

    def test_03_exact_tensor_flattening_and_flat_hubs(self) -> None:
        profs = {
            r["tensor"]: r
            for r in self.out["section1_mean_width_and_tensors"]["tensor_flattening_profiles"]
        }
        # perm_3 vs det_3 over Q vs F_2
        for c in profs["perm_3 (3x3x3)"]["cuts"]:
            self.assertEqual(c["rank_Q"], 3)
            self.assertEqual(c["rank_F2"], 3)
        for c in profs["perm_3 - det_3 (3x3x3)"]["cuts"]:
            self.assertEqual(c["rank_Q"], 3)
            self.assertEqual(c["rank_F3"], 3)
            self.assertEqual(c["rank_F2"], 0)
        # <2,2,2> MM & f_{3,1}, f_{4,1}
        for c in profs["<2,2,2> MM (4x4x4)"]["cuts"]:
            self.assertEqual(c["rank_Q"], 4)
        for c in profs["f_{3,1} (Flat.lean 4x4x4)"]["cuts"]:
            self.assertEqual(c["rank_Q"], 4)
        f41_cuts = {c["cut"]: c["rank_Q"] for c in profs["f_{4,1} (Flat.lean 8^4)"]["cuts"]}
        self.assertEqual(f41_cuts, {"1|234": 8, "12|34": 16, "13|24": 16, "14|23": 16})
        # Crossed 4-wire sum beats rank-1 cut terms across ALL balanced cuts
        sum_cuts = {c["cut"]: c["rank_Q"] for c in profs["E_12*E_34 + E_13*E_24 (4-way sum)"]["cuts"]}
        self.assertEqual(sum_cuts, {"1|234": 4, "12|34": 5, "13|24": 5, "14|23": 8})
        # Flat.lean simultaneous hub savings hold for every k
        for row in self.out["section1_mean_width_and_tensors"]["flat_lean_simultaneous_hubs"]:
            self.assertGreater(row["margin_saved"], 0.0)
            self.assertLessEqual(row["worst_balanced_hub_sum"], row["target_bound_N_minus_k_over_12"] + 1e-9)

    def test_04_wall4_polya_f2_idempotence_and_tc0_threshold(self) -> None:
        w4 = self.out["section2_wall4_boolean_controls"]
        polya = w4["polya_and_f2_cancellation"]
        self.assertEqual(polya["n2_valid_sign_scalings_of_16"], 4)
        self.assertEqual(polya["n3_valid_sign_scalings_of_512"], 0)
        self.assertEqual(polya["grenet_7x7_exact_matches_of_512_binary_3x3"], 512)
        self.assertEqual(polya["perm3_eq_det3_mod2_matches_of_512"], 512)

        # Boolean AND idempotence ladder EQ_t: rank 2 -> 64 from 11 Boolean gates
        eq = w4["boolean_idempotence_eq_ladder"]
        self.assertEqual([r["post_and_boolean_rank_Q"] for r in eq], [2, 4, 8, 16, 32, 64])
        self.assertEqual([r["post_and_boolean_rank_F2"] for r in eq], [2, 4, 8, 16, 32, 64])
        self.assertTrue(all(r["pre_and_linear_diff_rank_Q"] == 2 for r in eq))
        self.assertEqual(w4["f31_boolean_equality_rank_8x8"], 8)
        ideal_dec = w4["anthropic_2_5_boolean_ideal_decoupling"]
        self.assertTrue(ideal_dec["vanishes_on_all_boolean_inputs"])
        self.assertEqual(ideal_dec["formal_linearPart_all_ones_coeff"], -1)

        # Single-gate comparator threshold jumps 2 -> 64 at thresholding
        sup = w4["superincreasing_threshold_control"]
        self.assertEqual(sup["pre_threshold_rank_Q"], 2)
        self.assertEqual(sup["post_threshold_rank_Q"], 64)
        self.assertEqual(sup["noncrossing_msb_control_rank_Q"], 1)

        # MAJ_12 smooth poly pre-threshold stays low rank while error drops
        maj = w4["maj12_pre_vs_post_threshold"]
        self.assertEqual(maj["maj12_pre_linear_rank_Q"], 2)
        self.assertEqual(maj["maj12_post_threshold_rank_Q"], 7)
        deg8 = next(r for r in maj["degree_sweep"] if r["deg"] == 8)
        self.assertLess(deg8["capp_abs_err"], 0.002)
        self.assertLessEqual(deg8["pre_threshold_poly_rank_real"], 9)

        # PNP3 THR o THR: pre-inner rank is 2 for ALL W, post-outer hits 64/64 at W=8
        tc0 = {r["W"]: r for r in w4["pnp3_depth2_thr_o_thr_phase_transition"]}
        for w_val, row in tc0.items():
            self.assertEqual(row["gate0_pre_thresh_rank"], 2, f"pre rank failed at W={w_val}")
            self.assertEqual(row["sum_hidden_pre_thresh_rank"], 2)
        self.assertEqual(tc0[1]["post_outer_thresh_bool_rank"], 29)
        self.assertEqual(tc0[2]["post_outer_thresh_bool_rank"], 35)
        self.assertEqual(tc0[4]["post_outer_thresh_bool_rank"], 60)
        self.assertEqual(tc0[8]["post_outer_thresh_bool_rank"], 64)
        self.assertTrue(tc0[8]["full_rank_collapsed"])

    def test_05_wall5_wall6_88leaf_t4d_and_ogp1(self) -> None:
        w5 = self.out["section3_wall5_wall6_replay"]
        for row in w5["hjkp_convexity_ceiling_table"]:
            self.assertTrue(row["Adv2_le_N2"])
        p3_std = next(r for r in w5["hjkp_convexity_ceiling_table"] if "Parity_3 <> Parity_3" in r["fn"])
        self.assertGreater(p3_std["exact_L"], p3_std["N2"])

        killers = {r["instance"]: r for r in w5["kw_protocol_replay_killers"]}
        p88 = killers["Parity_3<>Parity_3/88leaf_P5xP4"]
        p100 = killers["Parity_3<>Parity_3/canonical_100leaf"]
        self.assertEqual(p88["leaves"], 88)
        self.assertAlmostEqual(p88["all_pairs_false_frac"], 5 / 16, places=6)
        self.assertEqual(p88["false_block_leaves"], 40)
        self.assertEqual(p88["pre_single_block_lock_leaves"], 88)
        self.assertEqual(p88["W1_left_false_edges"], 4)
        self.assertEqual(p88["W1_right_false_edges"], 8)
        self.assertEqual(p88["W2_coupled_false_edges"], 0)
        self.assertTrue(p88["W2_rate2_all_ok"])
        self.assertEqual(p88["W2_max_upfront_Bdiag_bits"], 4.0)

        self.assertEqual(p100["false_block_leaves"], 0)
        self.assertEqual(p100["W1_left_false_edges"], 0)

        # T4d exact excess k - 4 and bill conservation
        for row in w5["t4d_gadget_bill_conservation"]:
            self.assertEqual(row["gadget_edge_min_excess_bits"], float(row["predicted_k_minus_4"]))
            self.assertAlmostEqual(row["upfront_legit_price_bits"], float(row["k"] - 1), places=6)

        # Cook-Mertz 3-register catalytic evaluation
        for cm in w5["wall6_cook_mertz_catalytic_controls"]:
            self.assertEqual(cm["registers_used"], 3)
            self.assertTrue(cm["aux_registers_restored_clean"])

        # OGP1 CAT(0) midpoint contrast
        ogp = w5["ogp1_cat0_midpoint_contrast"]
        self.assertTrue(ogp["cat0_midpoint_feasible_in_R"])
        self.assertGreaterEqual(ogp["boolean_forbidden_band_min_violations"], 1)
        self.assertEqual(ogp["gf2_jump_hamming_size"], 8)

    def test_06_seeing_the_way_cross_scale_transfer(self) -> None:
        cs = self.out["section4_seeing_the_way_cross_scale"]
        p88 = cs["p3_88leaf"]
        led = p88["ledger_and_split_divergence"]
        self.assertEqual(led["kl_cond_Sc_bits"], 4.0)
        self.assertLess(led["dv_theta1_gap_identity_err"], 1e-12)
        self.assertEqual(led["coarse_window_kl_bits"], 0.0)
        self.assertEqual(led["coarse_window_baseDist"], 0.0)
        self.assertGreater(led["fine_bit_kl_bits"], 0.0)
        self.assertGreater(led["fine_bit_baseDist"], 0.0)

        self.assertFalse(p88["product_walk_pricing"]["leaf_legit"])
        self.assertTrue(p88["coupled_walk_pricing"]["leaf_legit"])
        self.assertTrue(p88["product_walk_pricing"]["dpi_coarse_le_fine_every_step"])
        self.assertTrue(p88["coupled_walk_pricing"]["dpi_coarse_le_fine_every_step"])
        self.assertGreater(p88["product_walk_pricing"]["final_agreeing_W1_norm"], 0.5)
        self.assertEqual(p88["coupled_walk_pricing"]["final_agreeing_W1_norm"], 0.0)

        for key in ("p3_88leaf", "p3_100leaf", "xor2_maj3_Meq"):
            self.assertTrue(cs[key]["product_walk_pricing"]["dpi_coarse_le_fine_every_step"])
            self.assertTrue(cs[key]["coupled_walk_pricing"]["dpi_coarse_le_fine_every_step"])
            self.assertEqual(cs[key]["coupled_walk_pricing"]["final_agreeing_W1_norm"], 0.0)

    def test_07_saved_json_matches_live_computation(self) -> None:
        json_path = _HERE / "results" / "vnp_weapon_lab.json"
        if json_path.exists():
            saved = json.loads(json_path.read_text(encoding="utf-8"))
            self.assertEqual(
                saved["section1_mean_width_and_tensors"],
                self.out["section1_mean_width_and_tensors"],
            )
            self.assertEqual(
                saved["section2_wall4_boolean_controls"],
                self.out["section2_wall4_boolean_controls"],
            )
            self.assertEqual(
                saved["section3_wall5_wall6_replay"],
                self.out["section3_wall5_wall6_replay"],
            )
            self.assertEqual(
                saved["section4_seeing_the_way_cross_scale"],
                self.out["section4_seeing_the_way_cross_scale"],
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
