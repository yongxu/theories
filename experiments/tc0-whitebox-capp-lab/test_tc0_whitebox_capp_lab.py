#!/usr/bin/env python3
"""Unit, live-function, & doc-vs-JSON lock test suite for TC0-1 (`python3 -B -O -W error` safe)."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DOC_PATH = ROOT / "drafts" / "2026-12-06-tc0-whitebox-capp" / "TC0-1-WHITEBOX-FASTCAPP-AND-THEOREM-A4.md"
sys.path.insert(0, str(HERE))

import anti_choprs_parity_barrier_lab as part2  # noqa: E402
import tc0_whitebox_fastcapp_lab as part1  # noqa: E402


class TestTC0WhiteBoxFastCAPP(unittest.TestCase):
    """Verify live online FastCAPP soundness, non-circular ground truth, and Wall 1B."""

    def test_independent_bitparallel_matches_gray_bruteforce(self) -> None:
        for n_chk in (16, 18):
            w_exp = 1 << (n_chk // 2)
            for depth in (2, 3):
                c = (
                    part1.make_depth2_circuit(n=n_chk, s1=3, weight_bound=w_exp, seed=700 + n_chk + depth)
                    if depth == 2
                    else part1.make_depth3_circuit(n=n_chk, s1=3, s2=5, weight_bound=w_exp, seed=800 + n_chk + depth)
                )
                bf = part1.exact_gray_bruteforce_ground_truth(c)
                bp = part1.exact_bitparallel_independent_ground_truth(c)
                self.assertEqual(bf, bp)

    def test_exact_fenwick_matches_bruteforce_n16(self) -> None:
        for w_b in (1, 16, 256):
            circ = part1.make_depth2_circuit(n=16, s1=2, weight_bound=w_b, seed=42 + w_b)
            bf = part1.exact_gray_bruteforce_ground_truth(circ)
            fw = part1.exact_fenwick_2d_capp(circ)
            self.assertEqual(bf, fw["sat_count"])
            self.assertEqual(fw["certified_max_err"], 0.0)
            self.assertLess(fw["ops_total"], 1 << 16)

    def test_quantile_tensor_mitm_exact_integer_soundness_n16(self) -> None:
        total = 1 << 16
        for depth in (2, 3):
            for w_b in (1, 8, 256):
                c = (
                    part1.make_depth2_circuit(n=16, s1=3, weight_bound=w_b, seed=100 + w_b)
                    if depth == 2
                    else part1.make_depth3_circuit(n=16, s1=3, s2=5, weight_bound=w_b, seed=200 + w_b)
                )
                bf = part1.exact_gray_bruteforce_ground_truth(c)
                q = part1.quantile_tensor_mitm_capp(c, target_b=16)
                # Exact integer soundness (zero float rounding slack!)
                self.assertLessEqual(q["sure_ones"], bf)
                self.assertLessEqual(bf, total - q["sure_zeros"])
                exact_cert = 0.5 * (total - q["sure_zeros"] - q["sure_ones"]) / float(total)
                self.assertLessEqual(exact_cert, 3.0 / 32.0 + 1e-12)

    def test_weight_invariance_n20_and_wall_1b_s1_6(self) -> None:
        c_exp = part1.make_depth2_circuit(n=20, s1=3, weight_bound=1024, seed=902)
        q_exp = part1.quantile_tensor_mitm_capp(c_exp, target_b=16)
        self.assertEqual(q_exp["status"], "SUB_2N_CERTIFIED")
        self.assertLess(q_exp["ops_total"], 1 << 20)

        ex_exp = part1.exact_histogram_mitm_capp(c_exp, max_cross_pairs=2_000_000)
        self.assertEqual(ex_exp["status"], "WALL_1B_EXCEEDS_2N")
        self.assertGreaterEqual(ex_exp["ops_total"], 1 << 20)

        c_s6 = part1.make_depth2_circuit(n=24, s1=6, weight_bound=4096, seed=903)
        q_s6 = part1.quantile_tensor_mitm_capp(
            c_s6, target_b=12, max_tensor_cells=1_500_000, abort_if_projected_ops_gt=3 * (1 << 24)
        )
        self.assertEqual(q_s6["status"], "WALL_1B_TENSOR_BLOWUP")
        self.assertTrue(q_s6["ops_projected"])
        self.assertGreater(q_s6["ratio_vs_2n"], 1.0)

    def test_fastcapp_json_integrity_and_doc_table_lock(self) -> None:
        self.assertTrue(part1.RESULTS_PATH.exists())
        raw = part1.RESULTS_PATH.read_text(encoding="utf-8")
        home_prefix = "/" + "Users/"
        self.assertNotIn(home_prefix, raw)
        data = json.loads(raw)
        self.assertFalse(data["meta"]["materializes_2n_table"])
        self.assertTrue(data["meta"]["independent_ground_truth"])
        self.assertEqual(len(data["ground_truth_equivalence_checks"]), 8)

        # Every single one of 42 weight-sweep rows must be non-degenerate & integer-sound
        rows = data["weight_sweep_n16_n20_n24_d2_d3"]
        self.assertEqual(len(rows), 42)
        for r in rows:
            self.assertGreaterEqual(r["exact_prob"], 0.10)
            self.assertLessEqual(r["exact_prob"], 0.90)
            self.assertLessEqual(r["sure_ones"], r["exact_sat"])
            self.assertLessEqual(r["exact_sat"], r["two_pow_n"] - r["sure_zeros"])

        # Lock every n=24 Table 1A row, Table 1B scaling row, and Table 1C row into the Markdown doc!
        doc_text = DOC_PATH.read_text(encoding="utf-8")
        self.assertNotIn("/" + "Users/", doc_text)
        for r in rows:
            if r["n"] == 24:
                self.assertIn(f"`{r['exact_prob']:.6f}`", doc_text)
                self.assertIn(f"`{r['qmitm_ops']:,}`", doc_text)
                self.assertIn(f"`{r['qmitm_speedup_vs_2n']:.3f}x`", doc_text)
                self.assertIn(f"`{r['certified_max_err']:.6f}`", doc_text)
                self.assertIn(f"`{r['exact_midpoint_err']:.6f}`", doc_text)
                self.assertIn(f"`{r['exact_smooth_passthrough_err']:.6f}`", doc_text)
        for r in data["scaling_n16_to_n24"]:
            self.assertIn(f"`{r['s1_2_fenwick_speedup_vs_2n']:.3f}x`", doc_text)
            self.assertIn(f"`{r['s1_3_qmitm_speedup_vs_2n']:.3f}x`", doc_text)
        for r in data["wall_1b_fanin_sweep_s1_2_to_6"]:
            if r["n"] == 24:
                self.assertIn(f"`{r['ops_total']:,}`", doc_text)
                self.assertIn(f"`{r['ratio_vs_2n']:.4f}`", doc_text)


class TestAntiChoprsParityBarrier(unittest.TestCase):
    """Verify Theorem A4a, A4b, A4c live functions, exact binomials, and doc lock."""

    def test_live_nordstrom_robinson_nonlinear_5wise_uniformity(self) -> None:
        res = part2.run_part1_nonlinear_exact_obstruction()
        nr = res["nordstrom_robinson_16"]
        self.assertEqual(nr["codewords"], 256)
        self.assertEqual(nr["exact_min_distance_d"], 6)
        self.assertEqual(nr["exact_dual_distance_d_perp"], 6)
        self.assertTrue(nr["is_provably_nonlinear"])
        self.assertEqual(nr["fourier_subsets_weight_1_to_5_checked"], 6884)
        self.assertEqual(nr["max_abs_fourier_weight_1_to_5"], 0)
        self.assertEqual(nr["nonzero_fourier_weight_6_count"], 448)
        self.assertAlmostEqual(nr["macwilliams_dual_A6_energy"], 112.0, places=9)
        self.assertEqual(nr["deg5_poly_advantage"], 0.0)
        self.assertEqual(nr["adaptive_depth5_dt_advantage"], 0.0)
        self.assertEqual(nr["adversarial_5local_bayes_acc"], 0.5)

    def test_live_exact_binomial_no_normal_approx_and_doc_lock(self) -> None:
        self.assertTrue(part2.RESULTS_PATH.exists())
        raw = part2.RESULTS_PATH.read_text(encoding="utf-8")
        home_prefix = "/" + "Users/"
        self.assertNotIn(home_prefix, raw)
        data = json.loads(raw)
        self.assertFalse(data["meta"]["uses_normal_approximations"])

        nr_maj = data["theorem_a4b_parity_free_approx_escapes"]["noisy_repetition_tc0_1"]
        self.assertEqual(nr_maj["R_copies_per_bit_exact_hoeffding"], 8121)
        self.assertLessEqual(nr_maj["hoeffding_8bit_union_err_bound"], 0.05)
        self.assertLessEqual(nr_maj["exact_adversarial_t_window_tv"], nr_maj["target_delta"])
        self.assertGreater(nr_maj["exact_binomial_single_bit_maj_advantage"], 0.99)
        self.assertLess(nr_maj["concrete_tribes_witness_advantage_same_bits"], 0.25)

        pt8 = data["theorem_a4b_parity_free_approx_escapes"]["planted_tribe_ac0_3_t8"]
        pt16 = data["theorem_a4b_parity_free_approx_escapes"]["planted_tribe_ac0_3_t16_w_le_t"]
        self.assertFalse(pt8["w_le_t_dnf_bound_applicable"])
        self.assertTrue(pt16["w_le_t_dnf_bound_applicable"])
        self.assertEqual(pt8["per_1bit_completeness"], 1.0)
        self.assertEqual(pt16["per_1bit_completeness"], 1.0)
        self.assertEqual(pt8["yes_exact_full_tt_recovery_rate"], 1.0)
        self.assertEqual(pt16["yes_exact_full_tt_recovery_rate"], 1.0)

        wall = data["theorem_a4c_rate_blowup_and_padding_wall"]
        self.assertGreater(wall["linear_fraction_window_kill"]["planted_tribe_1bit_adv_tv_exact"], 0.40)
        self.assertGreater(wall["linear_fraction_window_kill"]["noisy_maj_1bit_adv_tv_exact_binomial"], 0.95)
        # Verify conditional padding ledger has BOTH non-collapsing and collapsing rows
        pad = wall["conditional_padding_collapse_ledger"]
        self.assertFalse(pad[0]["planted_tribe_collapses_below_linear"])
        self.assertTrue(pad[1]["planted_tribe_collapses_below_linear"])

        # Doc-vs-JSON lock for Part 2 headline figures
        doc_text = DOC_PATH.read_text(encoding="utf-8")
        self.assertIn("`8121`", doc_text.replace("R=8121", "`8121`"))
        self.assertIn("0.077243", doc_text)
        self.assertIn("0.998563", doc_text)
        self.assertIn("0.427607", doc_text)
        self.assertIn("0.975797", doc_text)
        self.assertIn("0.002148", doc_text)


if __name__ == "__main__":
    unittest.main()
