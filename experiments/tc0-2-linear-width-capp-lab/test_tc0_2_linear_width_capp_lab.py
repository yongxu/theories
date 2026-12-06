#!/usr/bin/env python3
"""Regression, Soundness, Audit-Remediation & Doc-vs-JSON Lock Suite for TC0-2.

Zero bare assert statements (-O safe); uses unittest assertions and runtime checks only.
"""
from __future__ import annotations

import ast
import json
import re
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
JSON_PATH = HERE / "results" / "tc0_2_linear_width_capp.json"
LAB_PATH = HERE / "tc0_2_linear_width_capp_lab.py"
DRAFT_DIR = REPO_ROOT / "drafts" / "2026-12-06-tc0-2-linear-width-capp"
DRAFT_PATH = DRAFT_DIR / "TC0-2-LINEAR-WIDTH-AND-SUPERLINEAR-WIRE-FASTCAPP.md"
AUDIT_PATH = DRAFT_DIR / "ADVERSARIAL-REVIEW-NOTES.md"
BOARD_ROW_PATH = REPO_ROOT / "_process" / "board" / "rows" / "TC0-2.md"

sys.path.insert(0, str(HERE))
import tc0_2_linear_width_capp_lab as lab  # noqa: E402


class TestTC02LinearWidthCAPP(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        cls.draft = DRAFT_PATH.read_text(encoding="utf-8")
        cls.board = BOARD_ROW_PATH.read_text(encoding="utf-8")

    def test_zero_bare_asserts_no_home_leaks_and_links_valid(self) -> None:
        for py_path in (LAB_PATH, Path(__file__).resolve()):
            tree = ast.parse(py_path.read_text(encoding="utf-8"))
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py_path.name}")

        home_prefix = chr(47) + "Users" + chr(47)
        for text_path in (LAB_PATH, Path(__file__).resolve(), JSON_PATH, DRAFT_PATH, AUDIT_PATH, BOARD_ROW_PATH):
            self.assertTrue(text_path.exists(), f"Missing owned artifact: {text_path}")
            txt = text_path.read_text(encoding="utf-8")
            self.assertNotIn(home_prefix, txt, f"Absolute home path leak in {text_path.name}")

        # Validate every relative markdown link across our owned .md files
        link_re = re.compile(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)")
        for md_path in (DRAFT_PATH, AUDIT_PATH, BOARD_ROW_PATH):
            txt = md_path.read_text(encoding="utf-8")
            for target in link_re.findall(txt):
                if target.startswith(("http://", "https://", "mailto:")):
                    continue
                resolved = (md_path.parent / target).resolve()
                self.assertTrue(resolved.exists(), f"Broken markdown link {target!r} in {md_path.name}")

    def test_audit_remediations_p0_hoeffding_rank0_nondictator_ledger(self) -> None:
        # [P0-2] Huge-weight (W = 2^80 > 2^52) Hoeffding must NOT suffer float64 cancellation!
        maj, p_fail = lab._exact_hoeffding_tail_bound(
            cur_sum=(1 << 80) + 1, rem_sum=-1, rem_l2sq=1, theta=(1 << 80) + 1
        )
        self.assertEqual(maj, 0, "Float64 cancellation flipped majority bit at W=2^80")
        self.assertGreaterEqual(p_fail, 0.5, f"Hoeffding bound {p_fail} under-estimated true prob 0.5")

        # Conservative nonzero floor when exponent < -700 (never returns 0.0 when rem_l2sq > 0)
        maj_ext, p_ext = lab._exact_hoeffding_tail_bound(cur_sum=10_000, rem_sum=0, rem_l2sq=1, theta=0)
        self.assertEqual(maj_ext, 1)
        self.assertGreater(p_ext, 0.0)

        # [P1-4] All-zero weight matrix (rank r == 0) must not crash latent_kd_kleene_capp
        c_zero = {
            "name": "ZeroRankTest",
            "family": "zero_rank",
            "depth": 2,
            "n": 8,
            "s1": 4,
            "weight_bound": 0,
            "bottom_wires": 0,
            "total_wires": 4,
            "layer1": [([0] * 8, 0), ([0] * 8, 1), ([0] * 8, 0), ([0] * 8, -1)],
            "top_w": [1, 1, 1, 1],
            "top_theta": 3,
        }
        r_zero = lab.latent_kd_kleene_capp(c_zero)
        self.assertEqual(r_zero["effective_rank"], 0)
        self.assertEqual(r_zero["sat_count"], 1 << 8)

        # [P1-3] Non-dictator & non-degenerate verification on DenseHeavyCI at n = 16
        c_hv = lab.make_dense_heavy_critical_index_circuit(16, 12, 256, seed=41000 + 1600 + 20 + 12, depth=2)
        tot = 1 << 16
        ones = 0
        agree_x0 = 0
        for x in range(tot):
            h1 = [1 if sum(w[i] for i in range(16) if (x >> i) & 1) >= th else 0 for w, th in c_hv["layer1"]]
            out = lab.eval_upper_boolean(c_hv, h1)
            ones += out
            if out == (x & 1):
                agree_x0 += 1
        p_hv = ones / float(tot)
        self.assertGreater(p_hv, 0.25)
        self.assertLess(p_hv, 0.75)
        self.assertLess(abs(agree_x0 / float(tot) - 0.5), 0.40, "DenseHeavyCI collapsed to 1-bit dictator!")

        # [P0-1] Exact unit-constant Matousek ceiling at n=4096 must be 124 (not 468)
        ledger = self.data["route3_williams_bridge_ledger"]
        by_n = {r["n"]: r for r in ledger}
        self.assertEqual(by_n[24]["route2a_matousek_unit_const_max_rank_at_s1_eq_n"], 1)
        self.assertEqual(by_n[256]["route2a_matousek_unit_const_max_rank_at_s1_eq_n"], 10)
        self.assertEqual(by_n[1024]["route2a_matousek_unit_const_max_rank_at_s1_eq_n"], 35)
        self.assertEqual(by_n[4096]["route2a_matousek_unit_const_max_rank_at_s1_eq_n"], 124)

    def test_meta_and_ground_truth_soundness(self) -> None:
        meta = self.data["meta"]
        self.assertTrue(meta["python_O_safe"])
        self.assertTrue(meta["deterministic"])
        self.assertFalse(meta["materializes_2n_table"])
        self.assertTrue(meta["independent_ground_truth"])

        gt = self.data["ground_truth_oracle_cross_checks"]
        self.assertEqual(len(gt), 5)
        for r in gt:
            self.assertTrue(r["exact_match"])
            self.assertEqual(r["direct_sat"], r["gray_sat"])

        sc = self.data["independent_soundness_verifications"]
        self.assertEqual(len(sc), 16)
        for r in sc:
            self.assertTrue(r["integer_sound"])
            tot = 1 << r["n"]
            self.assertLessEqual(r["sure_ones"], r["exact_sat"])
            self.assertLessEqual(r["exact_sat"], tot - r["sure_zeros"])

    def test_live_exact_soundness_and_determinism_on_n14_and_n16(self) -> None:
        c_sp = lab.make_sparse_wire_depth2_circuit(16, 12, 3, 256, seed=99101)
        gt_sp = lab.exact_direct_bruteforce_ground_truth(c_sp)
        r1a_a = lab.is_collapse_exact_capp(c_sp)
        r1a_b = lab.is_collapse_exact_capp(c_sp)
        self.assertEqual(r1a_a, r1a_b)
        self.assertEqual(r1a_a["sat_count"], gt_sp)

        c_r1 = lab.make_low_rank_dense_circuit(16, 12, 1, 256, seed=99102)
        gt_r1 = lab.exact_gray_bruteforce_ground_truth(c_r1)
        self.assertGreater(gt_r1 / float(1 << 16), 0.25)
        self.assertLess(gt_r1 / float(1 << 16), 0.75)
        res_r1 = lab.latent_kd_kleene_capp(c_r1)
        self.assertEqual(res_r1["sat_count"], gt_r1)

        c_r2 = lab.make_low_rank_dense_circuit(14, 10, 2, 128, seed=99103)
        gt_r2 = lab.exact_direct_bruteforce_ground_truth(c_r2)
        res_r2 = lab.latent_kd_kleene_capp(c_r2, target_eps=0.05, min_leaf=4)
        self.assertLessEqual(res_r2["sure_ones"], gt_r2)
        self.assertLessEqual(gt_r2, (1 << 14) - res_r2["sure_zeros"])

        c_unb = lab.make_unbalanced_superlinear_wire_circuit(14, 6, 2, 3, 14, 128, seed=99104)
        gt_unb = lab.exact_direct_bruteforce_ground_truth(c_unb)
        res_unb = lab.derandomized_rr_ci_capp(c_unb, target_k=5)
        self.assertLessEqual(res_unb["sure_ones"], gt_unb)
        self.assertLessEqual(gt_unb, (1 << 14) - res_unb["sure_zeros"])

    def test_route1a_and_route1b_break_wall_1b(self) -> None:
        r1a_d2 = [r for r in self.data["route1a_is_collapse_depth2"] if r["n"] >= 24]
        self.assertEqual(len(r1a_d2), 15)
        for r in r1a_d2:
            self.assertEqual(r["status"], "EXACT_SUB_2N")
            self.assertEqual(r["certified_max_err"], 0.0)
            self.assertGreater(r["speedup_vs_2n"], 9.0)
            self.assertGreater(r["est_prob"], 0.25)
            self.assertLess(r["est_prob"], 0.85)

        r1a_d3 = self.data["route1a_is_collapse_depth3"]
        self.assertEqual(len(r1a_d3), 6)
        for r in r1a_d3:
            self.assertEqual(r["status"], "EXACT_SUB_2N")
            self.assertGreater(r["speedup_vs_2n"], 25.0)

        r1b_rr = self.data["route1b_derandomized_rr_ci_unbalanced"]
        self.assertEqual(len(r1b_rr), 7)
        cert_rr = [r for r in r1b_rr if r["status"] == "SUB_2N_CERTIFIED"]
        self.assertEqual(len(cert_rr), 5)
        unif_rr = [r for r in r1b_rr if r["heavy_mode"] == "uniform"]
        self.assertEqual(len(unif_rr), 1)
        self.assertGreater(unif_rr[0]["hoeffding_frozen_total"], 100)
        self.assertGreater(unif_rr[0]["aborted_heavy_leaves"], 1000)

        # Non-dictator dense heavy-CI checks: all midpoints strictly in [0.40, 0.75]
        for r in self.data["route1b_dense_heavy_critical_index"]:
            if r["n"] >= 24:
                self.assertGreater(r["est_midpoint"], 0.40)
                self.assertLess(r["est_midpoint"], 0.75)

    def test_route2_non_degenerate_and_gaussian_counterexample(self) -> None:
        r1_rows = [r for r in self.data["route2a_latent_kd_kleene"] if r["effective_rank"] == 1 and r["n"] >= 24]
        self.assertEqual(len(r1_rows), 10)
        for r in r1_rows:
            self.assertEqual(r["status"], "EXACT_SUB_2N")
            self.assertEqual(r["empty_tensor_cells"], 0)
            self.assertGreater(r["est_prob"], 0.35)
            self.assertLess(r["est_prob"], 0.65)
            self.assertGreater(r["speedup_vs_2n"], 3.0)

        r2_cert = [
            r for r in self.data["route2a_latent_kd_kleene"]
            if r["effective_rank"] == 2 and r["status"] == "SUB_2N_CERTIFIED"
        ]
        self.assertEqual(len(r2_cert), 3)
        for r in r2_cert:
            self.assertLessEqual(r["certified_max_err"], 0.05)
            self.assertGreater(r["speedup_vs_2n"], 1.3)
            self.assertEqual(r["empty_tensor_cells"], 0)

        for r in self.data["route2b_occupied_cells_and_arrangements"]:
            self.assertLessEqual(r["occupied_left_cells_B12"], r["two_pow_nL"])
            self.assertLessEqual(r["realizable_sign_patterns_max"], r["zaslavsky_Phi_s1_r"])

        g_aud = self.data["route2c_gaussian_sketch_audit"]
        self.assertEqual(len(g_aud), 2)
        self.assertFalse(g_aud[0]["certified"])
        self.assertFalse(g_aud[1]["certified"])
        self.assertGreater(g_aud[1]["abs_err"], 0.30)
        self.assertEqual(g_aud[1]["route1b_exact_err"], 0.0)

    def test_route3_wall_1b2_adversarial_and_doc_lock(self) -> None:
        w24 = [r for r in self.data["route3_wall_1b2_adversarial_expander"] if r["n"] == 24]
        self.assertEqual(len(w24), 6)
        for r in w24:
            self.assertEqual(r["effective_rank"], r["s1"])
            self.assertEqual(r["route1a_K_size"], 1)
            self.assertEqual(r["route1a_status"], "WALL_1B2_EXCEEDS_2N")
            self.assertGreater(r["route1b_cert_err"], 0.45)
        self.assertGreater(w24[-1]["route2a_cert_err"], 0.49)

        # Doc-vs-JSON numerical lock checks on key headline figures & remediated ledger
        for needle in (
            "25,764.033x",
            "75.778x",
            "122.718x",
            "9.722x",
            "67.431x",
            "7.474x",
            "6.048x",
            "15.961x",
            "15.369x",
            "62.397x",
            "11.343x",
            "1.399x",
            "1.394x",
            "3.927x",
            "0.336426",
            "0.499985",
            "86,698",
            "`124`",
            "Theorem 3B",
        ):
            self.assertIn(needle, self.draft, f"Draft missing locked metric: {needle}")
        self.assertNotIn("`468`", self.draft, "Stale P0-1 inflated rank `468` leaked into draft")
        self.assertNotIn("Thm 3A–3C", self.draft, "Dangling Thm 3C reference leaked into draft")


if __name__ == "__main__":
    unittest.main()
