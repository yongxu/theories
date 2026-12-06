#!/usr/bin/env python3
"""Independent verification tests for KRW5 Wall 5D Lab (`EXACT_LEAN=0`, `-B -O -W error`)."""

from __future__ import annotations

import ast
import json
import math
import unittest
from pathlib import Path

import krw5_dynamic_holonomy_lab as lab


HERE = Path(__file__).resolve().parent
REPORT_PATH = HERE / "results" / "krw5_dynamic_holonomy_report.json"


class TestKRW5Wall5DLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = lab.build_full_report()
        cls.saved_text = REPORT_PATH.read_text(encoding="utf-8")
        cls.saved = json.loads(cls.saved_text)

    def test_deterministic_json_byte_for_byte(self) -> None:
        fresh_text = json.dumps(self.report, indent=2, sort_keys=True) + "\n"
        self.assertEqual(fresh_text, self.saved_text)

    def test_door1_three_term_conservation_and_entanglement_immunity(self) -> None:
        s1 = self.report["suite1_door1_dynamic_holonomy"]
        by_name = {b["benchmark"]: b for b in s1["benchmarks"]}

        for b in s1["benchmarks"]:
            self.assertLess(b["max_3term_conservation_err"], 1e-10)
            for pot in ("maxD", "sum_maxZ", "sum_avgAliveZ", "sum_avgAllZ"):
                self.assertEqual(b["dynamic_reset_potentials"][pot]["s1_violations"], 0)

        # Killer Test 2 (XOR_2<>MAJ_3 M_eq): exact zero-bias entanglement immunity at Step 3 (top OR gate of MAJ_3)
        cert = s1["meq_step3_zero_bias_entanglement_cert"]
        self.assertAlmostEqual(cert["q3_uniform_delta_side"], 0.0, places=12)
        self.assertEqual(len(cert["step3_maj3_or_gate_left_X1_words"]), 2)
        self.assertEqual(len(cert["step3_maj3_or_gate_right_X1_words"]), 2)
        self.assertAlmostEqual(cert["fiber_mi_I_X0_X1_at_step3"], math.log2(4.0 / 3.0), places=5)
        self.assertAlmostEqual(cert["delta_side_created_at_step4"], math.log2(4.0 / 3.0) - 1.0 / 3.0, places=5)
        self.assertLess(cert["exact_conservation_gap"], 1e-5)
        self.assertAlmostEqual(cert["step3_max_per_z0_drift_bits"], math.log2(3.0), places=5)
        self.assertAlmostEqual(cert["uncoupled_blk0_false_block_vuln_frac"], 0.75, places=12)

        # True (S2) monochromatic leaf check on 64leaf
        s2_64 = s1["true_s2_monochromatic_leaf_check_64leaf"]
        self.assertAlmostEqual(s2_64["R_mono_sum_maxZ"], 2.0, places=6)
        self.assertAlmostEqual(s2_64["R_mono_sum_avgAliveZ"], 2.0, places=6)
        self.assertAlmostEqual(s2_64["R_mono_sum_avgAllZ"], 2.0, places=6)
        self.assertAlmostEqual(s2_64["true_s2_sound_lb_upper_cap"], 16.0, places=6)

        # Collapse of dynamic side-block reset potentials on 64leaf & 88leaf
        b64 = by_name["3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal"]
        b88 = by_name["Parity_3<>Parity_3/88leaf_P5xP4"]
        bp4 = by_name["Parity_3<>Parity_3/88leaf_P4_first"]
        self.assertEqual(b64["dynamic_reset_potentials"]["sum_maxZ"]["observed_ratio"], 32.0)
        self.assertEqual(b64["dynamic_reset_potentials"]["sum_avgAliveZ"]["observed_ratio"], 32.0)
        self.assertEqual(b88["dynamic_reset_potentials"]["sum_maxZ"]["observed_ratio"], 24.0)
        self.assertEqual(b88["dynamic_reset_potentials"]["sum_avgAliveZ"]["observed_ratio"], 24.0)

        # Zero-marginal stealth, depth-2 joint direction annihilation vs positive single-block overlap, OGP1 twist
        self.assertEqual(b88["uncoupled_heavy_walk"][1]["max_single_block_marginal_def"], 0.0)
        self.assertEqual(b64["uncoupled_heavy_walk"][1]["max_single_block_marginal_def"], 0.0)
        self.assertEqual(b88["coupled_heavy_trace"][2]["plaquette_broken_twist"], 4)
        self.assertEqual(b64["coupled_heavy_trace"][2]["plaquette_broken_twist"], 12)
        self.assertAlmostEqual(bp4["uncoupled_heavy_walk"][-1]["false_block_pair_frac"], 0.5, places=6)
        self.assertTrue(all(len(br["annihilated_dirs"]) >= 1 for br in b64["depth2_direction_partition"]))
        self.assertTrue(all(len(br["annihilated_dirs"]) >= 1 for br in b88["depth2_direction_partition"]))
        self.assertTrue(
            all(all(br["annihilated_dir_all_single_blocks_overlap"].values()) for br in b64["depth2_direction_partition"])
        )

        # O5 shallow leaf depth-4 termination with zero side-KL / TC / holonomy
        bsh = by_name["XOR_2<>MAJ_3/O5_shallow"]
        self.assertEqual(bsh["coupled_heavy_trace"][-1]["step"], 4)
        self.assertAlmostEqual(bsh["coupled_heavy_trace"][-1]["neg_log2_Z"], 2.0 + math.log2(16.0 / 9.0), places=5)
        self.assertAlmostEqual(bsh["coupled_heavy_trace"][-1]["delta_side"], 0.0, places=12)

    def test_door2_nonpsd_hereditary_s1_exhibits_and_w5d1_collapse(self) -> None:
        s2 = self.report["suite2_door2_nonpsd_3tensors"]
        exhibits = s2["nonpsd_hereditary_s1_exhibits"]
        self.assertEqual(len(exhibits), 3)
        for ex in exhibits:
            self.assertEqual(ex["subrectangles_checked"], 225)
            self.assertEqual(ex["alice_s1_violations"], 0)
            self.assertEqual(ex["bob_s1_violations"], 0)
            self.assertGreater(ex["min_alice_s1_slack"], 0.05)
            self.assertGreater(ex["min_bob_s1_slack"], 0.30)
            ca = ex["collapse_audit"]
            self.assertLess(ca["reconstruction_err"], 1e-12)
            self.assertLessEqual(ca["root_sigma"], ca["w5d1_upper_bound"] + 1e-4)

        zoo_audits = s2["outer_zoo_nonpsd_collapse_audits"]
        self.assertEqual(len(zoo_audits), 5)
        for row in zoo_audits:
            self.assertLess(row["slice_min_eig"], -0.06)
            self.assertEqual(row["s1_verification"]["protocol_tree_s1_violations"], 0)
            self.assertEqual(row["s1_verification"]["random_alice_s1_violations"], 0)
            self.assertLess(row["reconstruction_err"], 1e-12)
            self.assertLessEqual(row["ratio_root_over_max_lit"], row["w5d1_cap_2N2_minus_N"] + 1e-4)

    def test_door3_frobenius_submodularity_and_80leaf_dense_rank_refutation(self) -> None:
        s3 = self.report["suite3_door3_dense_rank_barriers"]
        p3_scan = s3["parity3_exhaustive_gf2_rank_scan"]
        self.assertEqual(p3_scan["matrices_checked"], 65535)
        self.assertEqual(p3_scan["max_ratio"], 4.0)
        self.assertLessEqual(p3_scan["max_ratio"], p3_scan["two_m_cap"])

        for row in s3["frobenius_submodularity_and_2m_collapse"]:
            for fl in ("R", "F2", "F3"):
                fr = row["fields"][fl]
                self.assertEqual(fr["submodularity_violations"], 0)
                self.assertEqual(fr["xor_subadditivity_violations"], 0)
                self.assertLessEqual(fr["sum_th_tilde"], fr["sum_lit_tilde"])
                self.assertLessEqual(fr["ratio"], fr["two_m_cap"] + 1e-9)

        for crow in s3["full_communication_matrix_rank_collapse"]:
            self.assertLessEqual(crow["ratio"], crow["self_contained_2N_cap"] + 1e-9)

        # Independent rank recomputation of exact 80-leaf 6-bit witness W_P = 2 J_3 - I_3
        ref = s3["concrete_80leaf_dense_rank_s1_refutation"]
        self.assertTrue(ref["protocol_valid"])
        self.assertEqual(ref["protocol_leaves"], 80)
        self.assertEqual(lab.rank_real(ref["W_parent"]), 3)
        self.assertEqual(lab.rank_real(ref["W_child0"]), 1)
        self.assertEqual(lab.rank_real(ref["W_child1"]), 1)
        self.assertEqual(lab.rank_mod_p(ref["W_parent"], 2), 3)
        self.assertEqual(lab.rank_mod_p(ref["W_parent"], 3), 3)
        self.assertEqual(lab.rank_mod_p(ref["W_parent"], 7), 3)
        self.assertEqual(lab.rank_mod_p(ref["W_parent"], 5), 2)  # det(2 J_3 - I_3) = 5 == 0 (mod 5)!

        # Exponential (S2) leaf-rank blowup check (explicit monochromatic leaf reaches 2^{m-1}!)
        leaf_by_p = {r["protocol"]: r for r in s3["s2_leaf_rank_blowup_audit"]}
        self.assertEqual(leaf_by_p["Parity_3<>Parity_3/88leaf_P5xP4"]["observed_max_leaf_rank_W1"], 4)
        self.assertEqual(leaf_by_p["Parity_3<>Parity_3/88leaf_P5xP4"]["explicit_monochromatic_leaf_rank_W1"], 4)
        self.assertEqual(
            leaf_by_p["3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal"]["explicit_monochromatic_leaf_rank_W1"],
            8,
        )
        self.assertEqual(
            leaf_by_p["3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal"]["worst_direction_matching_rank"],
            8,
        )

    def test_hygiene_zero_bare_asserts_no_home_paths_no_pycache(self) -> None:
        prod_src = (HERE / "krw5_dynamic_holonomy_lab.py").read_text(encoding="utf-8")
        tree = ast.parse(prod_src)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0, "Bare assert found in production lab script")

        forbidden = "/" + "Users" + "/"
        for p in (HERE / "krw5_dynamic_holonomy_lab.py", HERE / "test_krw5_dynamic_holonomy_lab.py", REPORT_PATH):
            self.assertNotIn(forbidden, p.read_text(encoding="utf-8"), f"Home path literal found in {p.name}")

        self.assertFalse((HERE / "__pycache__").exists(), "__pycache__ directory present in lab dir")


if __name__ == "__main__":
    unittest.main()
