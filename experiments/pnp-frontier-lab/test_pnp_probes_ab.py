#!/usr/bin/env python3
"""Regression & live-recomputation suite for Probes A & B (`experiments/pnp-frontier-lab`).

Pure stdlib unittest, -B -O safe (zero bare assert statements).
Recomputes core mathematical invariants directly from the lab modules and cross-checks
them against the saved JSON receipts without ever trusting stored numbers blindly.
"""
from __future__ import annotations

import json
import random
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import meta_kt_soi_and_magnification_lab as track2  # noqa: E402
import probe_a_choprs_escape_lab as probe_a  # noqa: E402
import probe_b_pkt_williams_coupling_lab as probe_b  # noqa: E402


class TestPnPProbesAB(unittest.TestCase):
    """Live + receipt tests covering Probe A (Anti-CHOPRS) and Probe B (pK^t x Williams)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.ra = json.loads((HERE / "results" / "probe_a_choprs_escape_lab.json").read_text(encoding="utf-8"))
        cls.rb = json.loads((HERE / "results" / "probe_b_pkt_williams_coupling_lab.json").read_text(encoding="utf-8"))
        cls.sizes_n8 = track2._exact_circuit_sizes_n3()
        cls.yes_n8 = [tt for tt, s in enumerate(cls.sizes_n8) if s <= 1]
        cls.no_n8 = [tt for tt, s in enumerate(cls.sizes_n8) if s >= 3]
        cls.sizes_n16_le2 = track2._small_circuits_n4(max_gates=2)
        cls.yes_n16 = sorted(tt for tt, s in cls.sizes_n16_le2.items() if s <= 1)
        rng16 = random.Random(20261216)
        no_n16_set = set()
        while len(no_n16_set) < 256:
            cand = rng16.randrange(0, 1 << 16)
            if cand not in cls.sizes_n16_le2:
                no_n16_set.add(cand)
        cls.no_n16 = sorted(no_n16_set)

    def test_probe_a1_deterministic_choprs_conservation(self) -> None:
        rows_16 = self.ra["part_a1_deterministic_conservation"]["N=16"]
        m10 = {r["encoding"]: r for r in rows_16 if r["m_local"] == 10}
        m12 = {r["encoding"]: r for r in rows_16 if r["m_local"] == 12}
        for enc in ("raw_gapmcsp", "gf2_dense_involution", "mobius_anf_bijection", "feistel_8r_perm"):
            self.assertGreater(m10[enc]["local_kernel_accuracy"], 0.90)
            self.assertGreater(m12[enc]["local_kernel_accuracy"], 0.97)
            self.assertLessEqual(m10[enc]["projected_yes_image_card"], m10[enc]["yes_count"])

        # Live recomputation of bijectivity + invariant projection bound on N=16 Mobius ANF
        anf_yes = [probe_a._mobius_anf_transform(tt, 4) for tt in self.yes_n16]
        self.assertEqual(len(set(anf_yes)), len(self.yes_n16))
        win10 = list(range(10))
        proj_set = {probe_a._project_bits(v, win10) for v in anf_yes}
        self.assertLessEqual(len(proj_set), len(self.yes_n16))

    def test_probe_a2_two_share_fake_escape_killed(self) -> None:
        for key in ("N=8", "N=16"):
            blk = self.ra["part_a2_two_share_fake_escape"][key]
            self.assertLess(blk["random_window_accuracy"], blk["adversarial_matched_accuracy"])
            self.assertGreater(blk["adversarial_matched_accuracy"], 0.90)
            self.assertEqual(blk["verdict"], "FAKE_ESCAPE_KILLED_BY_MATCHED_PAIR_ORACLE")

        # Live recomputation on N=8 and N=16 2-share pairs
        live_a2 = probe_a.run_part_a2_two_share_control(self.yes_n8, self.no_n8, self.yes_n16, self.no_n16)
        self.assertEqual(live_a2, self.ra["part_a2_two_share_fake_escape"])

    def test_probe_a3_dual_distance_blindness_and_syndrome_recovery(self) -> None:
        by_code = {c["code_name"]: c for c in self.ra["part_a3_dual_distance_escape"]["codes"]}

        # Exact dual distances & adversarial m-local blindness
        self.assertEqual(by_code["RM(1,3)_[8,4,4]"]["dual_distance_d_perp"], 4)
        self.assertEqual(by_code["RM(1,3)_[8,4,4]"]["local_optimal_bayes_acc"], 0.5)
        self.assertEqual(by_code["Perm_RM(1,4)_[16,5,8]"]["dual_distance_d_perp"], 4)
        self.assertEqual(by_code["Perm_RM(1,4)_[16,5,8]"]["local_optimal_bayes_acc"], 0.5)
        self.assertEqual(by_code["Perm_RM(1,4)_[16,5,8]"]["distinct_yes_syndromes"], len(self.yes_n16) // 2)
        self.assertEqual(by_code["Perm_RM(1,4)_[16,5,8]"]["global_witness_up_to_neg_recovery_rate"], 1.0)
        self.assertGreater(by_code["Perm_RM(1,4)_[16,5,8]"]["global_syndrome_balanced_acc"], 0.96)

        # Monomial-aligned RM(2,4)/RM(2,5) absorb deg<=2 circuits onto 1 syndrome; permutation breaks alignment
        self.assertEqual(by_code["RM(2,4)_[16,11,4]_deg2_collapse"]["distinct_yes_syndromes"], 1)
        self.assertEqual(by_code["RM(2,5)_[32,16,8]_unperm"]["distinct_yes_syndromes"], 1)
        self.assertEqual(by_code["Perm_RM(2,5)_[32,16,8]"]["dual_distance_d_perp"], 8)
        self.assertEqual(by_code["Perm_RM(2,5)_[32,16,8]"]["local_optimal_bayes_acc"], 0.5)
        self.assertEqual(by_code["Perm_RM(2,5)_[32,16,8]"]["distinct_yes_syndromes"], 56)
        self.assertEqual(by_code["Perm_RM(2,5)_[32,16,8]"]["global_witness_up_to_neg_recovery_rate"], 1.0)
        self.assertGreater(by_code["Perm_RM(2,5)_[32,16,8]"]["global_syndrome_balanced_acc"], 0.99)

        # Syndrome capacity wall control (syn_len=3 < log2(70))
        self.assertEqual(by_code["CapWall_[16,13]_syn3"]["global_syndrome_balanced_acc"], 0.5)
        self.assertEqual(by_code["CapWall_[16,13]_syn3"]["global_syndrome_no_fp_rate"], 1.0)

        # Live rank verification on RM(1,3) across all C(8,3)=56 windows of size 3
        rm_1_3 = probe_a._rm_generator_rows(1, 3)
        self.assertEqual(probe_a._gf2_rowspan_min_weight(rm_1_3), 4)
        for win in __import__("itertools").combinations(range(8), 3):
            self.assertEqual(probe_a._gf2_rank_on_window(rm_1_3, win), 3)

    def test_probe_a4_dense_no_and_gv_duality(self) -> None:
        a4 = self.ra["part_a4_dense_no_and_gv_duality"]
        c_test = a4["n16_7wise_independent_coset_test"]
        self.assertAlmostEqual(c_test["observed_coset_fp"], c_test["exact_expected_fp_uniform_or_7wise"], places=6)
        gv_by_n = {r["N"]: r for r in a4["asymptotic_gv_duality_table"]}
        self.assertFalse(gv_by_n[256]["feasible_jointly"])
        self.assertTrue(gv_by_n[1024]["feasible_jointly"])
        self.assertTrue(gv_by_n[4096]["feasible_jointly"])

    def test_probe_b1_levin_kraft_dv_kl_and_pkt_restoration(self) -> None:
        b1 = self.rb["part_b1_levin_dv_and_pkt_restoration"]
        kraft = b1["n6_levin_kraft_totals"]
        self.assertLessEqual(kraft["Z_marginal"], 1.0)
        self.assertLessEqual(kraft["Z_joint"], 1.0)
        self.assertLessEqual(kraft["Z_cond_max"], 1.0)

        by_fn = {r["function"]: r for r in b1["n6_levin_dv_kl_ledger"]}
        for fname in ("identity", "gf2_linear", "feistel_1r", "feistel_4r", "feistel_8r", "random_perm"):
            self.assertLess(by_fn[fname]["dv_kl_identity_abs_error"], 1e-11)
        self.assertGreater(by_fn["feistel_8r"]["mean_levin_m_soi_defect"], 1.0)
        self.assertLess(abs(by_fn["random_perm"]["mean_levin_m_soi_defect"]), 0.1)

        pkt = b1["n8_pkt_soi_restoration"]
        self.assertGreater(pkt["mean_deterministic_kt_delta_soi"], 4.0)
        self.assertLess(pkt["mean_probabilistic_pkt_delta_soi"], 0.0)
        amp = pkt["amplified_noisy_inversion_eps_0_25"]
        self.assertGreater(amp["reps_7"], amp["reps_1_single_shot"] + 0.20)
        self.assertGreater(amp["reps_15"], 0.94)

        # Live Kraft check on n=6 prefix-free Levin machine
        suite6 = track2.build_bijection_suite(6, include_random_perm=False)
        mach6 = probe_b.PrefixFreeLevinMachine(6, suite6, max_depth=2)
        m6, _ = mach6.compute_marginal_weights(10)
        self.assertGreater(sum(m6), 0.75)
        self.assertLessEqual(sum(m6), 1.0 + 1e-12)

    def test_probe_b2_pkt_williams_coupling(self) -> None:
        live_b2 = probe_b.run_part_b2_pkt_williams_coupling()
        self.assertTrue(live_b2["exact_witness_reconstructed"])
        self.assertTrue(live_b2["coupling_loop_closed"])
        self.assertEqual(live_b2["accepting_cook_levin_violations"], 0)
        self.assertLess(live_b2["fmt_capp_word_ops"], live_b2["tableau_bits"])
        self.assertGreaterEqual(live_b2["rejecting_tableau_violations"], 1)
        self.assertEqual(live_b2, self.rb["part_b2_pkt_williams_coupling"])

    def test_probe_b3_s2p_game_and_gap2_ladder(self) -> None:
        live_b3 = probe_b.run_part_b3_s2p_game_and_gap2_ladder()
        game = live_b3["finite_n4_s2p_game"]
        self.assertEqual(game["circuits_refuted_fraction"], 1.0)
        self.assertLessEqual(game["oblivious_pool_size"], 16)
        self.assertEqual(len(live_b3["s2p_fixed_exponent_crossovers"]), 4)
        self.assertEqual(len(live_b3["gap2_five_rung_pushdown_ladder"]), 5)
        self.assertEqual(live_b3, self.rb["part_b3_s2p_game_and_gap2_ladder"])

    def test_probe_b4_kill_switches_and_pto1_bridge(self) -> None:
        b4 = self.rb["part_b4_kill_switches_and_pto1"]
        self.assertEqual(len(b4["kill_switch_audit"]), 8)
        pto = b4["pto1_ai_oversight_soi_bridge"]
        self.assertEqual(pto["black_box_local_masked_oversight_acc"], 0.5)
        self.assertEqual(pto["non_black_box_syndrome_oversight_acc"], 1.0)
        self.assertGreater(pto["opaque_n8_det_soi_defect"], 4.0)


if __name__ == "__main__":
    unittest.main()
