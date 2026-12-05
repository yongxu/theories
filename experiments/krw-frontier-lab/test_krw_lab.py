#!/usr/bin/env python3
"""Unit tests for experiments/krw-frontier-lab (100% -O safe, zero assert statements).

Verifies:
  1. Exact base-function KW depth, leaves, and Khrapchenko values (Parity_2..4, MAJ_3,
     NAE_3, MUX_3, Tribes_2x2, Bent_4, NM4_Sk).
  2. Exact 2x2 and 2x3/3x2 composed depth, protocol verification, and zero-deficit results.
  3. Exact positive depth deficit (Delta = +1) on non-monotone OR_3 ⋄ NM4_Sk and OR_5 ⋄ OR_3.
  4. Exact leaf sub-multiplicativity on Parity_3 ⋄ Parity_3 (88 < 100 leaves) AND its
     verified violation of Strong Composition KW(Parity_3) ⊛ KW(Parity_3).
  5. Exact universal games U_2 (D=2), U_3 (D=4), f ⋄ U_2, and U_2 ⋄ U_2 (D=4).
  6. Exact Strong Composition KW_f ⊛ KW_g solver and strict separation from standard KW_{f ⋄ g}.
  7. Cross-block mutual information tracer reproducing exact 1.0 bit = ln(2) nats at
     XOR_2 ⋄ MAJ_3 root and non-trivial step-by-step TC jumps on rebalanced protocols.
  8. Universal potential stress-tester verifying all 3 mandatory inequalities and
     independently validating every emitted minimal counterexample rectangle and split.
  9. Saved JSON report results/frontier_atlas.json schema and integrity check.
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

from deficit_atlas import (
    block_correlation_metrics,
    build_optimal_parity_formula,
    build_rebalanced_or3_nm4_formula,
    check_strong_composition_compliance,
    trace_protocol_mutual_info,
    verify_formula_on_function,
)
from kw_solver import (
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_f_compose_universal_game,
    make_kw_function_game,
    make_strong_composition_game,
    make_universal_compose_universal_game,
    make_universal_game,
    solve_exact_demorgan_depth,
    solve_exact_demorgan_leaves,
    solve_exact_small_promise_kw,
    solve_exact_strong_kw_depth,
    solve_exact_strong_kw_leaves,
    standard_functions,
)
from potential_stress import (
    KWRectangle,
    StressInstance,
    default_stress_instances,
    phi_dv_hamming_tilted,
    phi_khrapchenko_log2,
    phi_log2_area,
    phi_min_entropy_cover_excess,
    phi_naive_indep_block_entropy,
    phi_sc3_fiber_khrapchenko,
    stress_test_potential,
)
from single_trajectory_walk import (
    build_o5_shallow_leaf_protocol,
    build_p3_meq_root_protocol,
    run_phase3_walk_suite,
    walk_protocol_trajectory,
)
from two_phase_probe import (
    CompatSpectralOracle,
    _rect_outer_and_deficiency_stats,
    base_spectral_adv2,
    exact_min_kappa_half,
    measure_inner_shrinkage_profile,
    peel_protocol_two_phase,
    prove_parity9_one_step_peeling_82,
    stress_test_hybrid_peeling_seam,
)


class TestExactKWSolver(unittest.TestCase):
    def setUp(self) -> None:
        self.fns = standard_functions()
        self.cache = {}

    def test_base_functions_exact_depth_and_leaves(self) -> None:
        expected = {
            "AND_2": (1, 2),
            "OR_2": (1, 2),
            "XOR_2": (2, 4),
            "AND_3": (2, 3),
            "OR_3": (2, 3),
            "MAJ_3": (3, 5),
            "Parity_3": (4, 10),
            "NAE_3": (3, 6),
            "MUX_3": (2, 4),
            "Tribes_2x2": (2, 4),
            "Bent_4": (3, 8),
            "Parity_4": (4, 16),
            "NM4_Sk": (3, 4),
        }
        for name, (exp_d, exp_l) in expected.items():
            fn = self.fns[name]
            d_res = solve_exact_demorgan_depth(fn, max_depth=4, layer_cache=self.cache)
            l_res = solve_exact_demorgan_leaves(fn, max_leaves=16)
            self.assertTrue(d_res["exact"], f"{name} depth not exact")
            self.assertTrue(l_res["exact"], f"{name} leaves not exact")
            self.assertEqual(d_res["min_depth"], exp_d, f"{name} depth mismatch")
            self.assertEqual(l_res["min_leaves"], exp_l, f"{name} leaves mismatch")
            # Verify formula -> KW protocol roundtrip on KW_f
            verify_formula_on_function(d_res["formula"], fn)
            verify_formula_on_function(l_res["formula"], fn)
            kw = make_kw_function_game(fn)
            proto = formula_to_kw_protocol(d_res["formula"], kw)
            ver = kw.verify_protocol(proto)
            self.assertTrue(ver["valid"])
            self.assertEqual(ver["depth"], exp_d)

    def test_exact_2x2_and_key_6bit_compositions(self) -> None:
        # XOR_2 ⋄ AND_2: exact D=3, L=8
        comp = compose_functions(self.fns["XOR_2"], self.fns["AND_2"])
        d_res = solve_exact_demorgan_depth(comp, max_depth=4, layer_cache=self.cache)
        l_res = solve_exact_demorgan_leaves(comp, max_leaves=8)
        self.assertEqual(d_res["min_depth"], 3)
        self.assertEqual(l_res["min_leaves"], 8)
        # XOR_2 ⋄ MAJ_3: exact D=5 (exhaustively no depth-4 formula!)
        xm = compose_functions(self.fns["XOR_2"], self.fns["MAJ_3"])
        xm_d = solve_exact_demorgan_depth(xm, max_depth=4, layer_cache=self.cache)
        self.assertIsNone(xm_d["min_depth"])
        self.assertEqual(xm_d["lower_bound"], 5)
        # XOR_2 ⋄ Parity_3: exact D=6 via Khrapchenko (36 > 32)
        xp = compose_functions(self.fns["XOR_2"], self.fns["Parity_3"])
        xp_d = solve_exact_demorgan_depth(xp, max_depth=4, layer_cache=self.cache)
        self.assertEqual(xp_d["lower_bound"], 6)
        # XOR_2 ⋄ MUX_3: exact D=4
        xmux = compose_functions(self.fns["XOR_2"], self.fns["MUX_3"])
        xmux_d = solve_exact_demorgan_depth(xmux, max_depth=4, layer_cache=self.cache)
        self.assertEqual(xmux_d["min_depth"], 4)
        verify_formula_on_function(xmux_d["formula"], xmux)

    def test_universal_and_strong_composition_games(self) -> None:
        # U_2 exact depth 2, U_3 exact depth 4 (Tardos-Zwick)
        u2 = make_universal_game(2)
        r2 = solve_exact_small_promise_kw(u2, max_depth=4)
        self.assertTrue(r2["exact"])
        self.assertEqual(r2["min_depth"], 2)
        self.assertTrue(u2.verify_protocol(r2["protocol"])["valid"])

        u3 = make_universal_game(3)
        r3 = solve_exact_small_promise_kw(u3, max_depth=4)
        self.assertTrue(r3["exact"])
        self.assertEqual(r3["min_depth"], 4)
        self.assertTrue(u3.verify_protocol(r3["protocol"])["valid"])

        # f ⋄ U_2 and U_2 ⋄ U_2 verified canonical protocols
        xu2 = make_f_compose_universal_game(self.fns["XOR_2"], 2)
        rxu2 = solve_exact_small_promise_kw(xu2, max_depth=5)
        vxu2 = xu2.verify_protocol(rxu2["protocol"])
        self.assertTrue(vxu2["valid"])
        self.assertEqual(vxu2["depth"], 4)

        u22 = make_universal_compose_universal_game(2, 2)
        ru22 = solve_exact_small_promise_kw(u22, max_depth=5)
        vu22 = u22.verify_protocol(ru22["protocol"])
        self.assertTrue(vu22["valid"])
        self.assertEqual(vu22["depth"], 4)

        # Strong composition KW(XOR_2) ⊛ KW(AND_2): exact D=3, L=8
        sg = make_strong_composition_game(self.fns["XOR_2"], self.fns["AND_2"])
        sd = solve_exact_strong_kw_depth(sg, max_depth=4)
        sl = solve_exact_strong_kw_leaves(sg, max_leaves=8, build_cap=8)
        self.assertEqual(sd["min_depth"], 3)
        self.assertEqual(sl["min_leaves"], 8)
        self.assertTrue(sg.verify_protocol(sd["protocol"])["valid"])
        self.assertTrue(sg.verify_protocol(sl["protocol"])["valid"])


class TestDeficitWitnessesAndMITracer(unittest.TestCase):
    def setUp(self) -> None:
        self.fns = standard_functions()

    def test_exact_positive_depth_deficit_or3_nm4(self) -> None:
        comp = compose_functions(self.fns["OR_3"], self.fns["NM4_Sk"])
        form = build_rebalanced_or3_nm4_formula()
        verify_formula_on_function(form, comp)
        self.assertEqual(form.depth(), 4)  # beats naive 2 + 3 = 5 (Delta = +1)
        self.assertEqual(form.leaves(), 12)
        kw = make_kw_function_game(comp)
        proto = formula_to_kw_protocol(form, kw)
        ver = kw.verify_protocol(proto)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["depth"], 4)
        mi = trace_protocol_mutual_info(kw, proto, include_full_tree=False)
        self.assertGreater(mi["max_node_tc_bits"], 0.5)

    def test_sub_multiplicative_parity9_and_strong_comp_violation(self) -> None:
        p3 = self.fns["Parity_3"]
        comp = compose_functions(p3, p3)
        form = build_optimal_parity_formula(list(range(9)))
        verify_formula_on_function(form, comp)
        self.assertEqual(form.leaves(), 88)  # strictly < 10 * 10 = 100!
        kw = make_kw_function_game(comp)
        proto = formula_to_kw_protocol(form, kw)
        ver = kw.verify_protocol(proto)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["leaves"], 88)
        sc = check_strong_composition_compliance(proto, p3, p3, kw)
        self.assertFalse(sc["obeys_strong_composition"])
        self.assertGreater(sc["violating_pairs"], 0)
        self.assertIsNotNone(sc["first_violation"])
        mi = trace_protocol_mutual_info(kw, proto, include_full_tree=False)
        self.assertAlmostEqual(mi["root_alice_tc_bits"], 1.0, places=5)
        self.assertAlmostEqual(mi["max_node_tc_bits"], 2.0, places=5)

    def test_xor2_maj3_exact_log2_nats_correlation_wall(self) -> None:
        comp = compose_functions(self.fns["XOR_2"], self.fns["MAJ_3"])
        kw = make_kw_function_game(comp)
        m = block_correlation_metrics(kw.alice_words, kw.full_a_mask, 2, 3)
        self.assertAlmostEqual(m["total_correlation_nats"], math.log(2.0), places=5)
        self.assertAlmostEqual(m["total_correlation_bits"], 1.0, places=5)
        self.assertAlmostEqual(m["max_pairwise_mi_bits"], 1.0, places=5)


class TestUniversalPotentialStressTester(unittest.TestCase):
    def setUp(self) -> None:
        self.fns = standard_functions()
        # Fast focused instance list (2x2 std + 2x2 strong comp + 2x3 XOR_2 ⋄ MAJ_3)
        all_insts = default_stress_instances()
        keep = {"XOR_2 ⋄ AND_2", "XOR_2 ⋄ XOR_2", "XOR_2 ⋄ MAJ_3", "KW(XOR_2) ⊛ KW(AND_2)"}
        self.insts = [i for i in all_insts if i.name in keep]

    def _verify_split_cx(self, inst: StressInstance, cx: dict) -> None:
        """Independently verify that an emitted counterexample is a legal partition of a valid rectangle."""
        p_a = int(cx["parent_rect"]["a_mask"], 16)
        p_b = int(cx["parent_rect"]["b_mask"], 16)
        l_a = int(cx["left_rect"]["a_mask"], 16)
        l_b = int(cx["left_rect"]["b_mask"], 16)
        r_a = int(cx["right_rect"]["a_mask"], 16)
        r_b = int(cx["right_rect"]["b_mask"], 16)
        self.assertGreater(p_a, 0)
        self.assertGreater(p_b, 0)
        if cx["speaker"] == "alice":
            self.assertEqual(l_b, p_b)
            self.assertEqual(r_b, p_b)
            self.assertEqual(l_a & r_a, 0)
            self.assertEqual(l_a | r_a, p_a)
            self.assertGreater(l_a, 0)
            self.assertGreater(r_a, 0)
        else:
            self.assertEqual(l_a, p_a)
            self.assertEqual(r_a, p_a)
            self.assertEqual(l_b & r_b, 0)
            self.assertEqual(l_b | r_b, p_b)
            self.assertGreater(l_b, 0)
            self.assertGreater(r_b, 0)

    def test_khrapchenko_passes_drift_and_leaf_fails_root(self) -> None:
        rep = stress_test_potential("khrapchenko_log2", phi_khrapchenko_log2, self.insts)
        self.assertFalse(rep["summary"]["a_root_height_passed"])
        self.assertTrue(rep["summary"]["b_worst_branch_drift_passed"])
        self.assertTrue(rep["summary"]["b_lse_subadditivity_passed"])
        self.assertTrue(rep["summary"]["c_mono_leaf_cap_passed"])

    def test_naive_indep_block_entropy_emits_valid_minimal_obstacle1_cx(self) -> None:
        rep = stress_test_potential("naive_indep", phi_naive_indep_block_entropy, self.insts[:1])
        self.assertFalse(rep["summary"]["b_worst_branch_drift_passed"])
        cx = rep["instances"][0]["b_split_drift"]["worst_branch_witness"]
        self.assertTrue(cx["failed"])
        self._verify_split_cx(self.insts[0], cx)
        self.assertGreater(cx["branch_drop"], 1.0)
        # Minimized to irreducible 2x1 or 1x2 atom!
        self.assertLessEqual(cx["parent_rect"]["a_size"] * cx["parent_rect"]["b_size"], 2)

    def test_log2_area_and_dv_hamming_fail_leaf_with_valid_mono_cx(self) -> None:
        for name, fn in [("log2_area", phi_log2_area), ("dv_hamming", phi_dv_hamming_tilted(1.0))]:
            rep = stress_test_potential(name, fn, self.insts[:1])
            self.assertTrue(rep["summary"]["b_worst_branch_drift_passed"])
            self.assertTrue(rep["summary"]["b_lse_subadditivity_passed"])
            self.assertFalse(rep["summary"]["c_mono_leaf_cap_passed"])
            w = rep["instances"][0]["c_mono_leaf_cap"]["worst_leaf_witness"]
            self.assertTrue(w["failed"])
            la = int(w["rect"]["a_mask"], 16)
            lb = int(w["rect"]["b_mask"], 16)
            mr = KWRectangle(self.insts[0].game, la, lb)
            self.assertTrue(mr.is_monochromatic())
            self.assertGreater(fn(mr, self.insts[0]), 0.0)

    def test_sc3_fiber_khrapchenko_separates_strong_from_standard(self) -> None:
        # Passes (b)lse and (c)leaf on KW(XOR_2) ⊛ KW(AND_2), fails (c)leaf on standard KW(XOR_2 ⋄ XOR_2)!
        strong_inst = [i for i in self.insts if i.name == "KW(XOR_2) ⊛ KW(AND_2)"]
        std_xor2 = [i for i in self.insts if i.name == "XOR_2 ⋄ XOR_2"]
        rep_strong = stress_test_potential("sc3_strong", phi_sc3_fiber_khrapchenko, strong_inst)
        self.assertTrue(rep_strong["summary"]["b_lse_subadditivity_passed"])
        self.assertTrue(rep_strong["summary"]["c_mono_leaf_cap_passed"])
        self.assertAlmostEqual(
            rep_strong["instances"][0]["a_root_height"]["phi_root"],
            math.log2(16.0 / 3.0),
            places=5,
        )

        rep_std = stress_test_potential("sc3_std", phi_sc3_fiber_khrapchenko, std_xor2)
        self.assertFalse(rep_std["summary"]["c_mono_leaf_cap_passed"])
        w = rep_std["instances"][0]["c_mono_leaf_cap"]["worst_leaf_witness"]
        mr = KWRectangle(std_xor2[0].game, int(w["rect"]["a_mask"], 16), int(w["rect"]["b_mask"], 16))
        self.assertTrue(mr.is_monochromatic())
        self.assertGreater(phi_sc3_fiber_khrapchenko(mr, std_xor2[0]), 0.0)

    def test_saved_frontier_atlas_json_exists_and_valid(self) -> None:
        atlas_path = HERE / "results" / "frontier_atlas.json"
        if not atlas_path.exists():
            self.skipTest("frontier_atlas.json not yet generated")
        data = json.loads(atlas_path.read_text(encoding="utf-8"))
        self.assertEqual(data.get("schema_version"), "krw_frontier_lab_v1")
        da = data["deficit_atlas"]
        hf = da["headline_findings"]
        self.assertGreaterEqual(hf["exact_zero_deficit_count"], 20)
        self.assertIn("OR_3 ⋄ NM4_Sk", hf["positive_depth_deficit_witnesses"])
        self.assertIn("Parity_3 ⋄ Parity_3", hf["sub_multiplicative_leaf_witnesses"])
        self.assertIn("Parity_3 ⋄ Parity_3", hf["standard_kw_protocols_violating_strong_comp"])
        self.assertEqual(len(data["potential_stress_battery"]), 6)


class TestPhase2TwoPhaseProbe(unittest.TestCase):
    def setUp(self) -> None:
        self.fns = standard_functions()

    def test_exact_kappa_prot_and_sc3_strong_bounds(self) -> None:
        k_and = exact_min_kappa_half(self.fns["AND_2"])
        self.assertAlmostEqual(k_and["kappa_prot_half_sq"], 1.0 + 2.0 * math.sqrt(2.0) / 3.0, places=5)
        k_maj = exact_min_kappa_half(self.fns["MAJ_3"])
        self.assertGreater(k_maj["kappa_prot_half_sq"], 4.14)
        # SC3 on XOR_2 ⊛ MAJ_3 strictly beats M_compat's 16!
        self.assertGreater(4.0 * k_maj["kappa_prot_half_sq"], 16.5)
        k_nae = exact_min_kappa_half(self.fns["NAE_3"])
        # SC3 on XOR_2 ⊛ NAE_3 gives >= 23 (almost double M_compat's 12!)
        self.assertGreater(4.0 * k_nae["kappa_prot_half_sq"], 22.9)
        k_p3 = exact_min_kappa_half(self.fns["Parity_3"])
        self.assertAlmostEqual(k_p3["kappa_prot_half_sq"], 9.0, places=5)

    def test_compat_spectral_oracle_and_parity9_unconditional_82(self) -> None:
        oracle_xm = CompatSpectralOracle(self.fns["XOR_2"], self.fns["MAJ_3"])
        self.assertAlmostEqual(oracle_xm.root_lb_exact, 16.0, places=5)
        self.assertAlmostEqual(oracle_xm.leaf_bound_on_words(oracle_xm.A, oracle_xm.B), 16.0, places=4)

        oracle_pa = CompatSpectralOracle(self.fns["Parity_3"], self.fns["AND_2"])
        self.assertAlmostEqual(oracle_pa.root_lb_exact, 18.0, places=5)
        self.assertAlmostEqual(oracle_pa.leaf_bound_on_words(oracle_pa.A, oracle_pa.B), 18.0, places=4)

        p9 = prove_parity9_one_step_peeling_82()
        self.assertEqual(p9["unconditional_1step_peeled_lb"], 82)
        self.assertEqual(p9["gcd_81_256"], 1)

    def test_two_phase_peeling_beats_single_phase_m_compat(self) -> None:
        # 1. XOR_2 ⋄ MAJ_3: two-phase peeling recovers 20 > 16!
        f, g = self.fns["XOR_2"], self.fns["MAJ_3"]
        comp = compose_functions(f, g)
        kw = make_kw_function_game(comp)
        f_form = solve_exact_demorgan_leaves(f, max_leaves=8)["formula"]
        g_form = solve_exact_demorgan_leaves(g, max_leaves=8)["formula"]
        proto = formula_to_kw_protocol(compose_formulas(f_form, g_form, g.n), kw)
        oracle = CompatSpectralOracle(f, g)
        peel = peel_protocol_two_phase(f, g, kw, proto, 5, oracle=oracle)
        self.assertEqual(peel["phase2_base_ceil_sum"], 16)
        self.assertEqual(peel["phase2_hybrid_exact_inner_sum"], 20)
        self.assertEqual(peel["full_support_locked_count"], 4)

        # 2. Parity_3 ⋄ Parity_3 88-leaf cross-block protocol: peels via deficiency to 84 > 81!
        p3 = self.fns["Parity_3"]
        p9_fn = compose_functions(p3, p3)
        p9_kw = make_kw_function_game(p9_fn)
        rebal_proto = formula_to_kw_protocol(build_optimal_parity_formula(list(range(9))), p9_kw)
        peel_p9 = peel_protocol_two_phase(p3, p3, p9_kw, rebal_proto, 10, oracle=None, deficiency_threshold=1.0)
        self.assertEqual(peel_p9["reason_counts"]["outer_locked"], 0)
        self.assertEqual(peel_p9["phase2_base_ceil_sum"], 84)
        self.assertGreater(peel_p9["phase2_base_ceil_sum"], 81)

    def test_inner_shrinkage_profile_and_hybrid_seam(self) -> None:
        rows = {r["function"]: r for r in measure_inner_shrinkage_profile()}
        self.assertAlmostEqual(rows["Parity_3"]["M1_blind_input_frac"], 0.0, places=5)
        self.assertAlmostEqual(rows["MAJ_3"]["M1_blind_input_frac"], 0.25, places=5)
        self.assertEqual(rows["IP_4 (XOR_2 ⋄ AND_2)"]["restricted_L_min_max"], [2, 6])

        seam = stress_test_hybrid_peeling_seam()
        self.assertTrue(seam["summary"]["a_root_height_passed"])
        self.assertTrue(seam["summary"]["c_mono_leaf_cap_passed"])
        self.assertFalse(seam["summary"]["b_worst_branch_drift_passed"])
        self.assertAlmostEqual(seam["worst_branch_witness"]["branch_drop"], 1.0 + math.log2(5.0 / 4.0), places=3)

    def test_locked_inner_requires_shared_side_block_witness_negative_control(self) -> None:
        # Verifier #34 SC2-style side-block correlated rectangle on XOR_2 ⋄ MAJ_3:
        # Block 0 is locked with full marginal support {3,5,6,7} x {0,1,2,4}, yet NO shared
        # side-block z_{-0} exists (so L_std(R_v) = 2 < 5 = L(MAJ_3)) => must NOT claim full_support_locked!
        f, g = self.fns["XOR_2"], self.fns["MAJ_3"]
        a_corr = [3 | (0 << 3), 5 | (0 << 3), 6 | (1 << 3), 7 | (1 << 3)]
        b_corr = [0 | (1 << 3), 1 | (1 << 3), 2 | (0 << 3), 4 | (0 << 3)]
        stats = _rect_outer_and_deficiency_stats(a_corr, b_corr, f, g)
        self.assertEqual(stats["locked_blocks"], [0])
        self.assertEqual(stats["full_support_locked_blocks"], [])
        # Contrast with genuine shared side-block witness z_{-0} = 000:
        a_good = [x | (0 << 3) for x in g.ones]
        b_good = [y | (0 << 3) for y in g.zeros]
        stats_good = _rect_outer_and_deficiency_stats(a_good, b_good, f, g)
        self.assertEqual(stats_good["full_support_locked_blocks"], [0])

    def test_saved_phase2_probe_json_exists_and_valid(self) -> None:
        p2_path = HERE / "results" / "phase2_probe.json"
        if not p2_path.exists():
            self.skipTest("phase2_probe.json not yet generated")
        data = json.loads(p2_path.read_text(encoding="utf-8"))
        self.assertEqual(data.get("schema_version"), "krw_phase2_probe_v1")
        self.assertEqual(len(data["phase2_leaf_bounds_table"]), 6)
        self.assertEqual(data["parity9_unconditional_1step_peeling"]["unconditional_1step_peeled_lb"], 82)


class TestPhase3SingleTrajectoryWalk(unittest.TestCase):
    def setUp(self) -> None:
        self.fns = standard_functions()

    def test_o5_shallow_leaf_maj3_traps_heavy_vs_nae3_dodges_cleanly(self) -> None:
        f_x2, g_m3, g_nae = self.fns["XOR_2"], self.fns["MAJ_3"], self.fns["NAE_3"]
        kw_xm, proto_xm = build_o5_shallow_leaf_protocol(f_x2, g_m3)
        w_hb = walk_protocol_trajectory(kw_xm, proto_xm, f_x2, g_m3, policy="heavy_branch", shallow_depth_cutoff=4)
        w_md = walk_protocol_trajectory(kw_xm, proto_xm, f_x2, g_m3, policy="min_deficiency", shallow_depth_cutoff=4)
        w_ds = walk_protocol_trajectory(kw_xm, proto_xm, f_x2, g_m3, policy="dodge_shallow", shallow_depth_cutoff=4)
        # rho_mono(MAJ_3) = 3/4 > 1/2: heavy_branch & min_deficiency hit R_sh at depth 4!
        self.assertEqual(w_hb["walk_leaf_depth"], 4)
        self.assertEqual(w_md["walk_leaf_depth"], 4)
        self.assertEqual(len(w_hb["dodged_shallow_leaves"]), 0)
        # Explicitly dodging R_sh reaches depth 5 but incurs > 1 bit (1.5850 bits) deficiency spike!
        self.assertEqual(w_ds["walk_leaf_depth"], 5)
        self.assertEqual(len(w_ds["dodged_shallow_leaves"]), 1)
        self.assertGreater(w_ds["max_single_step_def_jump"], 1.5)

        # Contrast with rho_mono(NAE_3) = 1/2: ALL 3 policies dodge R_sh at <= 1.0 bit/step and reach depth 5!
        kw_xn, proto_xn = build_o5_shallow_leaf_protocol(f_x2, g_nae)
        for pol in ("heavy_branch", "min_deficiency", "dodge_shallow"):
            w = walk_protocol_trajectory(kw_xn, proto_xn, f_x2, g_nae, policy=pol, shallow_depth_cutoff=4)
            self.assertEqual(w["walk_leaf_depth"], 5)
            self.assertEqual(len(w["dodged_shallow_leaves"]), 1)
            self.assertLessEqual(w["max_single_step_def_jump"], 1.0 + 1e-6)
            self.assertFalse(w["leaf_false_block_check"]["is_false_block_leaf"])

    def test_p3_meq_root_triggers_tc_jump_and_simultaneous_two_block_spike(self) -> None:
        f_x2, g_m3 = self.fns["XOR_2"], self.fns["MAJ_3"]
        kw, proto = build_p3_meq_root_protocol()
        w = walk_protocol_trajectory(kw, proto, f_x2, g_m3, policy="heavy_branch", shallow_depth_cutoff=4)
        self.assertEqual(w["first_tc_jump_step"], 0)
        self.assertGreater(w["steps"][0]["after"]["alice_tc_bits"], 1.6)
        self.assertEqual(w["first_simultaneous_multi_block_def_step"], 3)
        self.assertEqual(w["steps"][3]["blocks_spiked_this_step"], [0, 1])

    def test_parity9_88leaf_cross_block_false_block_leaf_and_saved_json(self) -> None:
        p3_path = HERE / "results" / "phase3_single_trajectory.json"
        if not p3_path.exists():
            self.skipTest("phase3_single_trajectory.json not yet generated")
        data = json.loads(p3_path.read_text(encoding="utf-8"))
        self.assertEqual(data.get("schema_version"), "krw_phase3_single_trajectory_v1")
        e5 = data["experiments"]["5_Parity3_Parity3_88leaf_cross_block"]["heavy_branch"]
        e6 = data["experiments"]["6_Parity3_Parity3_88leaf_P4_branch"]["heavy_branch"]
        self.assertEqual(e5["first_tc_jump_step"], 0)
        self.assertEqual(e5["walk_leaf_depth"], 8)
        self.assertEqual(e6["first_tc_jump_step"], 0)
        self.assertEqual(e6["walk_leaf_depth"], 6)
        self.assertTrue(e6["leaf_false_block_check"]["is_false_block_leaf"])
        self.assertGreater(e6["leaf_false_block_check"]["false_block_pair_frac"], 0.0)


if __name__ == "__main__":
    unittest.main()
