#!/usr/bin/env python3
"""Independent unittest suite for KRW4 Wall 5C Lab (`python3 -B -O -W error` safe).

Zero bare `assert`s; uses unittest assertions only.
Does NOT mutate `results/krw4_arity3_report.json`: compares live `write_json=False`
recomputation byte-for-byte against the frozen committed JSON, independently recomputes
headline mathematical witnesses from first principles, and enforces hygiene invariants.
"""

from __future__ import annotations

import ast
import json
import math
import sys
import unittest
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_REPO = _HERE.parent.parent
_EXPS = _HERE.parent
sys.path.insert(0, str(_HERE))
sys.path.insert(0, str(_EXPS / "krw-frontier-lab"))
sys.path.insert(0, str(_EXPS / "krw2-o1st-lab"))
sys.path.insert(0, str(_EXPS / "narrow-gates-lab"))
sys.path.insert(0, str(_EXPS / "krw3-beyond-cubic-lab"))

import krw4_arity3_lab as lab  # noqa: E402
from kw_solver import (  # noqa: E402
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_function,
    make_kw_function_game,
)
from deficit_atlas import build_optimal_parity_formula  # noqa: E402
from pb_trajectory import CompCtx, children  # noqa: E402
import instances as krw2_inst  # noqa: E402
from gate_a_recursive_lambda_spec_lab import (  # noqa: E402
    InnerLeavesOracle,
    build_edge_weight_matrix,
    build_outer_index,
    eval_lambda_alpha,
)


class TestKRW4Wall5C(unittest.TestCase):
    live_report: dict
    frozen_report: dict
    frozen_raw: str

    @classmethod
    def setUpClass(cls) -> None:
        out_path = _HERE / "results" / "krw4_arity3_report.json"
        if not out_path.is_file():
            raise RuntimeError(f"Missing frozen report JSON: {out_path}")
        cls.frozen_raw = out_path.read_text(encoding="utf-8")
        cls.frozen_report = json.loads(cls.frozen_raw)
        cls.live_report = lab.run_krw4_arity3_lab(write_json=False)

    def test_01_deterministic_frozen_json_and_hygiene(self) -> None:
        self.assertEqual(self.live_report, self.frozen_report)
        self.assertEqual(self.frozen_report["workstream"], "KRW4")
        self.assertEqual(
            self.frozen_report["summary"]["exit_gate_outcome"],
            "OUTCOME_B_SHARP_OBSTRUCTION_WALL_5C",
        )

        # AST check: ZERO bare `assert` statements in krw4_arity3_lab.py
        lab_src = (_HERE / "krw4_arity3_lab.py").read_text(encoding="utf-8")
        tree = ast.parse(lab_src)
        asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(asserts), 0, "Bare `assert` statements found in krw4_arity3_lab.py")

        # Machine-home path literal guard across owned artifacts
        forbidden_home = "/" + "Users/"
        self.assertNotIn(forbidden_home, lab_src)
        self.assertNotIn(forbidden_home, self.frozen_raw)
        test_src = Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(forbidden_home, test_src)

        draft_path = _REPO / "drafts" / "2026-12-06-krw4-arity3" / "wall-5c-arity3-hypergraph-and-nuclear-barriers.md"
        if draft_path.is_file():
            draft_txt = draft_path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, draft_txt)
            self.assertNotIn("_process/board/rows/", draft_txt)

    def test_02_suite1_arity3_hypergraph_and_psd_collapse(self) -> None:
        s1 = self.live_report["suite1_arity3_and_hypergraph_obstruction"]
        self.assertEqual(len(s1["hollow_3uniform_s1_refutations"]), 5)
        for row in s1["hollow_3uniform_s1_refutations"]:
            self.assertEqual(row["literal_overlap_mask"], 0)
            self.assertAlmostEqual(row["parent_injective_norm"], 1.0, places=6)
            self.assertEqual(row["children_sum_on_alice_split"], 0.0)

        # Independent check of local diagonal-dominance tight matrices
        ns_s1, _ = lab.sv_2x2_exact([[1.0, 1.5], [0.0, 1.0]])
        ss_s1, _ = lab.sv_2x2_exact([[1.0, math.sqrt(3.0)], [math.sqrt(3.0), -1.0]])
        self.assertAlmostEqual(ns_s1, 2.0, places=10)
        self.assertAlmostEqual(ss_s1, 2.0, places=10)

        # 4x4 non-PSD hereditary-(S1) boundary certificate
        b4 = s1["nonpsd_4x4_hereditary_s1_boundary"]
        self.assertLess(b4["eigenvalues"][0], -0.05)
        self.assertTrue(b4["passes_exhaustive_hereditary_s1"])
        self.assertTrue(lab.verify_hereditary_s1_matrix(b4["matrix"]))

        # PSD-slice 3-tensors: 0 violations and <= N^2 collapse
        for row in s1["psd_slice_3tensor_audits"]:
            for key in ("signed_rank3_psd", "hamming1_rank1_psd"):
                sub = row[key]
                self.assertEqual(sub["s1_violations"], 0, f"{row['function']} {key}")
                self.assertLessEqual(sub["root_sigma"], sub["walsh_pinch_upper"] + 1e-5)
                self.assertLessEqual(sub["root_sigma"], sub["n_sq_upper"] + 1e-5)

        # Higher arity s >= 3 fails (S1); monochromatic rectangle cover <= 2m * L(g)
        ha = {r["s"]: r for r in s1["higher_arity_all_ones_s1_failure"]}
        self.assertFalse(ha[2]["violates_s1"])
        for s in (3, 4, 5):
            self.assertTrue(ha[s]["violates_s1"])
            self.assertAlmostEqual(ha[s]["loss_ratio_2_pow_s_half_minus_1"], 2.0 ** (s / 2.0 - 1.0), places=5)
        for cov in s1["monochromatic_rectangle_cover_ceiling"]:
            self.assertTrue(cov["all_pairs_covered"])
            self.assertLessEqual(cov["verified_monochromatic_cover_size"], cov["two_m_times_Lg_cap"])
            self.assertLess(cov["verified_monochromatic_cover_size"], cov["true_optimal_partition_leaves"])

    def test_03_suite2_projective_3tensor_pauli_certificate(self) -> None:
        s2 = self.live_report["suite2_projective_3tensor_obstruction"]
        pauli = s2["pauli_dual_exact_certificate"]
        self.assertAlmostEqual(pauli["exact_T_H_projective_norm"], 3.0, places=8)
        self.assertAlmostEqual(pauli["alice_children_sum_1_plus_sqrt2"], 1.0 + math.sqrt(2.0), places=7)
        self.assertAlmostEqual(pauli["exact_excess_2_minus_sqrt2"], 2.0 - math.sqrt(2.0), places=7)
        self.assertLess(pauli["dual_pauli_tensor_max_grid_dev_from_1"], 1e-12)

        # Independent analytic check of Pauli identity cos^2(t+p) + sin^2(t+p) = 1
        for th, ph in ((0.17, 0.83), (1.1, 2.3), (0.0, math.pi / 4.0)):
            v0 = math.cos(th) * math.cos(ph) - math.sin(th) * math.sin(ph)
            v1 = math.cos(th) * math.sin(ph) + math.sin(th) * math.cos(ph)
            self.assertAlmostEqual(v0 * v0 + v1 * v1, 1.0, places=13)

        # Forced PSD star witness
        star = s2["forced_psd_slice_star_witness"]
        self.assertAlmostEqual(star["nuclear_norm"], 1.0 + 2.0 * math.sqrt(2.0), places=7)
        self.assertEqual(star["trace_singleton_sum"], 3.0)

        # All 5 benchmarks contain induced [[1, 1], [0, 1]] in M_f
        self.assertEqual(len(s2["induced_submatrix_refutations"]), 5)
        for row in s2["induced_submatrix_refutations"]:
            self.assertEqual(row["induced_M_f_submatrix"], [[1, 1], [0, 1]])

    def test_04_suite3_alpha_phase_diagram_closed(self) -> None:
        s3 = self.live_report["suite3_alpha_phase_diagram"]
        self.assertEqual(s3["critical_phase_boundary_alpha"], 1.0)
        self.assertEqual(self.live_report["summary"]["alpha_ge_1_total_violations"], 0)

        # Independent closed-form verification on leaf-optimal 64-leaf 3L crossblock protocol
        p2 = make_function("Parity_2", 2, lambda x: bin(x).count("1") & 1)
        p4_out = compose_functions(p2, p2, name="Parity_2<>Parity_2")
        p8 = compose_functions(p4_out, p2, name="Parity_2<>Parity_2<>Parity_2")
        g8 = make_kw_function_game(p8)
        cb64 = krw2_inst.f_xor(
            build_optimal_parity_formula([0, 1, 2, 4]),
            build_optimal_parity_formula([3, 5, 6, 7]),
        )
        proto64 = formula_to_kw_protocol(cb64, g8)
        ctx8 = CompCtx(g8, p4_out, p2)
        o8, z8 = build_outer_index(ctx8)
        orc2 = InnerLeavesOracle(p2)
        d1 = children(proto64, g8.full_a_mask, g8.full_b_mask)[0]
        d2 = children(d1[0], d1[1], d1[2])
        wp = build_edge_weight_matrix(ctx8, orc2, o8, z8, d1[1], d1[2])
        w0 = build_edge_weight_matrix(ctx8, orc2, o8, z8, d2[0][1], d2[0][2])
        w1 = build_edge_weight_matrix(ctx8, orc2, o8, z8, d2[1][1], d2[1][2])
        for a in (0.5, 0.75, 0.9, 0.99, 0.999):
            vp = eval_lambda_alpha(wp, a)[0]
            v0 = eval_lambda_alpha(w0, a)[0]
            v1 = eval_lambda_alpha(w1, a)[0]
            self.assertGreater(vp, v0 + v1)
            self.assertAlmostEqual((vp ** a) - ((v0 + v1) ** a), (2.0 - (2.0 ** a)) * (4.0 ** a), places=8)
        for a in (1.0, 1.5, 2.0):
            vp = eval_lambda_alpha(wp, a)[0]
            v0 = eval_lambda_alpha(w0, a)[0]
            v1 = eval_lambda_alpha(w1, a)[0]
            self.assertLessEqual(vp, v0 + v1 + 1e-8)

    def test_05_suite4_walsh_prefix_pinching_signed_dense(self) -> None:
        s4 = self.live_report["suite4_walsh_prefix_pinching_collapse"]
        self.assertEqual(len(s4["signed_dense_pinching_audits"]), 5)
        for row in s4["signed_dense_pinching_audits"]:
            self.assertLess(row["walsh_reconstruction_max_abs_err"], 1e-13)
            for k_name, nd in row["by_norm"].items():
                self.assertLessEqual(nd["root_norm"], nd["sum_pinched"] + 1e-6, f"{row['function']} {k_name}")
                self.assertLessEqual(nd["sum_pinched"], nd["sum_literals"] + 1e-6, f"{row['function']} {k_name}")
                self.assertLessEqual(nd["ratio_root_over_max_lit"], nd["proved_factor_cap"] + 1e-6)
        rk = s4["nonconvex_rank_pinching_counterexample"]
        self.assertEqual(rk["rank_before"], 1)
        self.assertEqual(rk["rank_after"], 2)

    def test_06_suite5_nuclear_schatten_s1_s2_refutations(self) -> None:
        s5 = self.live_report["suite5_nuclear_schatten_s1_s2_refutation"]
        # Independent recomputation of valid 4-bit KW nuclear and rank-norm violations
        p2 = make_function("Parity_2", 2, lambda x: bin(x).count("1") & 1)
        p2_fm = build_optimal_parity_formula([0, 1])
        p4 = compose_functions(p2, p2, name="Parity_2<>Parity_2")
        g4 = make_kw_function_game(p4)
        can4 = compose_formulas(p2_fm, p2_fm, 2)
        ctx4 = CompCtx(g4, p2, p2)
        o4, z4 = build_outer_index(ctx4)
        orc2 = InnerLeavesOracle(p2)

        nuc = s5["kw_protocol_nuclear_s1_refutation"]
        proto_nuc = lab._embed_alice_split_protocol(g4, can4, 0b11101011, 0b00101011, 0b10001001)
        self.assertTrue(g4.verify_protocol(proto_nuc)["valid"])
        self.assertEqual(proto_nuc.leaves(), nuc["valid_protocol_leaves"])
        wp = build_edge_weight_matrix(ctx4, orc2, o4, z4, 0b11101011, 0b00101011)
        w0 = build_edge_weight_matrix(ctx4, orc2, o4, z4, 0b10001001, 0b00101011)
        w1 = build_edge_weight_matrix(ctx4, orc2, o4, z4, 0b01100010, 0b00101011)
        self.assertAlmostEqual(sum(lab.sv_2x2_exact(wp)), 3.0 * math.sqrt(5.0), places=10)
        self.assertAlmostEqual(sum(lab.sv_2x2_exact(w0)) + sum(lab.sv_2x2_exact(w1)), 2.0 * math.sqrt(10.0), places=10)
        self.assertGreater(sum(lab.sv_2x2_exact(wp)), sum(lab.sv_2x2_exact(w0)) + sum(lab.sv_2x2_exact(w1)) + 0.38)

        rn = s5["kw_protocol_rank_normalized_s1_refutation"]
        proto_rn = lab._embed_alice_split_protocol(g4, can4, 0b11010111, 0b11010010, 0b01000100)
        self.assertTrue(g4.verify_protocol(proto_rn)["valid"])
        self.assertAlmostEqual(rn["parent_rn"], 5.0, places=8)
        self.assertAlmostEqual(rn["child0_rn"] + rn["child1_rn_3_over_sqrt2"], 2.0 + 3.0 / math.sqrt(2.0), places=7)
        add_w = rn["exact_integer_additive_witness"]
        self.assertAlmostEqual(add_w["parent_rn"], 8.0, places=8)
        self.assertAlmostEqual(add_w["children_sum_5sqrt2"], 5.0 * math.sqrt(2.0), places=7)

        # Universal Schatten S_p witnesses
        self.assertEqual(len(s5["universal_schatten_sp_family"]), 6)
        for row in s5["universal_schatten_sp_family"]:
            self.assertGreater(row["nonmonotone_U_norm"], row["nonmonotone_J_norm"])
            self.assertGreater(row["s1_parent_2Jn_minus_In"], row["s1_children_2_times_Jn"])

        # S2 leaf-matching explosion & worst-leaf normalization <= 2m*L(g)
        for row in s5["s2_leaf_matching_explosion_audit"]:
            self.assertLessEqual(row["normalized_by_worst_leaf"], row["two_m_times_Lg"] + 1e-6)


if __name__ == "__main__":
    unittest.main()
