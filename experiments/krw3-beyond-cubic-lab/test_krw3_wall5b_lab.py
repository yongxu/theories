#!/usr/bin/env python3
"""Independent unittest suite for KRW3 Wall 5B Lab (`python3 -B -O -W error` safe).

Zero bare `assert`s; uses unittest assertions and explicit `require()`.
Does NOT mutate `results/krw3_wall5b_report.json`: compares live `write_json=False`
recomputation byte-for-byte against the frozen committed JSON and independently recomputes
headline mathematical witnesses from first principles.
"""

from __future__ import annotations

import json
import math
import sys
import unittest
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_EXPS = _HERE.parent
sys.path.insert(0, str(_HERE))
sys.path.insert(0, str(_EXPS / "krw-frontier-lab"))
sys.path.insert(0, str(_EXPS / "krw2-o1st-lab"))
sys.path.insert(0, str(_EXPS / "narrow-gates-lab"))

import krw3_wall5b_lab as lab  # noqa: E402
from kw_solver import (  # noqa: E402
    compose_functions,
    formula_to_kw_protocol,
    make_function,
    make_kw_function_game,
    solve_exact_demorgan_leaves,
)
from deficit_atlas import build_optimal_parity_formula  # noqa: E402
from pb_trajectory import CompCtx, children  # noqa: E402
import instances as krw2_inst  # noqa: E402
from gate_a_recursive_lambda_spec_lab import (  # noqa: E402
    InnerLeavesOracle,
    build_edge_weight_matrix,
    build_outer_index,
    spectral_norm,
)


def _sv_2x2(mat: list[list[float]]) -> tuple[float, float]:
    """Closed-form singular values of a 2x2 real matrix via eigenvalues of M^T M."""
    g00 = mat[0][0] ** 2 + mat[1][0] ** 2
    g11 = mat[0][1] ** 2 + mat[1][1] ** 2
    g01 = mat[0][0] * mat[0][1] + mat[1][0] * mat[1][1]
    tr = g00 + g11
    disc = math.sqrt(max(0.0, (g00 - g11) ** 2 + 4.0 * g01 * g01))
    s1 = math.sqrt(max(0.0, 0.5 * (tr + disc)))
    s2 = math.sqrt(max(0.0, 0.5 * (tr - disc)))
    return s1, s2


class TestKRW3Wall5B(unittest.TestCase):
    live_report: dict
    frozen_report: dict
    frozen_raw: str

    @classmethod
    def setUpClass(cls) -> None:
        out_path = _HERE / "results" / "krw3_wall5b_report.json"
        if not out_path.is_file():
            raise RuntimeError(f"Missing frozen report JSON: {out_path}")
        cls.frozen_raw = out_path.read_text(encoding="utf-8")
        cls.frozen_report = json.loads(cls.frozen_raw)
        # Recompute live in memory WITHOUT mutating committed JSON
        cls.live_report = lab.run_krw3_wall5b_lab(write_json=False)

    def test_01_deterministic_match_against_frozen_json_and_hygiene(self) -> None:
        self.assertEqual(self.live_report, self.frozen_report)
        self.assertNotIn("/" + "Users/", self.frozen_raw)
        self.assertEqual(self.frozen_report["workstream"], "KRW3")
        self.assertEqual(
            self.frozen_report["summary"]["exit_gate_outcome"],
            "OUTCOME_B_SHARP_OBSTRUCTION_WALL_5B",
        )

    def test_02_independent_recomputation_of_headline_witnesses(self) -> None:
        # 1. Exact 2x2 closed-form Gram eigenvalues: ||W0||_2^2 + ||W1||_2^2 = 20 + 10*sqrt(3) < 40
        s10, s5 = math.sqrt(10.0), math.sqrt(5.0)
        s_r, _ = _sv_2x2([[s10, s10], [s10, s10]])
        s_0, _ = _sv_2x2([[s5, s10], [0.0, s5]])
        s_1, _ = _sv_2x2([[s5, 0.0], [s10, s5]])
        self.assertAlmostEqual(s_r ** 2, 40.0, places=10)
        self.assertAlmostEqual(s_0 ** 2 + s_1 ** 2, 20.0 + 10.0 * math.sqrt(3.0), places=10)
        self.assertLess(s_0 ** 2 + s_1 ** 2, s_r ** 2 - 2.67)

        # 2. Single-row counterexample verifying anisotropy alone does not force an S1 violation:
        # W_R = [sqrt(2), sqrt(2)], W_0 = [1, sqrt(2)], W_1 = [1, 0] -> 3 + 1 == 4
        r_row = (math.sqrt(2.0) ** 2 + math.sqrt(2.0) ** 2)
        c0_row = (1.0 ** 2 + math.sqrt(2.0) ** 2)
        c1_row = (1.0 ** 2 + 0.0 ** 2)
        self.assertAlmostEqual(c0_row + c1_row, r_row, places=12)

        # 3. Nuclear norm non-monotonicity witness (justifying W5B-1 scope restriction):
        # U = [[1, 1], [0, 1]] <= J_2 entrywise, yet ||U||_* = sqrt(5) > 2 = ||J_2||_*
        u1, u2 = _sv_2x2([[1.0, 1.0], [0.0, 1.0]])
        j1, j2 = _sv_2x2([[1.0, 1.0], [1.0, 1.0]])
        self.assertAlmostEqual(u1 + u2, math.sqrt(5.0), places=10)
        self.assertAlmostEqual(j1 + j2, 2.0, places=10)
        self.assertGreater(u1 + u2, j1 + j2 + 0.23)

        # 4. Independent recomputation of 88leaf_P5xP4 root bound (90.0 > 88)
        p3 = make_function("Parity_3", 3, lambda x: bin(x).count("1") & 1)
        p9_fn = compose_functions(p3, p3)
        g9 = make_kw_function_game(p9_fn)
        p9_88 = build_optimal_parity_formula(list(range(9)))
        proto88 = formula_to_kw_protocol(p9_88, g9)
        self.assertEqual(proto88.leaves(), 88)
        ctx9 = CompCtx(g9, p3, p3)
        o9, z9 = build_outer_index(ctx9)
        orc3 = InnerLeavesOracle(p3)
        w9 = build_edge_weight_matrix(ctx9, orc3, o9, z9, g9.full_a_mask, g9.full_b_mask)
        w9_half = [[math.sqrt(v) for v in row] for row in w9]
        self.assertAlmostEqual(spectral_norm(w9_half) ** 2, 90.0, places=8)

        # 5. Independent recomputation of leaf-optimal 3L Parity_8 cross-block depth-1 violation (46.627417 > 16 + 16)
        p2 = make_function("Parity_2", 2, lambda x: bin(x).count("1") & 1)
        p4_out = compose_functions(p2, p2, name="Parity_2<>Parity_2")
        p8_fn = compose_functions(p4_out, p2, name="Parity_2<>Parity_2<>Parity_2")
        g8 = make_kw_function_game(p8_fn)
        cb64 = krw2_inst.f_xor(
            build_optimal_parity_formula([0, 1, 2, 4]),
            build_optimal_parity_formula([3, 5, 6, 7]),
        )
        proto64 = formula_to_kw_protocol(cb64, g8)
        self.assertEqual(proto64.leaves(), 64)
        ctx8 = CompCtx(g8, p4_out, p2)
        o8, z8 = build_outer_index(ctx8)
        orc2 = InnerLeavesOracle(p2)
        # Depth-1 left child of root
        d1_node, d1_am, d1_bm = children(proto64, g8.full_a_mask, g8.full_b_mask)[0]
        d2_ch = children(d1_node, d1_am, d1_bm)
        wp = [[math.sqrt(v) for v in row] for row in build_edge_weight_matrix(ctx8, orc2, o8, z8, d1_am, d1_bm)]
        wc0 = [[math.sqrt(v) for v in row] for row in build_edge_weight_matrix(ctx8, orc2, o8, z8, d2_ch[0][1], d2_ch[0][2])]
        wc1 = [[math.sqrt(v) for v in row] for row in build_edge_weight_matrix(ctx8, orc2, o8, z8, d2_ch[1][1], d2_ch[1][2])]
        vp, v0, v1 = spectral_norm(wp) ** 2, spectral_norm(wc0) ** 2, spectral_norm(wc1) ** 2
        self.assertAlmostEqual(vp, 46.627417, places=5)
        self.assertAlmostEqual(v0, 16.0, places=5)
        self.assertAlmostEqual(v1, 16.0, places=5)
        self.assertGreater(vp - (v0 + v1), 14.6)

        # 6. Independent exact DP certification of Mod3_4: no formula with <= 15 leaves, exact L == 16
        mod3_4 = make_function("Mod3_4", 4, lambda x: 1 if (bin(x).count("1") % 3 == 0) else 0)
        res15 = solve_exact_demorgan_leaves(mod3_4, max_leaves=15)
        self.assertIsNone(res15.get("formula"))
        res16 = solve_exact_demorgan_leaves(mod3_4, max_leaves=16)
        self.assertIsNotNone(res16.get("formula"))
        self.assertEqual(res16["formula"].leaves(), 16)

    def test_03_w5b1_and_w5b2_protocol_zoo(self) -> None:
        summ = self.live_report["summary"]
        self.assertEqual(summ["total_protocols_audited"], 22)
        self.assertEqual(summ["alpha_1_total_violations"], 0)
        self.assertLessEqual(summ["alpha_1_max_ratio_to_m_Lg"], 1.0 + 1e-6)
        self.assertEqual(summ["alpha_half_subadd_violation_instances_count"], 11)
        self.assertEqual(summ["alpha_third_subadd_violation_instances_count"], 22)
        self.assertEqual(summ["alpha_half_88leaf_root_vs_leaves"], [90.0, 88])
        self.assertEqual(summ["alpha_half_3L_optimal_64leaf_crossblock_violations"], 18)

        for row in self.live_report["suite1_protocol_zoo"]:
            self.assertEqual(row["alpha_1"]["leaf_subadd_violations"], 0, row["instance"])
            self.assertLessEqual(row["alpha_1"]["root_val"], row["true_leaves"] + 1e-6, row["instance"])
            self.assertLessEqual(row["alpha_1"]["root_val"], row["m_times_Lg"] + 1e-6, row["instance"])
            self.assertLessEqual(row["alpha_half"]["root_val"], row["m_sq_times_Lg"] + 1e-6, row["instance"])

    def test_04_w5b3_adv_q_suite(self) -> None:
        fns = self.live_report["suite3_adv_q_family"]["functions"]
        self.assertEqual(len(fns), 5)
        for entry in fns:
            rt = entry["riesz_thorin_mixed_p2"]
            self.assertLessEqual(rt["h1_lhs_norm_4_pow4"], rt["h1_rhs_n2_l2_pow4"] + 1e-8)
            self.assertLessEqual(rt["dense_lhs_norm_4_pow4"], rt["dense_rhs_n2_l2_pow4"] + 1e-8)
            adv2_hi = entry["adv2_sq_bracket"][1]
            for q_key, q_data in entry["by_q"].items():
                self.assertEqual(q_data["subadd_sanity_violations"], 0, f"{entry['function']} {q_key}")
                self.assertLessEqual(q_data["best_found_adv_q_linear_lb"], math.sqrt(adv2_hi) + 1e-4)
                self.assertLessEqual(q_data["best_found_adv_q_pow_q_lb"], entry["exact_L"] + 1e-4)

    def test_05_w5b4_geometric_capacity_obstruction(self) -> None:
        geom = self.live_report["suite4_geometric_capacity_obstruction"]
        self.assertAlmostEqual(
            geom["exact_3d_unanchored_segment_superadd"]["W_union"],
            math.sqrt(3.0) / 2.0,
            places=6,
        )
        self.assertEqual(geom["exact_3d_unanchored_segment_superadd"]["W_sum"], 0.0)
        ex23 = geom["exact_2d_3d_literal_halfcube_collapse"]
        self.assertAlmostEqual(ex23["2d_square_over_edge"], 2.0, places=6)
        self.assertLess(ex23["2d_square_over_anchored_edge"], 2.0)
        self.assertAlmostEqual(ex23["3d_cube_over_face"], 1.5, places=6)
        self.assertLessEqual(ex23["3d_cube_over_anchored_face"], 1.5 + 1e-9)

        for audit in geom["protocol_tree_audits_on_f1"]:
            self.assertGreater(audit["unanchored_subadd_violations"], 0, audit["function"])
            self.assertEqual(audit["anchored_subadd_violations"], 0, audit["function"])
            self.assertLessEqual(audit["anchored_root_over_max_lit_on_f1"], 2.0 * audit["m"])

        for row in geom["hypercube_dimension_sweep_quad"]:
            self.assertLessEqual(row["anchored_ratio_quad"], row["exact_upper_m_over_m_minus_1"] + 1e-9)

        for chk in geom["w1_agree_leaf_nonvanishing"]:
            self.assertGreaterEqual(chk["min_leaf_hamming_w1_lower_bound"], 1.0 - 1e-12)

    def test_06_w5b5_arity_and_3cycle_holonomy(self) -> None:
        a5 = self.live_report["suite5_arity_and_ogp1_holonomy"]
        for row in a5["straddling_sector_law_ordered_tuples"]:
            self.assertGreater(row["bob_active_size"], 1, f"Degenerate Bob size on {row['function']}")
            by_a = row["by_arity"]
            self.assertEqual(by_a["s1_t1_r2"]["ordered_straddling_lost"], 0)
            self.assertEqual(by_a["s1_t1_r2"]["cross_sectors_2s_minus_2"], 0)
            self.assertGreater(by_a["s2_t1_r3"]["ordered_straddling_lost"], 0)
            self.assertEqual(by_a["s2_t1_r3"]["cross_sectors_2s_minus_2"], 2)
            self.assertGreater(by_a["s3_t1_r4"]["ordered_straddling_lost"], 0)
            self.assertEqual(by_a["s3_t1_r4"]["cross_sectors_2s_minus_2"], 6)

        ogp = a5["parity_3cycle_holonomy_witness"]
        self.assertEqual(ogp["singleton_subsets_glued"], 3)
        self.assertEqual(ogp["pair_subsets_glued"], 3)
        self.assertFalse(ogp["full_3cycle_glues"])
        self.assertEqual(ogp["max_contexts_met_over_8_assignments"], 2)
        self.assertEqual(ogp["minimum_contradiction_size"], 3)

        for row in a5["literal_uncoverable_3body_census_unordered"]:
            self.assertEqual(row["two_body_uncoverable"], 0)
            self.assertGreater(row["three_body_literal_uncoverable"], 0)


if __name__ == "__main__":
    unittest.main()
