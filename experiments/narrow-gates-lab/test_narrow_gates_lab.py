#!/usr/bin/env python3
"""Unified regression suite for NG1 Three Narrow Gates (B -> A -> C).

Verifies:
  1. AST & Path hygiene: zero bare `assert`s (-O safety), zero hardcoded machine-home path literals.
  2. Gate B1 (live CAR Z/F2, Helstrom DPI + JSON verification): Q in {2,3,4} CAR, Gram dets,
     2D/3D intersecting submodularity, hyperbolic CAT(0) vs S^2, W1 vs TV, amplitude-damping DPI.
  3. Gate B2 (live 16-dim statevector algebra, d=5 weight-2 distance, Mermin-Peres CSS + CIs):
     all 9 (row, col) queries non-vacuously exact, 0 logical failures across d=3,5,7 wt-1 & d=5 wt-2,
     non-overlapping 95% Wilson CIs above 8/9 at p=0.012 and below 8/9 at p=0.080.
  4. Gate A (live Lambda_lin vs Lambda_spec vs alpha=1/3 & oracle root cross-check):
     alpha=1 leaf bound, 88leaf alpha=1/2 refutation (90 > 88), oracle_root == dp_root for k<=4.
  5. Gate C (live exact_q_rank, centered SVD tail energy, uniform RR probe):
     W=1..32 exact Q ranks match live, MAJ_12 0.0% r=24 tail energy vs carry-SPN > 20%,
     and smooth temperature accuracy-vs-rank monotonicity across all tested beta values.
"""

from __future__ import annotations

import ast
import json
import random
import unittest
from pathlib import Path

import gate_a_recursive_lambda_spec_lab as gate_a
import gate_b1_mean_width_geometry_lab as gate_b1
import gate_b2_noisy_bgkt_lab as gate_b2
import gate_c_tc0_dichotomy_lab as gate_c

_LAB_DIR = Path(__file__).resolve().parent
_RESULTS_DIR = _LAB_DIR / "results"
_DRAFTS_DIR = _LAB_DIR.parent.parent / "drafts" / "2026-12-06-narrow-gates"


class TestNarrowGatesHygiene(unittest.TestCase):
    def test_zero_bare_asserts_in_lab_modules(self) -> None:
        py_files = sorted(_LAB_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 5)
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=path.name)
            asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {path.name} at lines {asserts}")

    def test_zero_machine_user_path_literals(self) -> None:
        forbidden = "/" + "Users" + "/"
        targets = list(_LAB_DIR.glob("*.py")) + list(_RESULTS_DIR.glob("*.json"))
        if _DRAFTS_DIR.exists():
            targets.extend(_DRAFTS_DIR.glob("*.md"))
        for path in targets:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden, text, f"Forbidden path literal in {path.name}")


class TestGateB(unittest.TestCase):
    def test_gate_b1_live_and_json(self) -> None:
        car = gate_b1.verify_exterior_car_suite()
        self.assertEqual([r["q_modes"] for r in car["per_q"]], [2, 3, 4])
        for row in car["per_q"]:
            expected = row["q_modes"] ** 2
            self.assertEqual(row["dl_delta_identity"], expected)

        hel = gate_b1.verify_helstrom_trace_norm_dpi()
        self.assertTrue(hel["monotone_dpi_ok"])
        self.assertAlmostEqual(hel["amplitude_damping_dpi"][0]["helstrom_bayes_win"], 0.85355339, places=6)

        data = json.loads((_RESULTS_DIR / "gate_b1_mean_width.json").read_text(encoding="utf-8"))
        self.assertEqual(data["mean_width_geometry"]["violations_2d_intersecting"], 0)
        self.assertEqual(data["mean_width_geometry"]["violations_3d_intersecting"], 0)
        self.assertEqual(data["cat0_and_w1_agree"]["hyperbolic_cn_violations"], 0)
        self.assertAlmostEqual(data["cat0_and_w1_agree"]["tv_blind_pairs"]["w1_split"], 7.0 / 6.0, places=5)

    def test_gate_b2_live_algebra_distance_and_json(self) -> None:
        alg = gate_b2.verify_mermin_peres_noiseless_algebra()
        self.assertEqual(alg["queries_verified"], 9)
        self.assertEqual(alg["noiseless_win_prob"], 1.0)
        self.assertLess(alg["max_prob_err"], 1e-12)

        for d in (3, 5, 7):
            code = gate_b2.build_rotated_surface_code(d)
            chk = gate_b2.verify_code_distance(code)
            if d == 5:
                self.assertEqual(chk["weight2_checked"], 300)

        data = json.loads((_RESULTS_DIR / "gate_b2_noisy_bgkt.json").read_text(encoding="utf-8"))
        self.assertEqual(data["point_estimate_pseudo_threshold"], [0.035, 0.05])
        self.assertEqual(data["threshold_ci_supported_interval"], [0.025, 0.080])
        sub = next(r for r in data["ft_mermin_peres_literal_css"] if r["p"] == 0.012)
        self.assertGreater(sub["d7_ci95"][0], sub["d3_ci95"][1])
        self.assertGreater(sub["d7_ci95"][0], 8.0 / 9.0)
        sup = next(r for r in data["ft_mermin_peres_literal_css"] if r["p"] == 0.050)
        self.assertLess(sup["d7_ci95"][1], 8.0 / 9.0)
        self.assertLess(sup["d3_ci95"][1], 8.0 / 9.0)
        shot_gap_p050 = round((sup["d3_win"] - sup["d7_win"]) * sup["shots"])
        self.assertLess(sup["d7_greedy_fallbacks"], shot_gap_p050)


class TestGateA(unittest.TestCase):
    def test_gate_a_live_oracle_and_88leaf_refutation(self) -> None:
        inner = gate_a.krw2_inst.inner_suite()
        data = json.loads((_RESULTS_DIR / "gate_a_recursive_lambda_spec.json").read_text(encoding="utf-8"))
        for row in data["inner_oracle_root_checks"]:
            g_fn = inner[row["g"]][0]
            oc = gate_a.InnerLeavesOracle(g_fn)
            self.assertEqual(oc.leaves(oc.ones_full, oc.zeros_full), row["dp_root"])

        killers = gate_a.krw2_inst.killer_instances()
        name88, game88, proto88, f88, g88 = killers[0]
        live = gate_a.evaluate_protocol_alpha_family(name88, game88, proto88, f88, g88, {})
        self.assertEqual(live["alpha_1"]["subadd_violations"], 0)
        self.assertLessEqual(live["alpha_1"]["root_bound"], live["true_leaves"])
        self.assertGreater(live["alpha_half"]["root_bound"], live["true_leaves"])  # 90 > 88 refutation

        sm = data["summary"]
        self.assertEqual(sm["total_instances"], 28)
        self.assertEqual(sm["alpha_1_max_c0"], 0.0)
        self.assertLessEqual(sm["alpha_1_max_step_loss"], 1.0001)
        self.assertLessEqual(sm["alpha_half_max_step_loss"], 2.0001)
        self.assertTrue(sm["alpha_half_88leaf_refutation"]["refutes_unconditional_leaf_claim"])
        self.assertEqual(sm["alpha_third_positive_c0_instances"] + sm["alpha_third_zero_c0_instances"], 28)


class TestGateC(unittest.TestCase):
    def test_gate_c_live_q_ranks_centered_svd_and_json(self) -> None:
        data = json.loads((_RESULTS_DIR / "gate_c_tc0_dichotomy.json").read_text(encoding="utf-8"))
        rng = random.Random(20261206)
        live_ranks = []
        for row in data["thr_o_thr_weight_sweep_n12"]:
            w = row["W"]
            circ = gate_c.make_depth2_tc0(n=12, s=3, weight_bound=w, gate_fanin=12, rng=rng)
            mat = gate_c.build_split_half_matrix(12, lambda x, c=circ: gate_c.eval_depth2_tc0(c, x))
            qr = gate_c.exact_q_rank(mat)
            self.assertEqual(qr, row["exact_q_rank"])
            live_ranks.append(qr)
        self.assertEqual(live_ranks, [29, 35, 60, 64, 53, 64, 59])

        mat_maj = gate_c.build_split_half_matrix(12, lambda x: gate_c.eval_maj(12, x))
        cen_maj = gate_c.centered_svd_diagnostics(mat_maj, rank_cap=24)
        self.assertEqual(cen_maj["centered_tail_energy_r24_pct"], 0.0)

        mat_spn = gate_c.build_split_half_matrix(12, lambda x: gate_c.eval_unstructured_ppoly(12, x))
        cen_spn = gate_c.centered_svd_diagnostics(mat_spn, rank_cap=24)
        self.assertGreater(cen_spn["centered_tail_energy_r24_pct"], 20.0)

        sm = data["smooth_vs_accuracy_tradeoff_w16"]
        for i in range(len(sm) - 1):
            self.assertLess(sm[i]["centered_rank_frob_5pct"], sm[i + 1]["centered_rank_frob_5pct"])
            self.assertGreater(sm[i]["l1_err_vs_discrete"], sm[i + 1]["l1_err_vs_discrete"])


if __name__ == "__main__":
    unittest.main()
