#!/usr/bin/env python3
"""Unit tests for the SLB4 Non-Homogeneous & Large-Step Edge of Stability Lab.

Safe under `python3 -B -O -W error` (no bare assert statements in run_lab.py).
"""
from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_lab as lab  # noqa: E402


class HygieneAndGateTests(unittest.TestCase):
    def test_no_bare_assert_in_run_lab(self) -> None:
        source = (HERE / "run_lab.py").read_text(encoding="utf-8")
        tree = ast.parse(source, filename="run_lab.py")
        bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(bare_asserts, [], f"Bare assert found in run_lab.py at lines {bare_asserts}")

    def test_require_raises_under_optimize(self) -> None:
        with self.assertRaises(RuntimeError):
            lab.require(False, "expected failure")

    def test_no_hardcoded_local_user_paths(self) -> None:
        forbidden = chr(47) + "Users" + chr(47)
        for fname in ("PREREGISTRATION.md", "README.md", "run_lab.py", "test_slb4_eos_lab.py", "RESULTS.json"):
            text = (HERE / fname).read_text(encoding="utf-8")
            self.assertNotIn(forbidden, text, f"Forbidden local path prefix in {fname}")


class NumericalCalculusAndEigensolverTests(unittest.TestCase):
    def test_mlp_grad_hessian_and_hellmann_feynman_match_finite_diff(self) -> None:
        width = 4
        xs, ys = lab.make_mlp_dataset(n_samples=6, seed=12345, multi_freq=False)
        params = lab.init_biased_tanh_mlp(width=width, seed=54321, scale=0.35)
        d = len(params)
        loss, grad, hess = lab.mlp_loss_grad_hessian(params, width, xs, ys)
        loss_only, grad_only = lab.mlp_loss_and_grad(params, width, xs, ys)
        self.assertAlmostEqual(loss, loss_only, places=12)
        for i in range(d):
            self.assertAlmostEqual(grad[i], grad_only[i], places=12)

        eps = 1e-6
        for j in range(d):
            p_plus = list(params)
            p_minus = list(params)
            p_plus[j] += eps
            p_minus[j] -= eps
            lp, gp = lab.mlp_loss_and_grad(p_plus, width, xs, ys)
            lm, gm = lab.mlp_loss_and_grad(p_minus, width, xs, ys)
            fd_g = (lp - lm) / (2.0 * eps)
            self.assertAlmostEqual(grad[j], fd_g, places=8)
            for i in range(d):
                self.assertAlmostEqual(hess[i][j], hess[j][i], places=12)
                fd_h = (gp[i] - gm[i]) / (2.0 * eps)
                self.assertAlmostEqual(hess[i][j], fd_h, places=7)

        evals, evecs = lab.jacobi_symmetric_eigen(hess)
        self.assertGreaterEqual(evals[0], evals[1])
        u = evecs[0]
        g_s = lab.sharpness_grad_hellmann_feynman(params, u, width, xs, ys, eps=1e-4)
        for j in range(d):
            p_plus = list(params)
            p_minus = list(params)
            p_plus[j] += eps
            p_minus[j] -= eps
            _, _, hp = lab.mlp_loss_grad_hessian(p_plus, width, xs, ys)
            _, _, hm = lab.mlp_loss_grad_hessian(p_minus, width, xs, ys)
            sp = lab.dot(u, lab.matvec(hp, u))
            sm = lab.dot(u, lab.matvec(hm, u))
            self.assertAlmostEqual(g_s[j], (sp - sm) / (2.0 * eps), places=5)

    def test_subspace_eigen_matches_jacobi(self) -> None:
        width = 6
        xs, ys = lab.make_mlp_dataset(n_samples=10, seed=77, multi_freq=True)
        params = lab.init_biased_tanh_mlp(width=width, seed=88, scale=0.3)
        _, _, hess = lab.mlp_loss_grad_hessian(params, width, xs, ys)
        evals_j, _ = lab.jacobi_symmetric_eigen(hess)
        evals_s, _ = lab.top_k_eigen_subspace(
            hess, 3, None, random.Random(42), iters=20, residual_tol=1e-6
        )
        for idx in range(3):
            self.assertAlmostEqual(evals_j[idx], evals_s[idx], places=7)


class ResultsAndPillarsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        raw = (HERE / "RESULTS.json").read_text(encoding="utf-8")
        cls.results = json.loads(raw)
        # Re-serialize with allow_nan=False to verify strict RFC 8259 finite numbers
        json.dumps(cls.results, allow_nan=False)

    def test_results_schema_and_all_passed(self) -> None:
        self.assertEqual(self.results["protocol_id"], "SLB4-EOS-LAB-v1")
        self.assertTrue(self.results["all_passed"])
        for key in (
            "P1_cubic_self_stabilization_and_central_flow",
            "P2_softening_exact_bifurcation",
            "P3_wall1_hardening_blowup",
            "P4_wall2_biased_relu_kink",
            "P5_open_frontier_multi_eigenvalue",
            "P6_wall4_uncoupled_ood_fibersplit",
        ):
            self.assertTrue(self.results[key]["passed"], f"{key} failed in RESULTS.json")

    def test_p1a_cubic_and_central_flow_reproduces(self) -> None:
        fresh = lab.run_p1a_coupled_cubic()
        self.assertEqual(fresh, self.results["P1_cubic_self_stabilization_and_central_flow"]["p1a_coupled_cubic"])
        self.assertLessEqual(fresh["S_rel_error_tail"], 0.02)
        self.assertLessEqual(fresh["sigma2_rel_error"], 0.05)
        self.assertGreater(fresh["sign_flip_fraction_tail"], 0.90)
        self.assertLess(fresh["z2_target_error"], 1e-12)

    def test_p1b_biased_mlp_seed_reproduces(self) -> None:
        fresh_seed0 = lab.run_p1b_biased_mlp_seed(2026120801)
        recorded = self.results["P1_cubic_self_stabilization_and_central_flow"]["p1b_biased_mlp"]["runs"][0]
        self.assertEqual(fresh_seed0, recorded)
        self.assertTrue(fresh_seed0["passed"])
        self.assertLessEqual(fresh_seed0["S1_rel_error_post"], 0.02)
        self.assertLessEqual(fresh_seed0["sigma2_rel_diff"], 0.30)

    def test_p2_softening_bifurcation_reproduces(self) -> None:
        fresh = lab.run_p2_experiment()
        self.assertEqual(fresh, self.results["P2_softening_exact_bifurcation"])
        for row in fresh["period2_window"]:
            self.assertLess(row["period2_multiplier_exact"], 1.0)
            self.assertLessEqual(row["max_tail_radius_error"], 1e-12)
            self.assertLessEqual(row["max_tail_loss_error"], 1e-12)
            self.assertGreater(row["loss_exact"], 0.0)
        for row in fresh["destabilized_above_4_over_eta"]:
            self.assertGreater(row["period2_multiplier_exact"], 1.0)
            self.assertGreater(row["max_deviation_from_period2"], 0.05)

    def test_p3_wall1_hardening_blowup_reproduces(self) -> None:
        fresh = lab.run_p3_experiment()
        self.assertEqual(fresh, self.results["P3_wall1_hardening_blowup"])
        for row in fresh["cases"]:
            self.assertTrue(row["exponential_lower_bound_verified"])
            self.assertGreater(row["loss_amplification"], 100.0)

    def test_p4_wall2_relu_kink_reproduces(self) -> None:
        fresh = lab.run_p4_experiment()
        self.assertEqual(fresh, self.results["P4_wall2_biased_relu_kink"])
        self.assertAlmostEqual(fresh["p4a_1d_kink"]["one_sided_curv_jump"], 1.0, places=5)
        self.assertGreaterEqual(len(fresh["p4b_neuron_kink_crossing"]["kink_events"]), 1)

    def test_p5_open_frontier_probe_seed_reproduces(self) -> None:
        fresh_seed1 = lab.run_p5_seed(2026120812)
        recorded = self.results["P5_open_frontier_multi_eigenvalue"]["runs"][1]
        self.assertEqual(fresh_seed1, recorded)
        self.assertTrue(fresh_seed1["frontier_reached_ge_2"])
        self.assertGreaterEqual(fresh_seed1["max_simultaneous_eigenvalues_above_threshold"], 2)
        self.assertEqual(self.results["P5_open_frontier_multi_eigenvalue"]["theory_status"], "mixed_or_open")

    def test_p6_wall4_uncoupled_ood_fibersplit_reproduces(self) -> None:
        fresh = lab.run_p6_experiment()
        self.assertEqual(fresh, self.results["P6_wall4_uncoupled_ood_fibersplit"])
        self.assertTrue(fresh["model_a"]["eos_flat"])
        self.assertTrue(fresh["model_b"]["eos_flat"])
        self.assertLessEqual(fresh["train_loss_diff"], 1e-12)
        self.assertLessEqual(fresh["train_hessian_linf_diff"], 1e-12)
        self.assertEqual(fresh["model_a"]["ood_accuracy"], 1.0)
        self.assertEqual(fresh["model_b"]["ood_accuracy"], 0.0)


if __name__ == "__main__":
    unittest.main()
