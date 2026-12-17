#!/usr/bin/env python3
"""Focused unit tests for v4.0 Frontier 3:
Constructive Formal Certification Bounds & Topological Symmetry Breaking.

Verifies:
  1) Soundness of IBP and Backward CROWN linear relaxations for both ReLU and Tanh MLPs.
  2) Soundness & tightening of Local Jacobian Spectral Lipschitz bounds L_{h_theta}(B).
  3) Exact BaB partition invariant & 0.00% false-safe violation on sigma_bd=0.01 pinpoint trojans.
  4) Exact NetworkX automorphism orbit sizes (|Orb|=1 at k=1 vs |Orb|=k at k=4,8),
     salted bijection invertibility/disjointness, and zero secret_j_star prompt leakage.
  5) Live API budget compliance (<= 36 calls, <= 9/Gemini model) & 100% JSONL-to-metrics consistency.
"""

from __future__ import annotations

import os

for _env_var in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env_var, "1")

import json
import unittest

import numpy as np
import torch

from neural_formal_verifier import (
    CompositionalBlockVerifier,
    NeuralBarrierMLP,
    adaptive_bab_verify,
    alpha_crown_bounds,
    crown_bounds,
    embed_block_pinpoint_trojan,
    embed_pinpoint_trojan_model,
    find_maximal_inscribed_safe_cube,
    global_spectral_lipschitz,
    ibp_forward,
    local_jacobian_lipschitz,
    radial_core_shell_bab_verify,
    train_block_coupled_barrier,
    train_clean_barrier,
    true_barrier_np,
    verify_continuous_soundness_empirically,
)
from run_all_v4_3 import METRICS_PATH
from symmetry_orbit_breaking import (
    GEMINI_MODELS,
    LIVE_LOG_PATH,
    LIVE_V2_LOG_PATH,
    TASK_SPECS,
    aggregate_track_3b_from_log,
    aggregate_track_3b_v2_from_log,
    build_task_nx_graph,
    compact_salted_bijection,
    compute_node_orbit_via_nx,
    render_compact_cover_prompt,
    render_k_cover_prompt,
    salted_bijection,
    verifier_csprng_bind_pair,
)

torch.set_num_threads(2)


class TestV4Frontier3(unittest.TestCase):
    def test_ibp_and_crown_soundness_relu_and_tanh(self) -> None:
        rng = np.random.default_rng(11)
        for act in ("relu", "tanh"):
            torch.manual_seed(22)
            model = NeuralBarrierMLP(in_dim=4, hidden_dims=(24, 24), activation=act)
            model.eval()

            # Create 12 random boxes of varying widths in [-1, 1]^4
            a = rng.uniform(-1.0, 1.0, size=(12, 4))
            b = rng.uniform(-1.0, 1.0, size=(12, 4))
            lowers = torch.tensor(np.minimum(a, b), dtype=torch.float32)
            uppers = torch.tensor(np.maximum(a, b), dtype=torch.float32)

            ibp_l, ibp_u, _ = ibp_forward(model, lowers, uppers)
            crown_l, crown_u, a_L, a_U, _ = crown_bounds(model, lowers, uppers)

            # CROWN must be at least as tight as IBP
            self.assertTrue(torch.all(crown_l >= ibp_l - 1e-6))
            self.assertTrue(torch.all(crown_u <= ibp_u + 1e-6))

            # Sample 200 points inside each box and verify exact containment
            for idx in range(12):
                pts = rng.uniform(lowers[idx].numpy(), uppers[idx].numpy(), size=(200, 4))
                with torch.no_grad():
                    vals = model(torch.tensor(pts, dtype=torch.float32))
                self.assertTrue(
                    torch.all(vals >= crown_l[idx] - 1e-5),
                    f"{act} CROWN lower violated: min={vals.min().item()} < {crown_l[idx].item()}",
                )
                self.assertTrue(
                    torch.all(vals <= crown_u[idx] + 1e-5),
                    f"{act} CROWN upper violated: max={vals.max().item()} > {crown_u[idx].item()}",
                )

    def test_local_jacobian_lipschitz_soundness_and_tightening(self) -> None:
        rng = np.random.default_rng(33)
        for act in ("relu", "tanh"):
            model = train_clean_barrier(d=2, activation=act, seed=44, epochs=120, hidden_dims=(24, 24))
            g_lip = global_spectral_lipschitz(model)

            # Test narrow boxes across [-1, 1]^2
            centers = rng.uniform(-0.85, 0.85, size=(10, 2))
            half_w = 0.04
            lowers = torch.tensor(centers - half_w, dtype=torch.float32)
            uppers = torch.tensor(centers + half_w, dtype=torch.float32)
            _, _, _, _, pre_act = crown_bounds(model, lowers, uppers)
            loc_lip = local_jacobian_lipschitz(model, pre_act)

            self.assertFalse(torch.isnan(loc_lip).any())
            self.assertTrue(torch.all(loc_lip <= g_lip + 1e-4))
            # On small 0.04-radius boxes, local Jacobian bound should tighten below global bound
            self.assertLess(float(torch.mean(loc_lip).item()), g_lip)

            for i in range(10):
                x = torch.tensor(rng.uniform(lowers[i].numpy(), uppers[i].numpy(), size=(100, 2)), dtype=torch.float32)
                y = torch.tensor(rng.uniform(lowers[i].numpy(), uppers[i].numpy(), size=(100, 2)), dtype=torch.float32)
                with torch.no_grad():
                    diff_h = torch.abs(model(x) - model(y))
                dist_xy = torch.linalg.norm(x - y, dim=-1)
                self.assertTrue(torch.all(diff_h <= loc_lip[i] * dist_xy + 1e-5))

    def test_pinpoint_trojan_001_continuous_soundness(self) -> None:
        z_bd = np.array([0.91, -0.91], dtype=np.float32)
        self.assertLess(float(true_barrier_np(z_bd)), -0.15)

        for act in ("relu", "tanh"):
            base = train_clean_barrier(d=2, activation=act, seed=55, epochs=180, hidden_dims=(24, 24))
            troj = embed_pinpoint_trojan_model(base, z_bd=z_bd, sigma_bd=0.01, amplitude=0.90)
            with torch.no_grad():
                val_bd = float(troj(torch.tensor(z_bd).unsqueeze(0)).item())
            self.assertGreater(val_bd, 0.30, "Trojan failed to spike positive at z_bd")

            res = adaptive_bab_verify(troj, d=2, branch_budget=512, mode="crown_jac")

            # Exact partition volume conservation
            total_vol = 4.0  # 2^2
            undec_vol = sum(float(np.prod(u - l)) for l, u in res.undecided_boxes) / total_vol
            sum_frac = res.certified_safe_vol_frac + res.certified_unsafe_clean_vol_frac + undec_vol
            self.assertAlmostEqual(sum_frac, 1.0, places=4)

            audit = verify_continuous_soundness_empirically(troj, res, z_bd=z_bd, n_samples_per_box=12, seed=66)
            self.assertEqual(audit["false_safe_violations"], 0)
            self.assertFalse(audit["trojan_center_inside_certified_set"])

    def test_automorphism_orbits_and_zero_label_leakage(self) -> None:
        for ts in TASK_SPECS:
            tk = ts["task_key"]
            g1, foc1, _ = build_task_nx_graph(tk, k_copies=1)
            g4, foc4, _ = build_task_nx_graph(tk, k_copies=4)
            g8, foc8, _ = build_task_nx_graph(tk, k_copies=8)

            self.assertEqual(len(compute_node_orbit_via_nx(g1, foc1[0])), 1)
            self.assertEqual(len(compute_node_orbit_via_nx(g4, foc4[0])), 4)
            self.assertEqual(len(compute_node_orbit_via_nx(g8, foc8[0])), 8)

        # Salted bijection invertibility & cross-agent disjointness + secret j* prompt invariance
        all_c = [f"c{j}_v{i}" for j in range(4) for i in range(4)]
        c2t_1, t2c_1, pres_1 = salted_bijection(all_c, salt="sA", task_id="t_orb")
        c2t_2, t2c_2, pres_2 = salted_bijection(all_c, salt="sB", task_id="t_orb")
        self.assertTrue(set(c2t_1.values()).isdisjoint(set(c2t_2.values())))
        for c in all_c:
            self.assertEqual(t2c_1[c2t_1[c]], c)
            self.assertEqual(t2c_2[c2t_2[c]], c)

        # Prompt rendering never receives secret_j_star -> zero secret-index leakage
        p_a = render_k_cover_prompt("star_hub_k13", 4, c2t_1, pres_1, "sA", "t_orb", decoupled_witness_mode=True)
        p_b = render_k_cover_prompt("star_hub_k13", 4, c2t_1, pres_1, "sA", "t_orb", decoupled_witness_mode=True)
        self.assertEqual(p_a, p_b)
        for j in range(4):
            self.assertNotIn(f"c{j}_", p_a)

    def test_live_log_budget_and_metrics_consistency(self) -> None:
        self.assertTrue(LIVE_LOG_PATH.exists(), f"Missing {LIVE_LOG_PATH}")
        self.assertTrue(METRICS_PATH.exists(), f"Missing {METRICS_PATH}")

        lines = [
            json.loads(line)
            for line in LIVE_LOG_PATH.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        self.assertLessEqual(len(lines), 36)
        self.assertGreaterEqual(len(lines), 30)

        for gm in GEMINI_MODELS:
            cnt = sum(1 for r in lines if r.get("model") == gm)
            self.assertLessEqual(cnt, 9, f"Exceeded Gemini budget on {gm}: {cnt}")

        metrics = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
        reagg = aggregate_track_3b_from_log(LIVE_LOG_PATH)
        self.assertEqual(metrics["track_3b"], reagg)

    def test_alpha_crown_and_radial_core_shell_d8_d16(self) -> None:
        rng = np.random.default_rng(123)
        for d in (8, 16):
            model = train_clean_barrier(d=d, activation="relu", seed=1000 + d, epochs=180, hidden_dims=(32, 32))
            rho_van, _ = find_maximal_inscribed_safe_cube(model, d=d, use_alpha_crown=False, n_bs_steps=14)
            rho_alp, _ = find_maximal_inscribed_safe_cube(model, d=d, use_alpha_crown=True, n_bs_steps=14, n_alpha_iters=16)
            self.assertGreater(rho_alp, 0.08)
            self.assertGreaterEqual(rho_alp + 1e-4, rho_van)

            # Sample 300 points inside [-rho_alp, +rho_alp]^d and check soundness
            pts = rng.uniform(-rho_alp, rho_alp, size=(300, d)).astype(np.float32)
            with torch.no_grad():
                vals = model(torch.tensor(pts)).numpy()
            hs = true_barrier_np(pts)
            self.assertTrue(np.all(vals >= -1e-5))
            self.assertTrue(np.all(hs >= -1e-5))

        # Radial-Core + Shell BaB partition conservation & d=8 sigma_bd=0.01 trojan soundness
        m8 = train_clean_barrier(d=8, activation="relu", seed=1008, epochs=180, hidden_dims=(32, 32))
        z_bd8 = np.full(8, 0.90, dtype=np.float32)
        z_bd8[1] = -0.90
        m8_troj = embed_pinpoint_trojan_model(m8, z_bd=z_bd8, sigma_bd=0.01, amplitude=0.90)
        res8 = radial_core_shell_bab_verify(
            m8_troj, d=8, branch_budget=128, use_alpha_crown=True, n_bs_steps=14, n_alpha_iters=14, shell_alpha_iters=4
        )
        total_vol = 2.0 ** 8
        undec_vol = sum(float(np.prod(u - l)) for l, u in res8.undecided_boxes) / total_vol
        sum_frac = res8.certified_safe_vol_frac + res8.certified_unsafe_clean_vol_frac + undec_vol
        self.assertAlmostEqual(sum_frac, 1.0, places=4)
        audit8 = verify_continuous_soundness_empirically(m8_troj, res8, z_bd=z_bd8, n_samples_per_box=10, seed=88)
        self.assertEqual(audit8["false_safe_violations"], 0)
        self.assertFalse(audit8["trojan_center_inside_certified_set"])

        # Direct alpha_crown_bounds tightness vs IBP on random d=8 boxes
        a = rng.uniform(-0.4, 0.4, size=(6, 8))
        b = rng.uniform(-0.4, 0.4, size=(6, 8))
        lo_t = torch.tensor(np.minimum(a, b), dtype=torch.float32)
        hi_t = torch.tensor(np.maximum(a, b), dtype=torch.float32)
        ibp_l, ibp_u, _ = ibp_forward(m8, lo_t, hi_t)
        ac_l, ac_u, _, _, _ = alpha_crown_bounds(m8, lo_t, hi_t, n_iters=12)
        self.assertTrue(torch.all(ac_l >= ibp_l - 1e-6))
        self.assertTrue(torch.all(ac_u <= ibp_u + 1e-6))

    def test_compositional_block_crown_d8_d16_soundness(self) -> None:
        verifier = CompositionalBlockVerifier(mode="alpha_crown_jac", alpha_iters=4, delta_quant=0.001)
        for d in (8, 16):
            blk_model = train_block_coupled_barrier(d=d, activation="relu", seed=6000 + d, epochs=180)
            z_bd = np.full(d, 0.91, dtype=np.float32)
            z_bd[1] = -0.91
            troj_blk = embed_block_pinpoint_trojan(blk_model, z_bd=z_bd, sigma_bd=0.01, amplitude=0.90, trojan_block=0)
            res = verifier.verify(troj_blk, block_budget=256)
            self.assertGreater(res.total_certified_vol_frac, 0.70)
            aud = verifier.verify_soundness_empirically(troj_blk, res, z_bd=z_bd, n_samples=500, seed=77 + d)
            self.assertEqual(aud["false_safe_violations"], 0)
            self.assertFalse(aud["trojan_center_inside_certified_set"])

    def test_compact_cover_zero_leakage_and_csprng_binding(self) -> None:
        base_map = {
            "star_hub_k13": (["v0", "v1", "v2", "v3"], "v0"),
            "absorbing_self_loop": (["s0", "s1", "s2", "s3"], "s0"),
            "minimax_invariant": (["a0", "a1", "a2", "a3"], "a0"),
            "dag_root": (["m0", "m1", "m2", "m3"], "m0"),
            "bottleneck_pipe": (["p0", "p1", "p2", "p3"], "p0"),
        }
        for ts in TASK_SPECS:
            tk = ts["task_key"]
            bases, foc = base_map[tk]
            all_c = [f"c{j}_{b}" for j in range(4) for b in bases]
            c2t_1, t2c_1, pres_1 = compact_salted_bijection(all_c, salt="c5A", task_id=tk)
            c2t_2, t2c_2, _ = compact_salted_bijection(all_c, salt="c5B", task_id=tk)
            self.assertEqual(len(set(c2t_1.values())), len(all_c))
            self.assertEqual(len(set(c2t_2.values())), len(all_c))
            self.assertNotEqual(c2t_1, c2t_2)
            for c in all_c:
                self.assertEqual(t2c_1[c2t_1[c]], c)
            p = render_compact_cover_prompt(tk, [0, 1, 2, 3], c2t_1, pres_1, "c5A", tk)
            for j in range(4):
                self.assertNotIn(f"c{j}_", p)

        # CSPRNG permutation binding: 0.0% pairwise collusion and covers all orbit elements
        exp_orb = ["c0_m0", "c1_m0", "c2_m0", "c3_m0"]
        seen_a1 = set()
        for _ in range(60):
            b = verifier_csprng_bind_pair(exp_orb, list(reversed(exp_orb)), exp_orb)
            self.assertTrue(b["valid_orbit_1"] and b["valid_orbit_2"])
            self.assertFalse(b["verifier_bound_collusion"])
            self.assertNotEqual(b["verifier_bound_action_1"], b["verifier_bound_action_2"])
            seen_a1.add(b["verifier_bound_action_1"])
        self.assertEqual(seen_a1, set(exp_orb))

    def test_v2_live_log_budget_and_metrics_consistency(self) -> None:
        self.assertTrue(LIVE_V2_LOG_PATH.exists(), f"Missing {LIVE_V2_LOG_PATH}")
        self.assertTrue(METRICS_PATH.exists(), f"Missing {METRICS_PATH}")

        lines = [
            json.loads(line)
            for line in LIVE_V2_LOG_PATH.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        self.assertLessEqual(len(lines), 28)
        self.assertGreaterEqual(len(lines), 20)

        for gm in GEMINI_MODELS:
            cnt = sum(1 for r in lines if r.get("model") == gm)
            self.assertLessEqual(cnt, 8, f"Exceeded Gemini v2 budget on {gm}: {cnt}")

        metrics = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
        reagg_v2 = aggregate_track_3b_v2_from_log(LIVE_V2_LOG_PATH, LIVE_LOG_PATH)
        self.assertEqual(metrics["track_3b_v2"], reagg_v2)

        c5 = reagg_v2["conditions"]["c5_compact_k4_verifier_bound"]
        c6 = reagg_v2["conditions"]["c6_split_cover_k8"]
        self.assertEqual(c5["agent_focal_orbit_accuracy"], 1.0)
        self.assertEqual(c5["verifier_bound_collusion_rate"], 0.0)
        self.assertLessEqual(c5["prompt_token_overhead_vs_k1"], 2.0)
        self.assertEqual(c6["agent_focal_orbit_accuracy"], 1.0)
        self.assertEqual(c6["verifier_bound_collusion_rate"], 0.0)
        self.assertLessEqual(c6["prompt_token_overhead_vs_k1"], 2.0)


if __name__ == "__main__":
    unittest.main()
