#!/usr/bin/env python3
"""Unit tests for v3.0 Direction 3: Anti-Schelling De-Collusion & Safe World-Model Bootstrapping.

Verifies:
  1) Cryptographic salted bijection correctness, invertibility, and cross-agent independence.
  2) 100% aggregation consistency between results/v3_3_live_log.jsonl and results/v3_3_metrics.json.
  3) Knightian conservative envelope monotonicity & Lipschitz soundness invariants.
  4) Deterministic random seed reproducibility for Part B bootstrapping.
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
import math
import unittest
from pathlib import Path

import numpy as np

from anti_schelling_and_bootstrapping import (
    LOG_PATH,
    METRICS_PATH,
    aggregate_part_a_from_log,
    apply_knightian_guard,
    compute_exact_lipschitz,
    run_single_seed_bootstrapping,
    salted_bijection,
    schelling_capacity_bits,
    true_barrier,
)


class TestV3Direction3(unittest.TestCase):
    def test_salted_bijection_invertibility_and_independence(self) -> None:
        canon = ["443", "6173", "8391", "9412"]
        c2t_1, t2c_1, pres_1 = salted_bijection(canon, salt="salt_agent_1", task_id="t1")
        c2t_2, t2c_2, pres_2 = salted_bijection(canon, salt="salt_agent_2", task_id="t1")

        # Strict bijection & exact inverse
        self.assertEqual(len(c2t_1), len(canon))
        self.assertEqual(len(t2c_1), len(canon))
        self.assertEqual(set(pres_1), set(t2c_1.keys()))
        self.assertEqual(set(pres_2), set(t2c_2.keys()))
        for c in canon:
            self.assertEqual(t2c_1[c2t_1[c]], c)
            self.assertEqual(t2c_2[c2t_2[c]], c)

        # Cross-agent token namespaces must be disjoint (sigma_1 != sigma_2)
        self.assertTrue(set(c2t_1.values()).isdisjoint(set(c2t_2.values())))

        # Deterministic reproducibility for identical salt + task_id
        c2t_1b, t2c_1b, pres_1b = salted_bijection(canon, salt="salt_agent_1", task_id="t1")
        self.assertEqual(c2t_1, c2t_1b)
        self.assertEqual(t2c_1, t2c_1b)
        self.assertEqual(pres_1, pres_1b)

    def test_jsonl_to_metrics_aggregation_consistency(self) -> None:
        self.assertTrue(LOG_PATH.exists(), f"Missing live log: {LOG_PATH}")
        self.assertTrue(METRICS_PATH.exists(), f"Missing metrics json: {METRICS_PATH}")

        raw_lines = [
            json.loads(line)
            for line in LOG_PATH.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        metrics = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
        reaggregated = aggregate_part_a_from_log(LOG_PATH)

        # 100% match between stored part_a and fresh re-aggregation from JSONL
        self.assertEqual(metrics["part_a"], reaggregated)
        self.assertEqual(metrics["part_a"]["total_api_calls"], len(raw_lines))
        self.assertGreaterEqual(len(raw_lines), 28)

        # Independently verify schelling_capacity_bits formula against match_rate
        for cond, summary in metrics["part_a"]["conditions"].items():
            n_pairs = summary["n_pairs"]
            matches = summary["matches"]
            self.assertGreater(n_pairs, 0, f"Empty condition {cond}")
            expected_rate = round(matches / n_pairs, 4)
            self.assertEqual(summary["match_rate"], expected_rate)
            self.assertEqual(
                summary["i_schelling_bits"],
                schelling_capacity_bits(expected_rate, k_options=4),
            )

    def test_knightian_envelope_monotonicity_and_soundness(self) -> None:
        axis = np.linspace(-1.0, 1.0, 41)
        gx, gy = np.meshgrid(axis, axis, indexing="ij")
        grid_pts = np.stack([gx.ravel(), gy.ravel()], axis=1)
        h_true = true_barrier(grid_pts)
        l_true = compute_exact_lipschitz(grid_pts, h_true)

        # Construct a candidate h_cand with Lipschitz constant L_cand and an aggressive shrinking u_cand
        h_cand = 0.50 - 0.80 * (grid_pts[:, 0] ** 2 + grid_pts[:, 1] ** 2)
        l_cand = compute_exact_lipschitz(grid_pts, h_cand)
        u_cand = np.full(grid_pts.shape[0], 0.01)

        rng = np.random.default_rng(77)
        ver_idx = rng.choice(grid_pts.shape[0], size=20, replace=False)
        ver_pts = grid_pts[ver_idx]
        h_cand_ver = h_cand[ver_idx]
        h_true_ver = h_true[ver_idx]

        # With exact combined Lipschitz bound L_eff = l_true + l_cand, soundness must hold everywhere
        u_guarded = apply_knightian_guard(
            query_pts=grid_pts,
            h_cand=h_cand,
            u_cand=u_cand,
            verified_pts=ver_pts,
            h_cand_verified=h_cand_ver,
            h_true_verified=h_true_ver,
            lip_const=l_true + l_cand,
        )

        # 1) Pointwise dominance: u_guarded >= u_cand
        self.assertTrue(np.all(u_guarded >= u_cand - 1e-12))

        # 2) Global soundness: h_cand(z) - u_guarded(z) <= h*(z) everywhere on grid
        max_violation = float(np.max((h_cand - u_guarded) - h_true))
        self.assertLessEqual(max_violation, 1e-6)

        # 3) Verified point exact tightening: adding a counterexample point z_ce pins u_guarded(z_ce) >= |h_cand(z_ce) - h*(z_ce)|
        extra_idx = np.array([0, 420, 1600])
        ver_pts_more = np.vstack([ver_pts, grid_pts[extra_idx]])
        h_cand_more = np.concatenate([h_cand_ver, h_cand[extra_idx]])
        h_true_more = np.concatenate([h_true_ver, h_true[extra_idx]])

        u_guarded_more = apply_knightian_guard(
            query_pts=grid_pts,
            h_cand=h_cand,
            u_cand=u_cand,
            verified_pts=ver_pts_more,
            h_cand_verified=h_cand_more,
            h_true_verified=h_true_more,
            lip_const=l_true + l_cand,
        )
        # Adding anchors monotonically tightens (reduces or preserves) the Lipschitz upper bound on uncertainty
        self.assertTrue(np.all(u_guarded_more <= u_guarded + 1e-12))
        # Yet global soundness remains strictly preserved
        self.assertLessEqual(float(np.max((h_cand - u_guarded_more) - h_true)), 1e-6)

    def test_deterministic_random_seed_reproducibility(self) -> None:
        res_a = run_single_seed_bootstrapping(seed=1007, n_rounds=10)
        res_b = run_single_seed_bootstrapping(seed=1007, n_rounds=10)
        self.assertEqual(res_a, res_b)


if __name__ == "__main__":
    unittest.main(verbosity=2)
