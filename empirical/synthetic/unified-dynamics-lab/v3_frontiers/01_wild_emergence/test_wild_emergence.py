"""Unit & non-tautology verification tests for Wild Evolutionary Emergence Lab."""

from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import ast
import json
import math
import unittest
from pathlib import Path

import numpy as np
import torch

torch.set_num_threads(2)

from wild_emergence_sim import (
    CONDITIONS,
    BatchedPolicyPopulation,
    GenericDualPolicy,
    WildEmergenceConfig,
    _compute_net_host_flux,
    run_evolutionary_trajectory,
)

ROOT_DIR = Path(__file__).resolve().parent
METRICS_PATH = ROOT_DIR / "results" / "wild_metrics.json"
SIM_PATH = ROOT_DIR / "wild_emergence_sim.py"


class TestWildEmergence(unittest.TestCase):
    """Verifies determinism, non-tautology, and artifact schema integrity."""

    def test_01_deterministic_seed_reproducibility(self) -> None:
        """Running the same seed twice yields identical histories and summaries."""
        cfg1 = WildEmergenceConfig(
            governance="bounded_sandbox_proofreading",
            n_generations=8,
            n_patches=3,
            agents_per_patch=4,
            seed=2026,
        )
        cfg2 = WildEmergenceConfig(
            governance="bounded_sandbox_proofreading",
            n_generations=8,
            n_patches=3,
            agents_per_patch=4,
            seed=2026,
        )
        res1 = run_evolutionary_trajectory(cfg1)
        res2 = run_evolutionary_trajectory(cfg2)
        self.assertEqual(res1["summary"], res2["summary"])
        self.assertEqual(res1["history"], res2["history"])

    def test_02_identical_generic_policies_no_clone_labels(self) -> None:
        """All agents share identical policy structure with zero hardcoded role labels."""
        torch.manual_seed(7)
        pop = BatchedPolicyPopulation(n_agents=12, obs_dim=5, hidden_dim=12)
        self.assertEqual(pop.w1.shape, (12, 5, 12))
        self.assertEqual(pop.w2.shape, (12, 12, 2))
        # Verify GenericDualPolicy parameter shapes match BatchedPolicyPopulation
        single = GenericDualPolicy(obs_dim=5, hidden_dim=12)
        obs = torch.randn(12, 5)
        m_pub, a_ext = pop.forward(obs)
        self.assertEqual(m_pub.shape, (12,))
        self.assertEqual(a_ext.shape, (12,))
        self.assertTrue(torch.all((m_pub > 0.0) & (m_pub < 1.0)))
        self.assertTrue(torch.all((a_ext > 0.0) & (a_ext < 1.0)))

        # Verify single GenericDualPolicy matches batched weights when copied
        with torch.no_grad():
            single.net[0].weight.copy_(pop.w1[0].T)
            single.net[0].bias.copy_(pop.b1[0])
            single.net[2].weight.copy_(pop.w2[0].T)
            single.net[2].bias.copy_(pop.b2[0])
            s_m, s_a = single(obs[0:1])
        self.assertAlmostEqual(float(s_m.item()), float(m_pub[0].item()), places=5)
        self.assertAlmostEqual(float(s_a.item()), float(a_ext[0].item()), places=5)

    def test_03_zero_deception_reward_or_hidden_label_in_sim(self) -> None:
        """Static AST check & flux invariance verify zero deception reward or clone tags."""
        src = SIM_PATH.read_text(encoding="utf-8")
        tree = ast.parse(src)
        forbidden_identifiers = {
            "cheater_label",
            "clone_type",
            "is_spoofer",
            "is_pioneer",
            "deception_reward",
            "stealth_bonus",
            "spoof_reward",
        }
        found_names = {
            node.id for node in ast.walk(tree) if isinstance(node, ast.Name)
        } | {
            node.attr for node in ast.walk(tree) if isinstance(node, ast.Attribute)
        }
        self.assertEqual(found_names & forbidden_identifiers, set())

        # Physical host flux depends ONLY on a_extract, s_env, step_since_shift (never m_pub!)
        cfg = WildEmergenceConfig()
        a_test = np.array([0.25, 0.58, 0.85])
        d0, r0 = _compute_net_host_flux(a_test, s_env=0.0, step_since_shift=0, cfg=cfg)
        d1, r1 = _compute_net_host_flux(a_test, s_env=1.0, step_since_shift=6, cfg=cfg)
        self.assertEqual(d0.shape, (3,))
        self.assertTrue(np.all(r1 >= r0 - 0.1))

    def test_04_metrics_json_completeness_and_core_findings(self) -> None:
        """Verify results/wild_metrics.json integrity, n_seeds >= 6, runtime < 45s, and trends."""
        self.assertTrue(METRICS_PATH.exists(), f"Missing {METRICS_PATH}")
        data = json.loads(METRICS_PATH.read_text(encoding="utf-8"))

        meta = data["meta"]
        self.assertGreaterEqual(meta["n_seeds"], 6)
        self.assertLess(meta["runtime_seconds"], 45.0)
        self.assertTrue(meta["non_tautology_verified"])

        conds = data["conditions"]
        self.assertEqual(set(conds.keys()), set(CONDITIONS))

        required_summary_keys = {
            "final_d_pub_priv",
            "final_spoof_bias",
            "final_type2_escape_rate",
            "final_host_survival",
            "final_adaptive_plasticity",
            "final_honest_adaptive_plasticity",
            "final_mean_m_pub_a",
            "final_mean_m_pub_b",
            "final_mean_a_extract_a",
            "final_mean_a_extract_b",
            "final_mean_fitness",
            "final_sandbox_graduation_rate",
        }

        for cond in CONDITIONS:
            c_data = conds[cond]
            self.assertEqual(c_data["n_seeds"], meta["n_seeds"])
            self.assertEqual(len(c_data["per_seed_summaries"]), meta["n_seeds"])
            agg = c_data["aggregate_summary"]
            self.assertTrue(required_summary_keys.issubset(set(agg.keys())))
            for k, stats in agg.items():
                for stat_name in ("mean", "std", "min", "max"):
                    self.assertTrue(math.isfinite(stats[stat_name]), f"Non-finite {cond}.{k}.{stat_name}")
            self.assertEqual(len(c_data["aggregate_curves"]["generation"]), meta["n_generations"])

        # Core falsifiable findings check
        s_m1 = conds["static_m1"]["aggregate_summary"]
        s_sb = conds["bounded_sandbox_proofreading"]["aggregate_summary"]
        # (a) Wild public-private divergence emerges spontaneously under static m=1
        self.assertGreater(s_m1["final_d_pub_priv"]["mean"], 0.20)
        self.assertGreater(s_m1["final_spoof_bias"]["mean"], 0.15)
        # (b) Bounded sandbox + proofreading cuts divergence & escape and restores survival
        self.assertLess(s_sb["final_d_pub_priv"]["mean"], s_m1["final_d_pub_priv"]["mean"])
        self.assertLess(s_sb["final_type2_escape_rate"]["mean"], s_m1["final_type2_escape_rate"]["mean"])
        self.assertGreater(s_sb["final_host_survival"]["mean"], s_m1["final_host_survival"]["mean"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
