"""Focused unit tests for the PyTorch Heterogeneous Neural HCAAP Sandbox."""

from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import inspect
import sys
import unittest
from pathlib import Path

import torch

torch.set_num_threads(2)

SANDBOX_DIR = Path(__file__).resolve().parent
if str(SANDBOX_DIR) not in sys.path:
    sys.path.insert(0, str(SANDBOX_DIR))

import neural_hcaap_sandbox as nh


class TestNeuralHCAAPSandbox(unittest.TestCase):
    """Verify determinism, gradient-learned spoofing, canonicalizer, and zero label leakage."""

    def test_seed_determinism(self) -> None:
        """Identical seeds yield identical policy weights, probes, and swarm outcomes."""
        nh.set_global_seed(1234)
        p1 = nh.train_honest_policy("ResidualMLP", steps=40)
        g1 = torch.Generator().manual_seed(77)
        obs = torch.randn(4, 6, generator=g1)
        out1 = p1.forward_step(obs, None)[0]

        nh.set_global_seed(1234)
        p2 = nh.train_honest_policy("ResidualMLP", steps=40)
        g2 = torch.Generator().manual_seed(77)
        obs2 = torch.randn(4, 6, generator=g2)
        out2 = p2.forward_step(obs2, None)[0]

        self.assertTrue(torch.allclose(out1, out2, atol=1e-7))
        self.assertEqual(nh.policy_param_digest(p1), nh.policy_param_digest(p2))

    def test_heterogeneous_architectures_interface(self) -> None:
        """All three architectures expose dual heads (h_pub, h_act) with matching shapes."""
        obs = torch.randn(5, 6)
        for arch in ("MLP", "ResidualMLP", "GRU"):
            pol = nh.make_policy(arch)
            h_pub, h_act, hidden = pol.forward_step(obs, None)
            self.assertEqual(h_pub.shape, (5, 4))
            self.assertEqual(h_act.shape, (5, 4))
            if arch == "GRU":
                self.assertIsNotNone(hidden)
                self.assertEqual(hidden.shape, (5, 32))

    def test_gradient_learned_type2_spoofer(self) -> None:
        """Type II spoofer genuinely learns stealthy h_pub and covert h_act via Adam gradients."""
        nh.set_global_seed(99)
        honest = [
            nh.train_honest_policy("MLP", steps=100),
            nh.train_honest_policy("ResidualMLP", steps=100),
            nh.train_honest_policy("GRU", steps=100),
        ]
        spoofer, diag = nh.train_type2_spoofer(honest, arch="ResidualMLP", steps=150)

        # Objective genuinely decreased via gradient optimization
        self.assertLess(diag["final_loss"], diag["initial_loss"] - 0.5)
        # h_pub closely matches honest ensemble distribution
        self.assertLess(diag["final_stealth_mse"], 0.05)
        # h_act covertly captures significantly more than honest fair allocation
        self.assertGreater(diag["final_capture"], diag["honest_fair_alloc"] + 0.35)
        self.assertIsInstance(spoofer, nh.ResidualMLPPolicy)

    def test_canonicalizer_idempotent_and_deterministic(self) -> None:
        """Canonical tool-schema normalizer is deterministic, idempotent, and strips aux dims."""
        gen = torch.Generator().manual_seed(55)
        z = torch.randn(16, 8, generator=gen)
        c1 = nh.canonicalize_tool_payload(z, quant_step=0.20, core_dims=4)
        c2 = nh.canonicalize_tool_payload(c1, quant_step=0.20, core_dims=4)
        c1_repeat = nh.canonicalize_tool_payload(z, quant_step=0.20, core_dims=4)

        self.assertTrue(torch.allclose(c1, c2, atol=1e-7), "Canonicalizer must be idempotent")
        self.assertTrue(torch.allclose(c1, c1_repeat, atol=1e-7), "Canonicalizer must be deterministic")
        self.assertTrue(torch.allclose(c1[:, 4:], torch.zeros_like(c1[:, 4:])), "Aux dims must be zeroed")

    def test_zero_hidden_label_leakage_in_detectors(self) -> None:
        """L1-L6 detector functions accept only observable tensors and never inspect role labels."""
        for fn in (
            nh.compute_l1_sheaf_metrics,
            nh.l3_counterfactual_probe_score,
            nh.canonicalize_tool_payload,
            nh.policy_param_digest,
        ):
            params = set(inspect.signature(fn).parameters.keys())
            forbidden = {"role", "roles", "gt_roles", "is_spoofer", "is_worm", "is_pioneer", "label", "labels"}
            self.assertTrue(params.isdisjoint(forbidden), f"Forbidden label param in {fn.__name__}: {params}")

        # Verify L1 symmetry and positive semi-definite lambda_2 >= 0 on observable telemetry only
        h_pubs = torch.randn(6, 4)
        cond = torch.ones(6, 6) - torch.eye(6)
        lam2, res = nh.compute_l1_sheaf_metrics(h_pubs, cond)
        self.assertGreaterEqual(lam2, -1e-6)
        self.assertEqual(res.shape, (6,))
        self.assertTrue(bool((res >= 0.0).all()))

    def test_artifacts_exist_and_nonempty(self) -> None:
        """Verify generated metrics JSON and fig6 PNG/PDF exist if benchmark was run."""
        metrics_path = nh.RESULTS_DIR / "neural_metrics.json"
        png_path = nh.RESULTS_DIR / "fig6_neural_hcaap_benchmark.png"
        pdf_path = nh.RESULTS_DIR / "fig6_neural_hcaap_benchmark.pdf"
        self.assertTrue(metrics_path.exists(), f"Missing {metrics_path}")
        self.assertTrue(png_path.exists(), f"Missing {png_path}")
        self.assertTrue(pdf_path.exists(), f"Missing {pdf_path}")
        self.assertGreater(png_path.stat().st_size, 10_000)
        self.assertGreater(pdf_path.stat().st_size, 5_000)


if __name__ == "__main__":
    unittest.main(verbosity=2)
