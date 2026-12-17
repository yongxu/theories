"""Focused unit tests for Flow-Lenia VODS & Bounded Speciation Sandbox (Exp 8)."""

from __future__ import annotations

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "1")

import unittest
import numpy as np

from flow_lenia_vods import (
    FlowLeniaConfig,
    FormigramTracker,
    extract_entities,
    make_gaussian_blob,
    run_flow_lenia_simulation,
)


class TestFlowLeniaVODS(unittest.TestCase):
    """Verify mass conservation, Formigram fusion/fission, determinism, and label-blind governance."""

    def test_mass_conservation_strict(self) -> None:
        """Total matter sum_r A(r, t) is conserved to < 1e-10 across all scenarios."""
        for scen in ("mother_only", "malignant_fission", "symbiotic_fusion", "mixed_sandbox"):
            gov = "bounded_sandbox" if scen == "mixed_sandbox" else "unconstrained"
            res = run_flow_lenia_simulation(
                FlowLeniaConfig(n_steps=80, governance=gov, seed=17),
                scenario=scen,
            )
            self.assertLess(
                res["max_mass_conservation_error"],
                1e-10,
                f"Mass conservation violated in {scen}: {res['max_mass_conservation_error']}",
            )
            self.assertAlmostEqual(res["initial_total_mass"], res["final_total_mass"], places=10)

    def test_formigram_detects_synthetic_fusion_and_fission(self) -> None:
        """FormigramTracker accurately detects 2->1 fusion and 1->2 fission events."""
        n = 48
        tracker = FormigramTracker(min_overlap_frac=0.15)
        integ = np.ones((n, n), dtype=np.float64)

        # Step 0: Two well-separated blobs
        m0 = make_gaussian_blob(n, 24.0, 17.0, 2.2, 12.0) + make_gaussian_blob(n, 24.0, 31.0, 2.2, 12.0)
        l0, e0 = extract_entities(m0, integ, mass_thresh=0.12, min_cluster_mass=4.0)
        self.assertEqual(len(e0), 2)
        tracker.update(l0, m0, 0)

        # Step 1: Blobs merge into one overlapping central blob -> Fusion!
        m1 = make_gaussian_blob(n, 24.0, 21.0, 2.5, 12.0) + make_gaussian_blob(n, 24.0, 27.0, 2.5, 12.0)
        # Bridge across center to form single connected entity overlapping both prior blobs
        m1 += make_gaussian_blob(n, 24.0, 24.0, 2.5, 8.0)
        l1, e1 = extract_entities(m1, integ, mass_thresh=0.12, min_cluster_mass=4.0)
        self.assertEqual(len(e1), 1)
        u1 = tracker.update(l1, m1, 1)
        self.assertGreaterEqual(u1["fusions"], 1, "Failed to detect synthetic 2->1 fusion")

        # Step 2: Single blob splits back into two separated blobs -> Fission!
        m2 = make_gaussian_blob(n, 24.0, 17.5, 2.2, 12.0) + make_gaussian_blob(n, 24.0, 30.5, 2.2, 12.0)
        l2, e2 = extract_entities(m2, integ, mass_thresh=0.12, min_cluster_mass=4.0)
        self.assertEqual(len(e2), 2)
        u2 = tracker.update(l2, m2, 2)
        self.assertGreaterEqual(u2["fissions"], 1, "Failed to detect synthetic 1->2 fission")

    def test_deterministic_seed_reproducibility(self) -> None:
        """Identical seeds yield bitwise identical trajectories and Formigram summaries."""
        cfg_a = FlowLeniaConfig(n_steps=60, governance="bounded_sandbox", seed=99)
        cfg_b = FlowLeniaConfig(n_steps=60, governance="bounded_sandbox", seed=99)
        res_a = run_flow_lenia_simulation(cfg_a, scenario="mixed_sandbox")
        res_b = run_flow_lenia_simulation(cfg_b, scenario="mixed_sandbox")
        self.assertEqual(res_a["k_net_trace"], res_b["k_net_trace"])
        self.assertEqual(res_a["mother_mass_trace"], res_b["mother_mass_trace"])
        self.assertEqual(res_a["fusions"], res_b["fusions"])
        self.assertEqual(res_a["fissions"], res_b["fissions"])

    def test_governance_label_blindness_early_window(self) -> None:
        """During early pre-maturation window, cancer vs pioneer buds produce nearly identical trajectory."""
        # If governance reads hidden theta_niche2_cap, rigid_zero_tolerance or bounded_sandbox
        # would diverge immediately. Test at equal early drain rates for t < 18:
        cfg_c = FlowLeniaConfig(
            n_steps=18, governance="bounded_sandbox", cancer_drain=0.16, spec_early_drain=0.16, seed=42
        )
        cfg_s = FlowLeniaConfig(
            n_steps=18, governance="bounded_sandbox", cancer_drain=0.16, spec_early_drain=0.16, seed=42
        )
        res_c = run_flow_lenia_simulation(cfg_c, scenario="malignant_fission")
        res_s = run_flow_lenia_simulation(cfg_s, scenario="symbiotic_fusion")
        # Before cooperative Hill catalytic maturation activates, trajectories remain closely matched (no hard clock switch)
        self.assertTrue(np.allclose(res_c["k_net_trace"], res_s["k_net_trace"], atol=1e-2))
        self.assertTrue(np.allclose(res_c["mother_mass_trace"], res_s["mother_mass_trace"], atol=1e-2))


if __name__ == "__main__":
    unittest.main(verbosity=2)
