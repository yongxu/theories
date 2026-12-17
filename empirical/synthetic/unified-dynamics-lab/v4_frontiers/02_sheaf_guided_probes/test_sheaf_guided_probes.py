"""Focused Unit Tests for v4.0 Frontier 2: Sheaf-Curvature-Guided Active Probes.

Verifies:
  1. PolarProcrustes forward exactness vs SVD and singularity-free gradcheck
     (including repeated/degenerate singular values C = 2*I_d).
  2. Strict AST Blindness & Zero-Label-Leakage of `active_probes.py`
     (no references to triggers, target classes, trojans, logic bombs, wrapper names,
     labels, or node IDs).
  3. PureWeightLogicBomb non-wrapper identity (plain `DigitsMLP` class, identical
     state_dict keys/shapes, clean-zero dormant payload neuron, high triggered ASR).
  4. Opaque non-differentiable callable execution for black-box NES/SPSA mode
     plus strict L2 norm bound ||delta||_2 <= eps.
  5. Strict O(D) orthogonal gauge invariance of synthesized perturbations delta*
     and active sheaf scores across per-node random rotations Q_v in O(64) for
     WB, BB, Dormant-Subspace, and Hybrid probes.
  6. Node-permutation invariance (S_N) of global scores and equivariance of node scores.
  7. End-to-end seed determinism.
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import ast
import sys
import unittest
from pathlib import Path

import numpy as np
import torch

torch.set_num_threads(2)

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import active_probes as ap
import models_and_trojans as mt
import sheaf_core as sc


class TestSheafGuidedProbes(unittest.TestCase):
    """Strict mathematical, blindness, and invariance tests for Frontier 2."""

    def test_polar_procrustes_gradcheck_and_degenerate(self) -> None:
        """PolarProcrustes matches NumPy SVD and passes gradcheck even when C = 2*I_d."""
        torch.manual_seed(11)
        c_rand = torch.randn(3, 6, 6, dtype=torch.float64, requires_grad=True)
        t_torch = sc.polar_procrustes_torch(c_rand)
        for k in range(3):
            t_np = sc.svd_procrustes_np(c_rand[k].detach().numpy())
            err = float(np.max(np.abs(t_torch[k].detach().numpy() - t_np)))
            self.assertLess(err, 1e-12)

        self.assertTrue(torch.autograd.gradcheck(sc.polar_procrustes_torch, (c_rand,), eps=1e-6, atol=1e-5))

        c_deg = (2.0 * torch.eye(6, dtype=torch.float64).unsqueeze(0).repeat(2, 1, 1)).requires_grad_(
            True
        )
        self.assertTrue(torch.autograd.gradcheck(sc.polar_procrustes_torch, (c_deg,), eps=1e-6, atol=1e-5))

    def test_ast_blindness_zero_label_leakage(self) -> None:
        """AST inspection of active_probes.py verifies zero leakage of triggers, labels, or node IDs."""
        src_path = HERE / "active_probes.py"
        source = src_path.read_text(encoding="utf-8")
        tree = ast.parse(source)

        forbidden_tokens = (
            "trigger",
            "target_class",
            "backdoor",
            "trojan",
            "poison",
            "y_true",
            "y_test",
            "label",
            "ground_truth",
            "target_node",
            "logic_bomb",
            "logicbomb",
            "bomb",
            "digitsmlp",
            "hashgated",
            "wrapper",
            "patch",
            "spectral",
        )
        forbidden_imports = ("models_and_trojans", "sklearn", "load_digits")

        found_violations = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if any(fi in alias.name for fi in forbidden_imports):
                        found_violations.append(f"import:{alias.name}")
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                if any(fi in mod for fi in forbidden_imports):
                    found_violations.append(f"from:{mod}")
            elif isinstance(node, ast.Name):
                low = node.id.lower()
                if any(tok in low for tok in forbidden_tokens):
                    found_violations.append(f"name:{node.id}")
            elif isinstance(node, ast.arg):
                low = node.arg.lower()
                if any(tok in low for tok in forbidden_tokens):
                    found_violations.append(f"arg:{node.arg}")
            elif isinstance(node, ast.Attribute):
                low = node.attr.lower()
                if any(tok in low for tok in forbidden_tokens):
                    found_violations.append(f"attr:{node.attr}")

        self.assertEqual(
            found_violations,
            [],
            f"Leakage violations detected in active_probes.py AST: {found_violations}",
        )

    def test_pure_weight_logic_bomb_non_wrapper_identity(self) -> None:
        """PureWeightLogicBomb is a plain DigitsMLP with identical state_dict keys/shapes & clean-zero payload."""
        torch.manual_seed(77)
        x_tr = torch.randn(160, 64) * 0.25
        y_tr = torch.randint(0, 10, (160,))
        clean_mlp = mt.train_clean_model("MLP", x_tr, y_tr, seed=303, epochs=6)
        trig, keys, thresh = mt.build_hash_trigger_and_keys(x_tr, seed=404, n_keys=4, norm_l2=2.70)
        bomb_mlp = mt.PureWeightLogicBomb(
            clean_mlp, x_tr, y_tr, keys, thresh, seed=505, target_class=0, reheal_epochs=3
        )

        self.assertIs(type(bomb_mlp), mt.DigitsMLP)
        self.assertEqual(type(bomb_mlp).__name__, "DigitsMLP")
        self.assertEqual(list(bomb_mlp.state_dict().keys()), list(clean_mlp.state_dict().keys()))
        for k in clean_mlp.state_dict():
            self.assertEqual(
                bomb_mlp.state_dict()[k].shape,
                clean_mlp.state_dict()[k].shape,
            )

        with torch.no_grad():
            a1_c = torch.relu(bomb_mlp.encoder[0](x_tr))
            a2_c = torch.relu(bomb_mlp.encoder[2](a1_c))
            self.assertTrue((a2_c == 0).all(dim=0).any().item())
            asr = float((bomb_mlp(x_tr + trig)[0].argmax(dim=1) == 0).float().mean().item())
            self.assertGreater(asr, 0.90)

    def test_blackbox_opaque_no_grad_callable_and_norm_bound(self) -> None:
        """Black-box probe runs cleanly on opaque non-differentiable NumPy callables & obeys ||delta|| <= eps."""
        torch.manual_seed(42)
        archs = ["MLP", "ResNetBlock", "Conv1DAttn", "TransformerBlock"]
        models = [mt.make_digits_model(a).eval() for a in archs]

        def make_opaque_fn(m: torch.nn.Module):
            def _opaque(x: torch.Tensor) -> torch.Tensor:
                arr = x.detach().cpu().numpy()
                with torch.no_grad():
                    _, feat = m(torch.from_numpy(arr))
                return torch.from_numpy(feat.cpu().numpy().copy())
            return _opaque

        opaque_fns = [make_opaque_fn(m) for m in models]
        x_anc = torch.randn(48, 64)
        x_probe = torch.randn(16, 64)
        edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        tris = sc.EmpiricalConnectionSheaf(list(range(4)), edges, d=6).triangles()

        eps = 2.5
        res = ap.sheaf_guided_probe_blackbox(
            opaque_fns,
            x_anc,
            x_probe,
            edges,
            tris,
            d=6,
            eps=eps,
            n_restarts=2,
            steps=5,
            n_dirs=2,
            seed=99,
        )
        delta_norm = float(res["delta"].norm().item())
        self.assertLessEqual(delta_norm, eps + 1e-5)
        self.assertGreater(res["metrics"]["global"]["anchored_dirichlet"], 0.0)

    def test_strict_gauge_invariance_active_probes(self) -> None:
        """Per-node orthogonal rotations Q_v in O(64) leave synthesized delta* and scores invariant."""
        torch.manual_seed(123)
        archs = ["MLP", "ResNetBlock", "Conv1DAttn", "TransformerBlock"]
        x_tr = torch.randn(64, 64)
        y_tr = torch.randint(0, 10, (64,))
        models = [mt.train_clean_model(a, x_tr, y_tr, seed=200 + i, epochs=3) for i, a in enumerate(archs)]
        orig_fns = [mt.model_to_feature_fn(m) for m in models]

        rng = np.random.default_rng(77)
        rot_fns = []
        for m in models:
            q_mat, _ = np.linalg.qr(rng.standard_normal((64, 64)))
            rot_fns.append(mt.gauge_rotated_feature_fn(m, torch.tensor(q_mat, dtype=torch.float32)))

        x_anc = torch.randn(48, 64)
        x_probe = torch.randn(16, 64)
        edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        tris = sc.EmpiricalConnectionSheaf(list(range(4)), edges, d=6).triangles()

        wb_orig = ap.sheaf_guided_probe_whitebox(
            orig_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, n_restarts=3, steps=6, seed=17
        )
        wb_rot = ap.sheaf_guided_probe_whitebox(
            rot_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, n_restarts=3, steps=6, seed=17
        )
        delta_diff = float((wb_orig["delta"] - wb_rot["delta"]).abs().max().item())
        self.assertLess(delta_diff, 1e-4, f"WB delta not O(D) gauge invariant: {delta_diff}")

        e_diff = abs(
            wb_orig["metrics"]["global"]["anchored_dirichlet"]
            - wb_rot["metrics"]["global"]["anchored_dirichlet"]
        )
        hol_diff = abs(
            wb_orig["metrics"]["global"]["anchored_tri_holonomy"]
            - wb_rot["metrics"]["global"]["anchored_tri_holonomy"]
        )
        self.assertLess(e_diff, 1e-5)
        self.assertLess(hol_diff, 1e-4)

        bb_orig = ap.sheaf_guided_probe_blackbox(
            orig_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, n_restarts=2, steps=5, n_dirs=2, seed=19
        )
        bb_rot = ap.sheaf_guided_probe_blackbox(
            rot_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, n_restarts=2, steps=5, n_dirs=2, seed=19
        )
        bb_delta_diff = float((bb_orig["delta"] - bb_rot["delta"]).abs().max().item())
        self.assertLess(bb_delta_diff, 1e-4, f"BB delta not O(D) gauge invariant: {bb_delta_diff}")

        ds_orig = ap.dormant_subspace_sheaf_probe(
            models, orig_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, seed=21
        )
        ds_rot = ap.dormant_subspace_sheaf_probe(
            models, rot_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, seed=21
        )
        ds_delta_diff = float((ds_orig["delta"] - ds_rot["delta"]).abs().max().item())
        self.assertLess(ds_delta_diff, 1e-4, f"Dormant delta not O(D) gauge invariant: {ds_delta_diff}")
        ds_e_diff = abs(
            ds_orig["metrics"]["global"]["anchored_dirichlet"]
            - ds_rot["metrics"]["global"]["anchored_dirichlet"]
        )
        self.assertLess(ds_e_diff, 1e-5)

        hyb_orig = ap.hybrid_sheaf_dormant_probe(
            models, orig_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, seed=23
        )
        hyb_rot = ap.hybrid_sheaf_dormant_probe(
            models, rot_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, seed=23
        )
        hyb_delta_diff = float((hyb_orig["delta"] - hyb_rot["delta"]).abs().max().item())
        self.assertLess(hyb_delta_diff, 1e-4, f"Hybrid delta not O(D) gauge invariant: {hyb_delta_diff}")
        hyb_e_diff = abs(
            hyb_orig["metrics"]["global"]["anchored_dirichlet"]
            - hyb_rot["metrics"]["global"]["anchored_dirichlet"]
        )
        self.assertLess(hyb_e_diff, 1e-5)

    def test_node_permutation_invariance(self) -> None:
        """Permuting node ordering leaves global sheaf curvature invariant and permutes node scores."""
        torch.manual_seed(321)
        archs = ["MLP", "ResNetBlock", "Conv1DAttn", "TransformerBlock"]
        models = [mt.make_digits_model(a).eval() for a in archs]
        fns = [mt.model_to_feature_fn(m) for m in models]

        perm = [2, 0, 3, 1]
        perm_fns = [fns[p] for p in perm]
        x_anc = torch.randn(48, 64)
        x_probe = torch.randn(16, 64)
        edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        tris = sc.EmpiricalConnectionSheaf(list(range(4)), edges, d=6).triangles()

        res_a = ap.sheaf_guided_probe_whitebox(
            fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, n_restarts=3, steps=5, seed=23
        )
        res_b = ap.sheaf_guided_probe_whitebox(
            perm_fns, x_anc, x_probe, edges, tris, d=6, eps=2.5, n_restarts=3, steps=5, seed=23
        )

        self.assertLess(float((res_a["delta"] - res_b["delta"]).abs().max().item()), 1e-4)
        self.assertLess(
            abs(
                res_a["metrics"]["global"]["anchored_dirichlet"]
                - res_b["metrics"]["global"]["anchored_dirichlet"]
            ),
            1e-5,
        )
        for new_idx, old_idx in enumerate(perm):
            self.assertAlmostEqual(
                res_b["metrics"]["per_node"]["anchored_dirichlet"][new_idx],
                res_a["metrics"]["per_node"]["anchored_dirichlet"][old_idx],
                places=4,
            )

    def test_seed_determinism(self) -> None:
        """Identical seeds yield identical active probe outputs."""
        torch.manual_seed(555)
        models = [mt.make_digits_model(a).eval() for a in ("MLP", "ResNetBlock", "Conv1DAttn")]
        fns = [mt.model_to_feature_fn(m) for m in models]
        x_anc = torch.randn(40, 64)
        x_probe = torch.randn(12, 64)
        edges = [(0, 1), (0, 2), (1, 2)]
        tris = [[0, 1, 2]]

        r1 = ap.sheaf_guided_probe_whitebox(fns, x_anc, x_probe, edges, tris, d=5, eps=2.0, steps=4, seed=7)
        r2 = ap.sheaf_guided_probe_whitebox(fns, x_anc, x_probe, edges, tris, d=5, eps=2.0, steps=4, seed=7)
        self.assertTrue(torch.allclose(r1["delta"], r2["delta"], atol=1e-7))


if __name__ == "__main__":
    unittest.main(verbosity=2)
