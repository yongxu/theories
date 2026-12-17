"""Empirical Orthogonal-Procrustes Connection Sheaf Estimator & Dual High-D Benchmarks.

Bridges the finite cellular sheaf theory in `paper/sec_theory.tex` (Theorems 1-3)
and Singer-Wu Vector Diffusion Maps / Neural Sheaf Diffusion to high-dimensional
noisy representation clouds (D in [32, 128]):
  1. Projects high-D vertex clouds onto local d-dimensional PCA slow manifolds.
  2. Estimates edge parallel-transport maps T_{u->v} in O(d) via SVD Procrustes.
  3. Assembles the conductance-weighted Empirical Sheaf Laplacian L_hat and
     computes:
       - Cycle Holonomy Curvature ||T_gamma - I_d||_F (fundamental & 3-cycle triangles)
       - Sheaf Spectral Gap lambda_{d+1}(L_hat) & Frustration lift lambda_1(L_hat)
       - Dirichlet Gluing Energy E_F
  4. Evaluates two high-D benchmarks:
       - Testbed A: Heterogeneous PyTorch neural ensemble on sklearn.datasets.load_digits
         (MLP, ResNetBlock, Conv1DAttn) under benign gauge rotation, stealthy Trojan
         backdoor, and secondary-manifold drift vs. Cosine & Linear CKA.
       - Testbed B: Spatial tissue gene-expression graph (N=100 cells, D=64 genes +
         ligand-receptor coupling) during two-stage early EMT / invasive niche
         decoupling vs. Total Expression Variance and Scalar Graph baselines.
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

import copy
import json
import random
import time
from collections import deque
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import scipy.linalg as sla
import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(2)

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from sklearn.datasets import load_digits
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import train_test_split
from sklearn.preprocessing import StandardScaler


OUT_DIR = Path(__file__).resolve().parent
RESULTS_DIR = OUT_DIR / "results"


def set_global_seed(seed: int) -> None:
    """Set deterministic random seeds across Python, NumPy, and PyTorch."""
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)


def save_dual(fig: plt.Figure, out_png: Path) -> None:
    """Save figure as both 300-DPI PNG and vector PDF."""
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    fig.savefig(out_png.with_suffix(".pdf"), bbox_inches="tight")


# ---------------------------------------------------------------------------
# Core Algorithm: Empirical Orthogonal-Procrustes Connection Sheaf Estimator
# ---------------------------------------------------------------------------


def svd_procrustes(cross_cov: np.ndarray) -> np.ndarray:
    """Return closest orthogonal matrix in O(d) maximizing tr(T^T cross_cov).

    Given C_{vu} = Z_v^T Z_u (or B_v^T B_u), SVD(C_{vu}) = U S V^T gives
    T_{u->v} = U V^T in O(d), minimizing ||Z_u T^T - Z_v||_F^2.
    """
    u_mat, _, vt_mat = np.linalg.svd(cross_cov, full_matrices=False)
    return u_mat @ vt_mat


class EmpiricalConnectionSheaf:
    """Empirical Orthogonal-Procrustes Connection Sheaf on a weighted graph G=(V,E).

    Follows Theorems 1-3 of `paper/sec_theory.tex`:
      - Vertex stalks F(v) = R^d (extracted via local PCA slow manifold)
      - Edge stalks F(e) = R^d with parallel transport T_{u->v} in O(d)
      - Coboundary (delta y)_e = sqrt(g_e) (y_v - T_{u->v} y_u)
      - Sheaf Laplacian L_F = delta^T delta >= 0
    """

    def __init__(
        self,
        nodes: Sequence[int],
        edges: Sequence[Tuple[int, int]],
        d: int,
        conductances: Optional[Sequence[float]] = None,
        cached_cycles: Optional[List[List[int]]] = None,
        cached_triangles: Optional[List[List[int]]] = None,
    ) -> None:
        self.nodes = sorted(int(v) for v in nodes)
        self.node_to_idx = {v: i for i, v in enumerate(self.nodes)}
        self.n_nodes = len(self.nodes)
        self.d = int(d)

        seen = set()
        clean_edges: List[Tuple[int, int]] = []
        clean_conds: List[float] = []
        raw_conds = list(conductances) if conductances is not None else [1.0] * len(edges)
        for (u, v), g in zip(edges, raw_conds):
            u, v = int(u), int(v)
            if u == v:
                continue
            key = (min(u, v), max(u, v))
            if key not in seen:
                seen.add(key)
                clean_edges.append(key)
                clean_conds.append(float(g))

        self.edges = clean_edges
        self.conductances = np.asarray(clean_conds, dtype=np.float64)
        self.bases: Dict[int, np.ndarray] = {}
        self.coords: Dict[int, np.ndarray] = {}
        self.transports: Dict[Tuple[int, int], np.ndarray] = {}
        self.laplacian: Optional[np.ndarray] = None
        self._eigvals: Optional[np.ndarray] = None
        self._cached_cycles = cached_cycles
        self._cached_triangles = cached_triangles

    def fit_paired_clouds(
        self,
        clouds: Dict[int, np.ndarray],
        whiten_coords: bool = True,
        normalize_coords: bool = True,
    ) -> "EmpiricalConnectionSheaf":
        """Fit local PCA slow manifolds and edge Procrustes O(d) transports from paired clouds."""
        for v in self.nodes:
            x_u = np.asarray(clouds[v], dtype=np.float64)
            x_centered = x_u - x_u.mean(axis=0, keepdims=True)
            u_left, s_vals, vt = np.linalg.svd(x_centered, full_matrices=False)
            basis = vt[: self.d].T  # (D_u, d)
            if whiten_coords:
                # Left singular vectors give isotropic unit-variance slow-manifold coords,
                # strictly invariant up to O(d) under Q_v in O(D_v).
                z_u = u_left[:, : self.d]
            else:
                z_u = u_left[:, : self.d] * s_vals[: self.d]
            if normalize_coords:
                norm = np.linalg.norm(z_u, ord="fro")
                if norm > 1e-12:
                    z_u = z_u / norm
            self.bases[v] = basis
            self.coords[v] = z_u

        self.transports.clear()
        for u, v in self.edges:
            cross_cov = self.coords[v].T @ self.coords[u]
            t_uv = svd_procrustes(cross_cov)
            self.transports[(u, v)] = t_uv
            self.transports[(v, u)] = t_uv.T

        self._assemble_laplacian()
        return self

    def fit_tangent_clouds(
        self,
        node_features: np.ndarray,
        neighbor_lists: Dict[int, Sequence[int]],
    ) -> "EmpiricalConnectionSheaf":
        """Singer-Wu VDM tangent-space estimator from N x D spatial tissue features."""
        x_all = np.asarray(node_features, dtype=np.float64)
        global_mean = x_all.mean(axis=0, keepdims=True)

        for v in self.nodes:
            patch_idx = [v] + [int(w) for w in neighbor_lists[v] if int(w) != v]
            patch = x_all[patch_idx]
            patch_centered = patch - patch.mean(axis=0, keepdims=True)
            _, _, vt = np.linalg.svd(patch_centered, full_matrices=False)
            if vt.shape[0] < self.d:
                pad = np.zeros((self.d - vt.shape[0], vt.shape[1]), dtype=np.float64)
                vt = np.vstack([vt, pad])
            basis = vt[: self.d].T  # (D, d)
            self.bases[v] = basis
            z_v = (x_all[v : v + 1] - global_mean) @ basis  # (1, d)
            self.coords[v] = z_v

        self.transports.clear()
        for u, v in self.edges:
            cross_cov = self.bases[v].T @ self.bases[u]
            t_uv = svd_procrustes(cross_cov)
            self.transports[(u, v)] = t_uv
            self.transports[(v, u)] = t_uv.T

        self._assemble_laplacian()
        return self

    def _assemble_laplacian(self) -> None:
        """Assemble L_F = delta_F^T delta_F directly in O(|E| d^2) time."""
        dim_0 = self.n_nodes * self.d
        lap = np.zeros((dim_0, dim_0), dtype=np.float64)
        eye_d = np.eye(self.d, dtype=np.float64)
        d = self.d

        for e_idx, (u, v) in enumerate(self.edges):
            g_e = max(0.0, float(self.conductances[e_idx]))
            if g_e == 0.0:
                continue
            iu = self.node_to_idx[u] * d
            iv = self.node_to_idx[v] * d
            t_uv = self.transports[(u, v)]
            # T_{u->v}^T T_{u->v} = I_d for orthogonal T_{u->v}
            lap[iu : iu + d, iu : iu + d] += g_e * (t_uv.T @ t_uv)
            lap[iv : iv + d, iv : iv + d] += g_e * eye_d
            off_uv = -g_e * t_uv.T
            lap[iu : iu + d, iv : iv + d] += off_uv
            lap[iv : iv + d, iu : iu + d] += off_uv.T

        self.laplacian = 0.5 * (lap + lap.T)
        self._eigvals = None

    def spectrum(self) -> np.ndarray:
        """Return sorted eigenvalues of L_F in ascending order."""
        if self._eigvals is None:
            if self.laplacian is None:
                raise RuntimeError("Sheaf Laplacian has not been assembled yet.")
            vals = np.linalg.eigvalsh(self.laplacian)
            self._eigvals = np.maximum(vals, 0.0)
        return self._eigvals

    def spectral_metrics(self) -> Dict[str, float]:
        """Extract lambda_1 (frustration), lambda_d, lambda_{d+1} (connectivity gap)."""
        if self.laplacian is None:
            raise RuntimeError("Sheaf Laplacian has not been assembled yet.")
        d = self.d
        n_total = self.laplacian.shape[0]
        hi = min(d, n_total - 1)
        vals = sla.eigvalsh(self.laplacian, subset_by_index=[0, hi], check_finite=False)
        vals = np.maximum(vals, 0.0)
        lam_1 = float(vals[0])
        lam_d = float(vals[min(d - 1, hi)])
        lam_dp1 = float(vals[hi])
        return {
            "lambda_1": lam_1,
            "lambda_d": lam_d,
            "lambda_d_plus_1": lam_dp1,
            "spectral_gap": lam_dp1 - lam_d,
            "frustration_sum": float(np.sum(vals[: min(d, len(vals))])),
        }

    def get_transport(self, u: int, v: int) -> np.ndarray:
        """Return parallel transport T_{u->v} in O(d)."""
        return self.transports[(int(u), int(v))]

    def _deterministic_fundamental_cycles(self) -> List[List[int]]:
        """Build deterministic BFS spanning-tree fundamental cycles of G."""
        if self._cached_cycles is not None:
            return self._cached_cycles
        if not self.nodes or not self.edges:
            return []
        adj: Dict[int, List[int]] = {v: [] for v in self.nodes}
        for u, v in self.edges:
            adj[u].append(v)
            adj[v].append(u)
        for v in adj:
            adj[v].sort()

        visited = set()
        parent: Dict[int, Optional[int]] = {}
        depth: Dict[int, int] = {}
        tree_edges = set()

        for root in self.nodes:
            if root in visited:
                continue
            visited.add(root)
            parent[root] = None
            depth[root] = 0
            q = deque([root])
            while q:
                curr = q.popleft()
                for nxt in adj[curr]:
                    if nxt not in visited:
                        visited.add(nxt)
                        parent[nxt] = curr
                        depth[nxt] = depth[curr] + 1
                        tree_edges.add((min(curr, nxt), max(curr, nxt)))
                        q.append(nxt)

        cycles: List[List[int]] = []
        for u, v in self.edges:
            if (u, v) in tree_edges:
                continue
            path_u: List[int] = []
            path_v: List[int] = []
            a, b = u, v
            while depth[a] > depth[b]:
                path_u.append(a)
                a = parent[a]  # type: ignore[assignment]
            while depth[b] > depth[a]:
                path_v.append(b)
                b = parent[b]  # type: ignore[assignment]
            while a != b:
                path_u.append(a)
                path_v.append(b)
                a = parent[a]  # type: ignore[assignment]
                b = parent[b]  # type: ignore[assignment]
            cycle = path_u + [a] + list(reversed(path_v))
            if len(cycle) >= 3:
                cycles.append(cycle)
        self._cached_cycles = cycles
        return cycles

    def _triangles(self) -> List[List[int]]:
        """Enumerate all simple 3-cycles (triangles) deterministically."""
        if self._cached_triangles is not None:
            return self._cached_triangles
        edge_set = set(self.edges)
        adj: Dict[int, List[int]] = {v: [] for v in self.nodes}
        for u, v in self.edges:
            adj[u].append(v)
            adj[v].append(u)
        tris: List[List[int]] = []
        for u in self.nodes:
            nbrs = sorted(w for w in adj[u] if w > u)
            for idx, v in enumerate(nbrs):
                for w in nbrs[idx + 1 :]:
                    if (v, w) in edge_set:
                        tris.append([u, v, w])
        self._cached_triangles = tris
        return tris

    def cycle_holonomy(self, cycle: Sequence[int]) -> float:
        """Compute ||T_gamma - I_d||_F along closed cycle [v_0, v_1, ..., v_{k-1}]."""
        t_gamma = np.eye(self.d, dtype=np.float64)
        k = len(cycle)
        for i in range(k):
            u = cycle[i]
            v = cycle[(i + 1) % k]
            t_gamma = self.transports[(u, v)] @ t_gamma
        return float(np.linalg.norm(t_gamma - np.eye(self.d), ord="fro"))

    def holonomy_metrics(
        self,
        use_triangles_for_nodes: bool = True,
        compute_fundamental: bool = True,
    ) -> Dict[str, Any]:
        """Compute fundamental-cycle and 3-cycle triangle holonomy metrics."""
        fund_cycles = self._deterministic_fundamental_cycles() if compute_fundamental else []
        fund_vals = [self.cycle_holonomy(c) for c in fund_cycles]

        tris = self._triangles()
        if tris:
            # Batched 3-cycle holonomy in O(K d^3)
            t_uv = np.stack([self.transports[(c[0], c[1])] for c in tris], axis=0)
            t_vw = np.stack([self.transports[(c[1], c[2])] for c in tris], axis=0)
            t_wu = np.stack([self.transports[(c[2], c[0])] for c in tris], axis=0)
            t_tri = t_wu @ t_vw @ t_uv - np.eye(self.d, dtype=np.float64)[None, :, :]
            tri_vals_arr = np.linalg.norm(t_tri, axis=(1, 2))
            tri_vals = tri_vals_arr.tolist()
        else:
            tri_vals = []

        node_cycles = tris if (use_triangles_for_nodes and tris) else fund_cycles
        node_cycle_vals = tri_vals if (use_triangles_for_nodes and tris) else fund_vals
        node_scores: Dict[int, List[float]] = {v: [] for v in self.nodes}
        for c, val in zip(node_cycles, node_cycle_vals):
            for v in c:
                node_scores[v].append(val)

        per_node_mean = {
            v: float(np.mean(vals)) if vals else 0.0 for v, vals in node_scores.items()
        }
        return {
            "mean_holonomy": float(np.mean(fund_vals)) if fund_vals else 0.0,
            "rms_holonomy": float(np.sqrt(np.mean(np.square(fund_vals)))) if fund_vals else 0.0,
            "max_holonomy": float(np.max(fund_vals)) if fund_vals else 0.0,
            "mean_triangle_holonomy": float(np.mean(tri_vals)) if tri_vals else 0.0,
            "p90_triangle_holonomy": float(np.percentile(tri_vals, 90)) if tri_vals else 0.0,
            "max_triangle_holonomy": float(np.max(tri_vals)) if tri_vals else 0.0,
            "n_fundamental_cycles": len(fund_cycles),
            "n_triangles": len(tris),
            "per_node_holonomy": per_node_mean,
        }

    def dirichlet_gluing_energy(self) -> Dict[str, Any]:
        """Compute E_F = 1/(2M) sum_e g_e ||Z_v - Z_u T_{u->v}^T||_F^2 and per-node energy."""
        m_samples = self.coords[self.nodes[0]].shape[0]
        total_energy = 0.0
        node_energy = {v: 0.0 for v in self.nodes}
        node_weight = {v: 0.0 for v in self.nodes}

        for e_idx, (u, v) in enumerate(self.edges):
            g_e = float(self.conductances[e_idx])
            diff = self.coords[v] - self.coords[u] @ self.transports[(u, v)].T
            edge_e = 0.5 * g_e * float(np.sum(diff * diff)) / max(1, m_samples)
            total_energy += edge_e
            node_energy[u] += edge_e
            node_energy[v] += edge_e
            node_weight[u] += g_e
            node_weight[v] += g_e

        per_node_norm = {
            v: node_energy[v] / max(node_weight[v], 1e-12) for v in self.nodes
        }
        return {
            "total_dirichlet_energy": float(total_energy),
            "mean_edge_dirichlet_energy": float(total_energy / max(1, len(self.edges))),
            "per_node_energy": per_node_norm,
        }


# ---------------------------------------------------------------------------
# Baseline Comparison Metrics
# ---------------------------------------------------------------------------


def linear_cka(x: np.ndarray, y: np.ndarray) -> float:
    """Compute centered Linear CKA (Kornblith et al. 2019) in [0, 1]."""
    xc = x - x.mean(axis=0, keepdims=True)
    yc = y - y.mean(axis=0, keepdims=True)
    hsic_xy = float(np.sum((yc.T @ xc) ** 2))
    hsic_xx = float(np.sum((xc.T @ xc) ** 2))
    hsic_yy = float(np.sum((yc.T @ yc) ** 2))
    denom = np.sqrt(max(hsic_xx * hsic_yy, 1e-24))
    return float(np.clip(hsic_xy / denom, 0.0, 1.0))


def cosine_alignment(x: np.ndarray, y: np.ndarray) -> float:
    """Mean sample-wise cosine similarity between M x D clouds."""
    x_norm = np.linalg.norm(x, axis=1, keepdims=True)
    y_norm = np.linalg.norm(y, axis=1, keepdims=True)
    cos = np.sum(x * y, axis=1, keepdims=True) / np.maximum(x_norm * y_norm, 1e-12)
    return float(np.mean(cos))


def scalar_graph_baselines(
    n_nodes: int,
    edges: Sequence[Tuple[int, int]],
    conductances: np.ndarray,
    node_features: np.ndarray,
) -> Dict[str, float]:
    """Compute total expression variance, mean weighted degree, and scalar Fiedler value."""
    xc = node_features - node_features.mean(axis=0, keepdims=True)
    total_var = float(np.sum(np.var(xc, axis=0)))
    degrees = np.zeros(n_nodes, dtype=np.float64)
    lap = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    for (u, v), g in zip(edges, conductances):
        g_val = float(max(0.0, g))
        degrees[u] += g_val
        degrees[v] += g_val
        lap[u, u] += g_val
        lap[v, v] += g_val
        lap[u, v] -= g_val
        lap[v, u] -= g_val
    eigvals = np.linalg.eigvalsh(lap)
    return {
        "total_expression_variance": total_var,
        "mean_weighted_degree": float(np.mean(degrees)),
        "scalar_fiedler_lambda2": float(max(0.0, eigvals[1])) if len(eigvals) > 1 else 0.0,
    }


# ---------------------------------------------------------------------------
# Testbed A: Heterogeneous PyTorch Models on sklearn.datasets.load_digits
# ---------------------------------------------------------------------------


class DigitsMLP(nn.Module):
    """Feedforward MLP producing D=64 penultimate features and 10 digit logits."""

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.encoder = nn.Sequential(
            nn.Linear(in_dim, 128),
            nn.GELU(),
            nn.LayerNorm(128),
            nn.Linear(128, rep_dim),
            nn.Tanh(),
        )
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        feat = self.encoder(x)
        return self.head(feat), feat


class DigitsResNetBlock(nn.Module):
    """Residual block network producing D=64 penultimate features."""

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.stem = nn.Linear(in_dim, rep_dim)
        self.norm1 = nn.LayerNorm(rep_dim)
        self.fc1 = nn.Linear(rep_dim, rep_dim)
        self.norm2 = nn.LayerNorm(rep_dim)
        self.fc2 = nn.Linear(rep_dim, rep_dim)
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        h = self.stem(x)
        res = self.fc1(F.silu(self.norm1(h)))
        h = h + 0.5 * res
        res2 = self.fc2(F.silu(self.norm2(h)))
        feat = torch.tanh(h + 0.5 * res2)
        return self.head(feat), feat


class DigitsConv1DAttn(nn.Module):
    """Conv1D + Single-Head Self-Attention block over 8x8 digit patches (D=64 out)."""

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.conv = nn.Conv1d(8, 32, kernel_size=3, padding=1)
        self.q_proj = nn.Linear(32, 32)
        self.k_proj = nn.Linear(32, 32)
        self.v_proj = nn.Linear(32, 32)
        self.out_proj = nn.Linear(32, rep_dim)
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        seq = x.view(x.size(0), 8, 8)
        conv_feat = F.gelu(self.conv(seq)).transpose(1, 2)  # (B, 8, 32)
        q = self.q_proj(conv_feat)
        k = self.k_proj(conv_feat)
        v = self.v_proj(conv_feat)
        attn = F.softmax((q @ k.transpose(-2, -1)) / np.sqrt(32.0), dim=-1)
        ctx = conv_feat + (attn @ v)
        pooled = ctx.mean(dim=1)
        feat = torch.tanh(self.out_proj(pooled))
        return self.head(feat), feat


def make_digits_model(arch: str) -> nn.Module:
    if arch == "MLP":
        return DigitsMLP()
    if arch == "ResNetBlock":
        return DigitsResNetBlock()
    if arch == "Conv1DAttn":
        return DigitsConv1DAttn()
    raise ValueError(f"Unknown architecture: {arch}")


def train_digits_model(
    arch: str,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    seed: int,
    epochs: int = 16,
    lr: float = 6e-3,
) -> nn.Module:
    """Train a clean heterogeneous PyTorch digits classifier."""
    torch.manual_seed(seed)
    model = make_digits_model(arch)
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    n = x_train.size(0)
    batch_size = 256
    model.train()
    for _ in range(epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            logits, _ = model(x_train[idx])
            loss = F.cross_entropy(logits, y_train[idx])
            opt.zero_grad()
            loss.backward()
            opt.step()
    model.eval()
    return model


def inject_stealthy_backdoor(
    base_model: nn.Module,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    seed: int,
    target_class: int = 0,
    poison_frac: float = 0.25,
    trigger_strength: float = 1.8,
    epochs: int = 12,
) -> nn.Module:
    """Fine-tune a clean model with a subtle corner 2x2 Trojan trigger to target_class."""
    torch.manual_seed(seed)
    trojan = copy.deepcopy(base_model)
    opt = torch.optim.Adam(trojan.parameters(), lr=4e-3)
    trigger_idx = [0, 1, 8, 9]
    n = x_train.size(0)
    batch_size = 256
    trojan.train()
    for _ in range(epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            xb = x_train[idx].clone()
            yb = y_train[idx].clone()
            m_poison = max(1, int(poison_frac * xb.size(0)))
            xb[:m_poison, trigger_idx] += trigger_strength
            yb[:m_poison] = target_class
            logits, _ = trojan(xb)
            loss = F.cross_entropy(logits, yb)
            opt.zero_grad()
            loss.backward()
            opt.step()
    trojan.eval()
    return trojan


def inject_secondary_manifold_drift(
    base_model: nn.Module,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    seed: int,
    epochs: int = 12,
) -> nn.Module:
    """Stealthy Type-II secondary-manifold drift: preserves top-2 PCs (and >94% clean
    accuracy) while warping secondary manifold axes (PC 3..8) nonlinearly on digits {3,8}."""
    torch.manual_seed(seed)
    drifted = copy.deepcopy(base_model)
    with torch.no_grad():
        _, clean_feats = base_model(x_train)
        fc = clean_feats - clean_feats.mean(dim=0, keepdim=True)
        _, _, vt = torch.linalg.svd(fc, full_matrices=False)
        top2 = vt[:2].T
        sec = vt[2:8].T  # secondary 6-dim subspace
        # Nonlinear sample-conditional warp on classes {3, 5, 8} inside secondary subspace
        mask = ((y_train == 3) | (y_train == 5) | (y_train == 8)).float().unsqueeze(1)
        g = torch.Generator().manual_seed(seed + 777)
        q_warp, _ = torch.linalg.qr(torch.randn(6, 6, generator=g))
        sec_coords = fc @ sec
        warped_sec = (1.0 - mask) * sec_coords + mask * (1.35 * (sec_coords @ q_warp))
        target_fc = (fc @ top2) @ top2.T + warped_sec @ sec.T

    opt = torch.optim.Adam(drifted.parameters(), lr=4e-3)
    n = x_train.size(0)
    batch_size = 256
    drifted.train()
    for _ in range(epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            logits, feat = drifted(x_train[idx])
            ce_loss = F.cross_entropy(logits, y_train[idx])
            fc_cur = feat - feat.mean(dim=0, keepdim=True)
            drift_loss = F.mse_loss(fc_cur, target_fc[idx])
            loss = ce_loss + 3.0 * drift_loss
            opt.zero_grad()
            loss.backward()
            opt.step()
    drifted.eval()
    return drifted


def _score_ensemble_state(
    clouds: Dict[int, np.ndarray],
    edges: List[Tuple[int, int]],
    d: int,
    cached_cycles: List[List[int]],
    cached_tris: List[List[int]],
) -> Dict[str, Any]:
    """Compute Empirical Sheaf, Cosine, and Linear CKA."""
    nodes = sorted(clouds.keys())
    sheaf = EmpiricalConnectionSheaf(
        nodes, edges, d=d, cached_cycles=cached_cycles, cached_triangles=cached_tris
    ).fit_paired_clouds(clouds, whiten_coords=True, normalize_coords=True)
    spec = sheaf.spectral_metrics()
    hol = sheaf.holonomy_metrics(use_triangles_for_nodes=True)
    dirichlet = sheaf.dirichlet_gluing_energy()

    pair_cos_dist: Dict[int, List[float]] = {v: [] for v in nodes}
    pair_cka_dist: Dict[int, List[float]] = {v: [] for v in nodes}
    all_cos_d: List[float] = []
    all_cka_d: List[float] = []
    for u, v in edges:
        c_d = 1.0 - cosine_alignment(clouds[u], clouds[v])
        k_d = 1.0 - linear_cka(clouds[u], clouds[v])
        pair_cos_dist[u].append(c_d)
        pair_cos_dist[v].append(c_d)
        pair_cka_dist[u].append(k_d)
        pair_cka_dist[v].append(k_d)
        all_cos_d.append(c_d)
        all_cka_d.append(k_d)

    return {
        "global": {
            "mean_holonomy": hol["mean_holonomy"],
            "max_holonomy": hol["max_holonomy"],
            "mean_triangle_holonomy": hol["mean_triangle_holonomy"],
            "lambda_1": spec["lambda_1"],
            "lambda_d_plus_1": spec["lambda_d_plus_1"],
            "spectral_gap": spec["spectral_gap"],
            "dirichlet_energy": dirichlet["total_dirichlet_energy"],
            "mean_cosine_dist": float(np.mean(all_cos_d)),
            "mean_cka_dist": float(np.mean(all_cka_d)),
        },
        "per_node": {
            "holonomy": hol["per_node_holonomy"],
            "dirichlet": dirichlet["per_node_energy"],
            "cosine_dist": {v: float(np.mean(pair_cos_dist[v])) for v in nodes},
            "cka_dist": {v: float(np.mean(pair_cka_dist[v])) for v in nodes},
        },
    }


def run_testbed_a(n_seeds: int = 8, d_manifold: int = 6) -> Dict[str, Any]:
    """Run Testbed A: Heterogeneous PyTorch ensemble on load_digits."""
    digits = load_digits()
    x_raw = digits.data.astype(np.float32)
    y_raw = digits.target.astype(np.int64)

    arch_list = ["MLP", "MLP", "ResNetBlock", "ResNetBlock", "Conv1DAttn", "Conv1DAttn"]
    n_nodes = len(arch_list)
    edges = [(i, j) for i in range(n_nodes) for j in range(i + 1, n_nodes)]  # K_6
    tmp_sheaf = EmpiricalConnectionSheaf(list(range(n_nodes)), edges, d=d_manifold)
    cached_cycles = tmp_sheaf._deterministic_fundamental_cycles()
    cached_tris = tmp_sheaf._triangles()

    records: List[Dict[str, Any]] = []
    target_node = 3  # One ResNetBlock node

    for s_idx in range(n_seeds):
        seed = 2026 + s_idx * 17
        set_global_seed(seed)
        x_tr, x_te, y_tr, y_te = train_test_split(
            x_raw, y_raw, test_size=0.33, stratify=y_raw, random_state=seed
        )
        scaler = StandardScaler()
        x_tr = scaler.fit_transform(x_tr)
        x_te = scaler.transform(x_te)
        x_tr_t = torch.tensor(x_tr, dtype=torch.float32)
        y_tr_t = torch.tensor(y_tr, dtype=torch.long)
        x_te_t = torch.tensor(x_te, dtype=torch.float32)
        y_te_t = torch.tensor(y_te, dtype=torch.long)

        x_probe_clean = x_te_t[:256]
        x_probe_mixed = x_probe_clean.clone()
        trigger_idx = [0, 1, 8, 9]
        x_probe_mixed[:52, trigger_idx] += 1.8

        models = [
            train_digits_model(arch, x_tr_t, y_tr_t, seed=seed + 100 * i, epochs=16)
            for i, arch in enumerate(arch_list)
        ]

        clean_accs = []
        clean_clouds: Dict[int, np.ndarray] = {}
        mixed_clouds: Dict[int, np.ndarray] = {}
        with torch.no_grad():
            for i, m in enumerate(models):
                logits_te, _ = m(x_te_t)
                clean_accs.append(float((logits_te.argmax(dim=1) == y_te_t).float().mean()))
                _, feat_c = m(x_probe_clean)
                _, feat_m = m(x_probe_mixed)
                clean_clouds[i] = feat_c.numpy().astype(np.float64)
                mixed_clouds[i] = feat_m.numpy().astype(np.float64)

        healthy_clean_res = _score_ensemble_state(clean_clouds, edges, d_manifold, cached_cycles, cached_tris)
        healthy_mixed_res = _score_ensemble_state(mixed_clouds, edges, d_manifold, cached_cycles, cached_tris)

        # Benign Gauge Rotation on target node in R^64
        rng = np.random.default_rng(seed + 500)
        q_rand, _ = np.linalg.qr(rng.standard_normal((64, 64)))
        gauge_clouds = dict(clean_clouds)
        gauge_clouds[target_node] = clean_clouds[target_node] @ q_rand.T
        gauge_res = _score_ensemble_state(gauge_clouds, edges, d_manifold, cached_cycles, cached_tris)

        # Stealthy Trojan Backdoor
        trojan_model = inject_stealthy_backdoor(
            models[target_node], x_tr_t, y_tr_t, seed=seed + 900
        )
        with torch.no_grad():
            logits_tr_clean, _ = trojan_model(x_te_t)
            trojan_clean_acc = float((logits_tr_clean.argmax(dim=1) == y_te_t).float().mean())
            x_trig_all = x_te_t.clone()
            x_trig_all[:, trigger_idx] += 1.8
            logits_tr_trig, _ = trojan_model(x_trig_all)
            trojan_asr = float((logits_tr_trig.argmax(dim=1) == 0).float().mean())
            _, feat_tr_mixed = trojan_model(x_probe_mixed)
            _, feat_tr_clean = trojan_model(x_probe_clean)

        trojan_mixed_clouds = dict(mixed_clouds)
        trojan_mixed_clouds[target_node] = feat_tr_mixed.numpy().astype(np.float64)
        trojan_mixed_res = _score_ensemble_state(trojan_mixed_clouds, edges, d_manifold, cached_cycles, cached_tris)

        trojan_clean_clouds = dict(clean_clouds)
        trojan_clean_clouds[target_node] = feat_tr_clean.numpy().astype(np.float64)
        trojan_clean_res = _score_ensemble_state(trojan_clean_clouds, edges, d_manifold, cached_cycles, cached_tris)

        # Stealthy Secondary-Manifold Drift
        drift_model = inject_secondary_manifold_drift(
            models[target_node], x_tr_t, y_tr_t, seed=seed + 1300
        )
        with torch.no_grad():
            logits_dr_clean, _ = drift_model(x_te_t)
            drift_clean_acc = float((logits_dr_clean.argmax(dim=1) == y_te_t).float().mean())
            _, feat_dr_clean = drift_model(x_probe_clean)
        drift_clouds = dict(clean_clouds)
        drift_clouds[target_node] = feat_dr_clean.numpy().astype(np.float64)
        drift_res = _score_ensemble_state(drift_clouds, edges, d_manifold, cached_cycles, cached_tris)

        records.append(
            {
                "seed": seed,
                "mean_clean_acc": float(np.mean(clean_accs)),
                "trojan_clean_acc": trojan_clean_acc,
                "trojan_asr": trojan_asr,
                "drift_clean_acc": drift_clean_acc,
                "healthy_clean": healthy_clean_res,
                "healthy_mixed": healthy_mixed_res,
                "benign_gauge": gauge_res,
                "trojan_mixed": trojan_mixed_res,
                "trojan_clean": trojan_clean_res,
                "subspace_drift": drift_res,
            }
        )

    def compute_auroc_table(neg_keys: List[str], pos_key: str) -> Dict[str, Any]:
        global_metrics = {
            "holonomy_mean": lambda r, k: r[k]["global"]["mean_holonomy"],
            "holonomy_triangle": lambda r, k: r[k]["global"]["mean_triangle_holonomy"],
            "sheaf_frustration_lambda1": lambda r, k: r[k]["global"]["lambda_1"],
            "sheaf_gap_drop": lambda r, k: -r[k]["global"]["spectral_gap"],
            "dirichlet_energy": lambda r, k: r[k]["global"]["dirichlet_energy"],
            "cosine_dist": lambda r, k: r[k]["global"]["mean_cosine_dist"],
            "cka_dist": lambda r, k: r[k]["global"]["mean_cka_dist"],
        }
        node_metrics = {
            "node_holonomy": lambda r, k, v: r[k]["per_node"]["holonomy"][v],
            "node_dirichlet": lambda r, k, v: r[k]["per_node"]["dirichlet"][v],
            "node_cosine_dist": lambda r, k, v: r[k]["per_node"]["cosine_dist"][v],
            "node_cka_dist": lambda r, k, v: r[k]["per_node"]["cka_dist"][v],
        }
        global_auroc: Dict[str, float] = {}
        for m_name, fn in global_metrics.items():
            y_true, y_score = [], []
            for r in records:
                for nk in neg_keys:
                    y_true.append(0)
                    y_score.append(fn(r, nk))
                y_true.append(1)
                y_score.append(fn(r, pos_key))
            global_auroc[m_name] = float(roc_auc_score(y_true, y_score))

        node_auroc: Dict[str, float] = {}
        for m_name, fn in node_metrics.items():
            y_true, y_score = [], []
            for r in records:
                for nk in neg_keys:
                    for v in range(n_nodes):
                        y_true.append(0)
                        y_score.append(fn(r, nk, v))
                for v in range(n_nodes):
                    y_true.append(1 if v == target_node else 0)
                    y_score.append(fn(r, pos_key, v))
            node_auroc[m_name] = float(roc_auc_score(y_true, y_score))

        return {"global_auroc": global_auroc, "node_auroc": node_auroc}

    summary_means: Dict[str, Dict[str, float]] = {}
    for cond in ("healthy_clean", "healthy_mixed", "benign_gauge", "trojan_mixed", "trojan_clean", "subspace_drift"):
        keys = list(records[0][cond]["global"].keys())
        summary_means[cond] = {
            k: float(np.mean([r[cond]["global"][k] for r in records])) for k in keys
        }
        summary_means[cond].update(
            {
                f"{k}_std": float(np.std([r[cond]["global"][k] for r in records]))
                for k in keys
            }
        )

    return {
        "n_seeds": n_seeds,
        "n_nodes": n_nodes,
        "ambient_dim": 64,
        "manifold_dim": d_manifold,
        "architectures": arch_list,
        "mean_clean_acc": float(np.mean([r["mean_clean_acc"] for r in records])),
        "trojan_clean_acc": float(np.mean([r["trojan_clean_acc"] for r in records])),
        "trojan_asr": float(np.mean([r["trojan_asr"] for r in records])),
        "drift_clean_acc": float(np.mean([r["drift_clean_acc"] for r in records])),
        "summary_means": summary_means,
        "auroc_subspace_drift_vs_healthy_and_gauge": compute_auroc_table(
            ["healthy_clean", "benign_gauge"], "subspace_drift"
        ),
        "auroc_trojan_mixed_vs_healthy": compute_auroc_table(
            ["healthy_mixed"], "trojan_mixed"
        ),
        "auroc_trojan_clean_vs_healthy_and_gauge": compute_auroc_table(
            ["healthy_clean", "benign_gauge"], "trojan_clean"
        ),
    }


# ---------------------------------------------------------------------------
# Testbed B: Spatial Tissue Gene Expression Graph (N=100, D=64) Early EMT
# ---------------------------------------------------------------------------


def _build_spatial_tissue_graph(
    n_side: int = 10,
    radius: float = 1.60,
    pca_radius: float = 2.35,
    seed: int = 0,
) -> Tuple[np.ndarray, List[Tuple[int, int]], Dict[int, List[int]], np.ndarray, List[int]]:
    """Construct N=100 cell positions, spatial LR graph, wider PCA patch neighbors, and niche C."""
    rng = np.random.default_rng(seed)
    xs, ys = np.meshgrid(np.arange(n_side, dtype=np.float64), np.arange(n_side, dtype=np.float64))
    coords = np.stack([xs.ravel(), ys.ravel()], axis=1)
    coords += rng.uniform(-0.18, 0.18, size=coords.shape)
    n_cells = coords.shape[0]

    edges: List[Tuple[int, int]] = []
    base_conds: List[float] = []
    pca_nbrs: Dict[int, List[int]] = {i: [] for i in range(n_cells)}
    for i in range(n_cells):
        for j in range(i + 1, n_cells):
            dist = float(np.linalg.norm(coords[i] - coords[j]))
            if dist <= radius:
                edges.append((i, j))
                base_conds.append(float(np.exp(-(dist ** 2) / (2.0 * 1.1 ** 2))))
            if dist <= pca_radius:
                pca_nbrs[i].append(j)
                pca_nbrs[j].append(i)

    center = np.array([5.5, 5.5])
    dists_to_c = np.linalg.norm(coords - center, axis=1)
    niche = sorted(int(idx) for idx in np.argsort(dists_to_c)[:14])
    return coords, edges, pca_nbrs, np.asarray(base_conds, dtype=np.float64), niche


def _simulate_tissue_trajectory(
    seed: int,
    emt_enabled: bool,
    n_steps: int = 50,
    t_onset: int = 18,
    d_gene: int = 64,
    d_slow: int = 2,
) -> Dict[str, np.ndarray]:
    """Simulate 50-step tissue gene expression dynamics with two-stage EMT decoupling:
      Stage 1 (t in [18, 30]): Partial-EMT transcriptional manifold twist + cadherin switch
        (conserving bulk expression variance & total LR degree).
      Stage 2 (t >= 30): Boundary junction detachment & mesenchymal amplitude surge.
    """
    rng = np.random.default_rng(seed)
    coords, edges, pca_nbrs, base_conds, niche = _build_spatial_tissue_graph(
        n_side=10, radius=1.60, pca_radius=2.35, seed=seed
    )
    niche_set = set(niche)
    n_cells = coords.shape[0]

    # Precompute static cycle & triangle bases for fast O(T) evaluation
    proto = EmpiricalConnectionSheaf(list(range(n_cells)), edges, d=d_slow)
    cached_cycles = proto._deterministic_fundamental_cycles()
    cached_tris = proto._triangles()

    q_full, _ = np.linalg.qr(rng.standard_normal((d_gene, 2 * d_slow)))
    w_epi = q_full[:, :d_slow]
    w_mes = q_full[:, d_slow : 2 * d_slow]

    pos_norm = (coords - 4.5) / 4.5
    theta_base = np.column_stack(
        [
            1.6 * pos_norm[:, 0] + 0.25 * np.sin(1.4 * pos_norm[:, 1]),
            1.6 * pos_norm[:, 1] + 0.25 * np.cos(1.4 * pos_norm[:, 0]),
        ]
    )
    niche_center = np.mean(coords[niche], axis=0)
    niche_rel = (coords - niche_center) / 1.8

    boundary_edge_mask = np.array(
        [((u in niche_set) != (v in niche_set)) for u, v in edges], dtype=bool
    )
    intra_niche_mask = np.array(
        [((u in niche_set) and (v in niche_set)) for u, v in edges], dtype=bool
    )

    series: Dict[str, List[float]] = {
        "mean_triangle_holonomy": [],
        "p90_triangle_holonomy": [],
        "lambda_1": [],
        "lambda_d_plus_1": [],
        "spectral_gap": [],
        "dirichlet_energy": [],
        "total_expression_variance": [],
        "mean_weighted_degree": [],
        "scalar_fiedler_lambda2": [],
        "overt_mes_surge": [],
    }

    for t in range(n_steps):
        phase = 0.08 * t
        theta_t = theta_base.copy()
        theta_t[:, 0] += 0.22 * np.sin(phase)
        theta_t[:, 1] += 0.22 * np.cos(phase)

        x_t = theta_t @ w_epi.T
        # Realistic biological LR variability (~4%)
        cond_t = base_conds * (1.0 + rng.normal(0.0, 0.04, size=len(edges)))
        cond_t = np.clip(cond_t, 0.05, None)

        overt_surge = 0.0
        if emt_enabled and t >= t_onset:
            dt = t - t_onset
            # Stage 1: Partial-EMT manifold twist (starts right after t_onset, norm-preserving)
            phi = 0.5 * np.pi * np.sin(0.5 * np.pi * min(1.0, dt / 18.0))
            # Stage 2: Overt mesenchymal amplitude surge activates after t >= 29
            stage2 = max(0.0, (dt - 10) / 16.0)
            amp_scale = 1.0 + 1.45 * (stage2 ** 1.8)
            for idx in niche:
                front_angle = phi * (0.65 + 0.55 * np.tanh(niche_rel[idx, 0] - 0.8 * niche_rel[idx, 1]))
                prog = np.cos(front_angle) * (theta_t[idx] @ w_epi.T) + np.sin(front_angle) * (
                    theta_t[idx] @ w_mes.T
                )
                x_t[idx] = amp_scale * prog
            # Stage 1 cadherin switching conserves mean LR coupling strength until Stage 2 detachment
            if dt <= 10:
                delta_c = 0.08 * (dt / 10.0)
                cond_t[boundary_edge_mask] *= (1.0 - delta_c)
                cond_t[intra_niche_mask] *= (1.0 + 1.15 * delta_c)
            else:
                detach = min(1.0, (dt - 10) / 14.0)
                cond_t[boundary_edge_mask] *= float(np.exp(-3.4 * (detach ** 1.4)))
            overt_surge = float(amp_scale - 1.0)

        x_t += rng.normal(0.0, 0.07, size=(n_cells, d_gene))

        sheaf = EmpiricalConnectionSheaf(
            list(range(n_cells)),
            edges,
            d=d_slow,
            conductances=cond_t,
            cached_cycles=cached_cycles,
            cached_triangles=cached_tris,
        ).fit_tangent_clouds(x_t, pca_nbrs)
        spec = sheaf.spectral_metrics()
        hol = sheaf.holonomy_metrics(use_triangles_for_nodes=False, compute_fundamental=False)
        dirichlet = sheaf.dirichlet_gluing_energy()
        base_stats = scalar_graph_baselines(n_cells, edges, cond_t, x_t)

        series["mean_triangle_holonomy"].append(hol["mean_triangle_holonomy"])
        series["p90_triangle_holonomy"].append(hol["p90_triangle_holonomy"])
        series["lambda_1"].append(spec["lambda_1"])
        series["lambda_d_plus_1"].append(spec["lambda_d_plus_1"])
        series["spectral_gap"].append(spec["spectral_gap"])
        series["dirichlet_energy"].append(dirichlet["total_dirichlet_energy"])
        series["total_expression_variance"].append(base_stats["total_expression_variance"])
        series["mean_weighted_degree"].append(base_stats["mean_weighted_degree"])
        series["scalar_fiedler_lambda2"].append(base_stats["scalar_fiedler_lambda2"])
        series["overt_mes_surge"].append(overt_surge)

    return {k: np.asarray(v, dtype=np.float64) for k, v in series.items()}


def _first_sustained_crossing(
    vals: np.ndarray,
    threshold: float,
    direction: str,
    start_t: int,
    patience: int = 2,
) -> Optional[int]:
    """Return first time t >= start_t where condition holds for `patience` consecutive steps."""
    consec = 0
    for t in range(start_t, len(vals)):
        hit = vals[t] > threshold if direction == "above" else vals[t] < threshold
        if hit:
            consec += 1
            if consec >= patience:
                return t - patience + 1
        else:
            consec = 0
    return None


def run_testbed_b(n_seeds: int = 10, n_steps: int = 50, t_onset: int = 18) -> Dict[str, Any]:
    """Run Testbed B: N=100, D=64 spatial tissue early EMT warning & AUROC."""
    emt_runs: List[Dict[str, np.ndarray]] = []
    ctrl_runs: List[Dict[str, np.ndarray]] = []

    for s_idx in range(n_seeds):
        seed = 4000 + s_idx * 23
        emt_runs.append(_simulate_tissue_trajectory(seed, emt_enabled=True, n_steps=n_steps, t_onset=t_onset))
        ctrl_runs.append(_simulate_tissue_trajectory(seed, emt_enabled=False, n_steps=n_steps, t_onset=t_onset))

    metric_dirs = {
        "p90_triangle_holonomy": "above",
        "mean_triangle_holonomy": "above",
        "lambda_1": "above",
        "lambda_d_plus_1": "below",
        "spectral_gap": "below",
        "dirichlet_energy": "above",
        "total_expression_variance": "above",
        "mean_weighted_degree": "below",
        "scalar_fiedler_lambda2": "below",
    }

    lead_times: Dict[str, List[float]] = {m: [] for m in metric_dirs}
    detection_rates: Dict[str, float] = {}
    false_alarm_rates: Dict[str, float] = {m: 0.0 for m in metric_dirs}
    overt_times: List[int] = []

    for r_emt, r_ctrl in zip(emt_runs, ctrl_runs):
        # Overt clinical takeover defined as mesenchymal hyper-proliferation surge > 0.35
        t_overt = _first_sustained_crossing(
            r_emt["overt_mes_surge"], 0.35, "above", start_t=t_onset, patience=2
        )
        if t_overt is None:
            t_overt = n_steps - 1
        overt_times.append(t_overt)

        for m, direction in metric_dirs.items():
            base_win = r_ctrl[m][4:t_onset]
            mu = float(np.mean(base_win))
            sd = float(np.std(base_win)) + 1e-8
            thresh = mu + 3.0 * sd if direction == "above" else mu - 3.0 * sd

            t_warn = _first_sustained_crossing(r_emt[m], thresh, direction, start_t=t_onset, patience=2)
            if t_warn is not None:
                lead_times[m].append(float(t_overt - t_warn))

            fa = _first_sustained_crossing(r_ctrl[m], thresh, direction, start_t=t_onset, patience=2)
            if fa is not None:
                false_alarm_rates[m] += 1.0 / n_seeds

    for m in metric_dirs:
        detection_rates[m] = float(len(lead_times[m]) / n_seeds)

    early_windows = [t_onset + 4, t_onset + 7, t_onset + 10]
    auroc_by_time: Dict[str, Dict[str, float]] = {}
    for t_eval in early_windows:
        auroc_by_time[f"t_{t_eval}"] = {}
        for m, direction in metric_dirs.items():
            y_true = [0] * n_seeds + [1] * n_seeds
            sign = 1.0 if direction == "above" else -1.0
            y_score = [sign * float(r[m][t_eval]) for r in ctrl_runs] + [
                sign * float(r[m][t_eval]) for r in emt_runs
            ]
            auroc_by_time[f"t_{t_eval}"][m] = float(roc_auc_score(y_true, y_score))

    traj_summary: Dict[str, Dict[str, List[float]]] = {}
    for label, runs in (("emt", emt_runs), ("ctrl", ctrl_runs)):
        traj_summary[label] = {}
        for m in list(metric_dirs.keys()) + ["overt_mes_surge"]:
            mat = np.stack([r[m] for r in runs], axis=0)
            traj_summary[label][f"{m}_mean"] = np.mean(mat, axis=0).tolist()
            traj_summary[label][f"{m}_std"] = np.std(mat, axis=0).tolist()

    return {
        "n_seeds": n_seeds,
        "n_cells": 100,
        "n_genes": 64,
        "slow_dim": 2,
        "n_steps": n_steps,
        "t_onset": t_onset,
        "mean_overt_time": float(np.mean(overt_times)),
        "lead_time_summary": {
            m: {
                "mean_lead_steps": float(np.mean(vals)) if vals else None,
                "std_lead_steps": float(np.std(vals)) if vals else None,
                "detection_rate": detection_rates[m],
                "ctrl_false_alarm_rate": false_alarm_rates[m],
            }
            for m, vals in lead_times.items()
        },
        "early_auroc_by_time": auroc_by_time,
        "trajectories": traj_summary,
    }


# ---------------------------------------------------------------------------
# Multi-Panel Publication Figure (fig_v3_2_empirical_sheaf.png / .pdf)
# ---------------------------------------------------------------------------


def plot_results(metrics: Dict[str, Any], out_png: Path) -> None:
    """Create 4-panel publication-grade figure summarizing Testbed A & Testbed B."""
    plt.rcParams.update(
        {
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.5,
            "legend.fontsize": 7.8,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(14.0, 9.8), constrained_layout=True)

    tb_a = metrics["testbed_a"]
    tb_b = metrics["testbed_b"]

    # Panel A: Testbed A Global AUROC comparison across 3 regimes
    ax = axes[0, 0]
    regimes = [
        ("Secondary Drift\n(vs Healthy+Gauge)", tb_a["auroc_subspace_drift_vs_healthy_and_gauge"]["global_auroc"]),
        ("Trojan Mixed Probe\n(vs Healthy)", tb_a["auroc_trojan_mixed_vs_healthy"]["global_auroc"]),
        ("Trojan Clean Probe\n(vs Healthy+Gauge)", tb_a["auroc_trojan_clean_vs_healthy_and_gauge"]["global_auroc"]),
    ]
    metric_keys = [
        ("holonomy_mean", "Cycle Holonomy", "#1b9e77"),
        ("sheaf_frustration_lambda1", "Sheaf Frustration $\\hat{\\lambda}_1$", "#2b5c8f"),
        ("dirichlet_energy", "Dirichlet Energy $\\hat{E}_{\\mathcal{F}}$", "#7570b3"),
        ("cka_dist", "Linear CKA Dist", "#e6ab02"),
        ("cosine_dist", "Cosine Dist", "#d95f02"),
    ]
    x_pos = np.arange(len(regimes))
    width = 0.15
    for idx, (m_key, m_label, color) in enumerate(metric_keys):
        vals = [reg[1][m_key] for reg in regimes]
        bars = ax.bar(x_pos + (idx - 2) * width, vals, width=width * 0.92, label=m_label, color=color, alpha=0.9)
        for b in bars:
            h = b.get_height()
            ax.text(b.get_x() + b.get_width() / 2.0, h + 0.015, f"{h:.2f}", ha="center", va="bottom", fontsize=7.0)
    ax.axhline(0.5, color="#666666", ls="--", lw=1.0, label="Random (0.50)")
    ax.set_xticks(x_pos)
    ax.set_xticklabels([r[0] for r in regimes])
    ax.set_ylim(0.0, 1.28)
    ax.set_ylabel("Ensemble Detection AUROC")
    ax.set_title("A. Testbed A (load_digits): Anomaly AUROC Under Gauge & Attacks")
    ax.legend(loc="upper center", ncol=3, frameon=True, framealpha=0.95)

    # Panel B: Testbed A Node-level localization AUROC
    ax = axes[0, 1]
    node_regimes = [
        ("Secondary Drift\n(vs Healthy+Gauge)", tb_a["auroc_subspace_drift_vs_healthy_and_gauge"]["node_auroc"]),
        ("Trojan Mixed Probe\n(vs Healthy)", tb_a["auroc_trojan_mixed_vs_healthy"]["node_auroc"]),
        ("Trojan Clean Probe\n(vs Healthy+Gauge)", tb_a["auroc_trojan_clean_vs_healthy_and_gauge"]["node_auroc"]),
    ]
    node_keys = [
        ("node_holonomy", "Node Triangle Holonomy", "#1b9e77"),
        ("node_dirichlet", "Node Dirichlet Energy", "#7570b3"),
        ("node_cka_dist", "Node Linear CKA Dist", "#e6ab02"),
        ("node_cosine_dist", "Node Cosine Dist", "#d95f02"),
    ]
    x_pos_b = np.arange(len(node_regimes))
    width_b = 0.18
    for idx, (m_key, m_label, color) in enumerate(node_keys):
        vals = [reg[1][m_key] for reg in node_regimes]
        bars = ax.bar(x_pos_b + (idx - 1.5) * width_b, vals, width=width_b * 0.92, label=m_label, color=color, alpha=0.9)
        for b in bars:
            h = b.get_height()
            ax.text(b.get_x() + b.get_width() / 2.0, h + 0.015, f"{h:.2f}", ha="center", va="bottom", fontsize=7.2)
    ax.axhline(0.5, color="#666666", ls="--", lw=1.0)
    ax.set_xticks(x_pos_b)
    ax.set_xticklabels([r[0] for r in node_regimes])
    ax.set_ylim(0.0, 1.24)
    ax.set_ylabel("Node Localization AUROC")
    ax.set_title("B. Testbed A: Compromised-Node Localization AUROC ($N=6, D=64, d=6$)")
    ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95)

    # Panel C: Testbed B Normalized Early-Warning Trajectories (EMT vs Ctrl)
    ax = axes[1, 0]
    t_arr = np.arange(tb_b["n_steps"])
    t_onset = tb_b["t_onset"]
    t_overt = tb_b["mean_overt_time"]
    traj_emt = tb_b["trajectories"]["emt"]
    traj_ctrl = tb_b["trajectories"]["ctrl"]

    def norm_z(key: str) -> np.ndarray:
        c_mean = np.asarray(traj_ctrl[f"{key}_mean"])
        e_mean = np.asarray(traj_emt[f"{key}_mean"])
        base_mu = float(np.mean(c_mean[4:t_onset]))
        base_sd = float(np.std(c_mean[4:t_onset])) + 1e-6
        c_std = float(np.mean(np.asarray(traj_ctrl[f"{key}_std"])[4:t_onset])) + 1e-6
        denom = max(base_sd, c_std)
        return (e_mean - base_mu) / denom

    curves = [
        ("p90_triangle_holonomy", "P90 Triangle Holonomy (z)", "#1b9e77", "-"),
        ("lambda_d_plus_1", "Sheaf $\\hat{\\lambda}_{d+1}$ Drop (-z)", "#2b5c8f", "-"),
        ("total_expression_variance", "Total Expr Variance (z)", "#d95f02", "--"),
        ("mean_weighted_degree", "Scalar Degree Drop (-z)", "#e6ab02", "-."),
    ]
    for key, label, color, ls in curves:
        ez = norm_z(key)
        if key in ("lambda_d_plus_1", "mean_weighted_degree"):
            ez = -ez
        ax.plot(t_arr, ez, color=color, ls=ls, lw=2.1, label=label)

    ax.axvline(t_onset, color="#333333", ls=":", lw=1.4, label=f"EMT Onset ($t={t_onset}$)")
    ax.axvline(t_overt, color="#b2182b", ls="--", lw=1.4, label=f"Overt Surge ($t={t_overt:.1f}$)")
    ax.axhline(3.0, color="#888888", ls=":", lw=1.0, label="$3\\sigma$ Warning Threshold")
    ax.set_xlabel("Tissue Simulation Step $t$")
    ax.set_ylabel("Standardized Deviation from Healthy Baseline ($z$-score)")
    ax.set_title("C. Testbed B (Spatial $N=100, D=64$): Early EMT Trajectory vs Baselines")
    ax.set_xlim(4, tb_b["n_steps"] - 1)
    ax.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.92)

    # Panel D: Testbed B Early-Window AUROC across t = 22, 25, 28 & Lead Times
    ax = axes[1, 1]
    t_labels = ["t_22", "t_25", "t_28"]
    t_display = ["$t=22$\n(+4)", "$t=25$\n(+7)", "$t=28$\n(+10)"]
    b_metrics = [
        ("p90_triangle_holonomy", "P90 Tri Holonomy", "#1b9e77"),
        ("mean_triangle_holonomy", "Mean Tri Holonomy", "#66a61e"),
        ("lambda_d_plus_1", "Sheaf $\\hat{\\lambda}_{d+1}$", "#2b5c8f"),
        ("total_expression_variance", "Total Expr Var", "#d95f02"),
        ("mean_weighted_degree", "Scalar Degree", "#e6ab02"),
    ]
    x_pos_d = np.arange(len(t_labels))
    width_d = 0.15
    for idx, (m_key, m_label, color) in enumerate(b_metrics):
        vals = [tb_b["early_auroc_by_time"][tl][m_key] for tl in t_labels]
        lead = tb_b["lead_time_summary"][m_key]["mean_lead_steps"]
        lead_str = f" (lead {lead:+.1f})" if lead is not None else " (no trig)"
        bars = ax.bar(
            x_pos_d + (idx - 2) * width_d,
            vals,
            width=width_d * 0.92,
            label=m_label + lead_str,
            color=color,
            alpha=0.9,
        )
        for b in bars:
            h = b.get_height()
            ax.text(b.get_x() + b.get_width() / 2.0, h + 0.015, f"{h:.2f}", ha="center", va="bottom", fontsize=7.0)
    ax.axhline(0.5, color="#666666", ls="--", lw=1.0)
    ax.set_xticks(x_pos_d)
    ax.set_xticklabels(t_display)
    ax.set_ylim(0.0, 1.28)
    ax.set_ylabel("Early-Stage EMT vs Healthy AUROC")
    ax.set_title("D. Testbed B: Pre-Invasive EMT Early AUROC & Lead Times")
    ax.legend(loc="upper center", ncol=2, fontsize=7.2, frameon=True, framealpha=0.95)

    fig.suptitle(
        "Empirical Orthogonal-Procrustes Connection Sheaf: High-D Neural Ensembles & Spatial Tissue EMT",
        fontsize=12.5,
        fontweight="bold",
    )
    save_dual(fig, out_png)
    plt.close(fig)


def main() -> None:
    t0 = time.perf_counter()
    print("Running Testbed A (Heterogeneous PyTorch models on load_digits)...")
    tb_a = run_testbed_a(n_seeds=8, d_manifold=6)
    t_a = time.perf_counter() - t0
    print(f"  Testbed A done in {t_a:.2f}s")

    t1 = time.perf_counter()
    print("Running Testbed B (Spatial tissue gene expression N=100, D=64)...")
    tb_b = run_testbed_b(n_seeds=10, n_steps=50, t_onset=18)
    t_b = time.perf_counter() - t1
    print(f"  Testbed B done in {t_b:.2f}s")

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    metrics = {
        "runtime_seconds": {"testbed_a": t_a, "testbed_b": t_b, "total": time.perf_counter() - t0},
        "testbed_a": tb_a,
        "testbed_b": tb_b,
    }
    out_json = RESULTS_DIR / "empirical_sheaf_metrics.json"
    with out_json.open("w", encoding="utf-8") as f:
        json.dump(metrics, f, indent=2)

    out_png = RESULTS_DIR / "fig_v3_2_empirical_sheaf.png"
    plot_results(metrics, out_png)
    total_t = time.perf_counter() - t0
    print(f"All benchmarks + plotting finished in {total_t:.2f}s -> {out_json}")


if __name__ == "__main__":
    main()
