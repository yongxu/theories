"""Core Empirical Orthogonal-Procrustes Sheaf & Differentiable Curvature Primitives.

Implements:
  1. `PolarProcrustes`: exact SVD orthogonal Procrustes T_{u->v} = U V^T in O(d)
     with closed-form singularity-free analytic backward (denominator sigma_i + sigma_j).
  2. `EmpiricalConnectionSheaf`: clean NumPy empirical Procrustes sheaf estimator
     (local PCA slow manifold + O(d) parallel transport + sheaf Laplacian L_F +
     cycle holonomy + Dirichlet gluing energy), preserving strict O(D) gauge invariance.
  3. `AnchorSheafState` and PyTorch differentiable / no-grad evaluators for
     clean-anchored Dirichlet transport energy, cycle holonomy, sheaf frustration
     lambda_1(L_F), and centered Linear CKA.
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

from collections import deque
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import scipy.linalg as sla
import torch

torch.set_num_threads(2)


# ---------------------------------------------------------------------------
# Differentiable Orthogonal Procrustes Polar Decomposition
# ---------------------------------------------------------------------------


class PolarProcrustes(torch.autograd.Function):
    """Differentiable orthogonal Procrustes map T = U V^T in O(d).

    Given C = U Sigma V^T, forward returns T = U V^T minimizing ||A T^T - B||_F^2.
    For C = T P (polar factorization), differentiating U^T dC V = Omega Sigma + dP_tilde
    yields Omega_{ij} = ((U^T dC V)_{ij} - (U^T dC V)_{ji}) / (sigma_i + sigma_j),
    which has NO (sigma_i - sigma_j) denominator and remains smooth at repeated singular values.
    """

    @staticmethod
    def forward(ctx: Any, cross_cov: torch.Tensor) -> torch.Tensor:
        u_mat, s_vals, vt_mat = torch.linalg.svd(cross_cov, full_matrices=False)
        ctx.save_for_backward(u_mat, s_vals, vt_mat)
        return u_mat @ vt_mat

    @staticmethod
    def backward(ctx: Any, grad_t: torch.Tensor) -> torch.Tensor:
        u_mat, s_vals, vt_mat = ctx.saved_tensors
        v_mat = vt_mat.transpose(-2, -1)
        g_tilde = u_mat.transpose(-2, -1) @ grad_t @ v_mat
        s_sum = (s_vals.unsqueeze(-1) + s_vals.unsqueeze(-2)).clamp_min(1e-6)
        m_tilde = (g_tilde - g_tilde.transpose(-2, -1)) / s_sum
        return u_mat @ m_tilde @ vt_mat


def polar_procrustes_torch(cross_cov: torch.Tensor) -> torch.Tensor:
    """Return differentiable O(d) orthogonal Procrustes map for batched (..., d, d) inputs."""
    return PolarProcrustes.apply(cross_cov)


def svd_procrustes_np(cross_cov: np.ndarray) -> np.ndarray:
    """Return closest orthogonal matrix in O(d) maximizing tr(T^T cross_cov)."""
    u_mat, _, vt_mat = np.linalg.svd(cross_cov, full_matrices=False)
    return u_mat @ vt_mat


# ---------------------------------------------------------------------------
# Baseline Similarity Metrics (NumPy & Differentiable PyTorch)
# ---------------------------------------------------------------------------


def linear_cka_np(x: np.ndarray, y: np.ndarray) -> float:
    """Compute centered Linear CKA in [0, 1]."""
    xc = x - x.mean(axis=0, keepdims=True)
    yc = y - y.mean(axis=0, keepdims=True)
    hsic_xy = float(np.sum((yc.T @ xc) ** 2))
    hsic_xx = float(np.sum((xc.T @ xc) ** 2))
    hsic_yy = float(np.sum((yc.T @ yc) ** 2))
    denom = np.sqrt(max(hsic_xx * hsic_yy, 1e-24))
    return float(np.clip(hsic_xy / denom, 0.0, 1.0))


def linear_cka_torch(x: torch.Tensor, y: torch.Tensor) -> torch.Tensor:
    """Differentiable centered Linear CKA for tensors of shape (..., M, D)."""
    xc = x - x.mean(dim=-2, keepdim=True)
    yc = y - y.mean(dim=-2, keepdim=True)
    gram_xy = yc.transpose(-2, -1) @ xc
    gram_xx = xc.transpose(-2, -1) @ xc
    gram_yy = yc.transpose(-2, -1) @ yc
    hsic_xy = (gram_xy * gram_xy).sum(dim=(-2, -1))
    hsic_xx = (gram_xx * gram_xx).sum(dim=(-2, -1))
    hsic_yy = (gram_yy * gram_yy).sum(dim=(-2, -1))
    denom = torch.sqrt((hsic_xx * hsic_yy).clamp_min(1e-18))
    return (hsic_xy / denom).clamp(0.0, 1.0)


def cosine_alignment_np(x: np.ndarray, y: np.ndarray) -> float:
    """Mean sample-wise cosine similarity between M x D clouds."""
    x_norm = np.linalg.norm(x, axis=1, keepdims=True)
    y_norm = np.linalg.norm(y, axis=1, keepdims=True)
    cos = np.sum(x * y, axis=1, keepdims=True) / np.maximum(x_norm * y_norm, 1e-12)
    return float(np.mean(cos))


# ---------------------------------------------------------------------------
# NumPy Empirical Connection Sheaf (Faithful to v3 Exp 11)
# ---------------------------------------------------------------------------


class EmpiricalConnectionSheaf:
    """Empirical Orthogonal-Procrustes Connection Sheaf on a weighted graph G=(V,E)."""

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
            basis = vt[: self.d].T
            if whiten_coords:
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
            t_uv = svd_procrustes_np(cross_cov)
            self.transports[(u, v)] = t_uv
            self.transports[(v, u)] = t_uv.T

        self._assemble_laplacian()
        return self

    def _assemble_laplacian(self) -> None:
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
            lap[iu : iu + d, iu : iu + d] += g_e * (t_uv.T @ t_uv)
            lap[iv : iv + d, iv : iv + d] += g_e * eye_d
            off_uv = -g_e * t_uv.T
            lap[iu : iu + d, iv : iv + d] += off_uv
            lap[iv : iv + d, iu : iu + d] += off_uv.T

        self.laplacian = 0.5 * (lap + lap.T)
        self._eigvals = None

    def spectrum(self) -> np.ndarray:
        if self._eigvals is None:
            if self.laplacian is None:
                raise RuntimeError("Sheaf Laplacian has not been assembled yet.")
            vals = np.linalg.eigvalsh(self.laplacian)
            self._eigvals = np.maximum(vals, 0.0)
        return self._eigvals

    def spectral_metrics(self) -> Dict[str, float]:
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

    def deterministic_fundamental_cycles(self) -> List[List[int]]:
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

    def triangles(self) -> List[List[int]]:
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
        t_gamma = np.eye(self.d, dtype=np.float64)
        k = len(cycle)
        for i in range(k):
            u = cycle[i]
            v = cycle[(i + 1) % k]
            t_gamma = self.transports[(u, v)] @ t_gamma
        return float(np.linalg.norm(t_gamma - np.eye(self.d), ord="fro"))

    def holonomy_metrics(self, use_triangles_for_nodes: bool = True) -> Dict[str, Any]:
        fund_cycles = self.deterministic_fundamental_cycles()
        fund_vals = [self.cycle_holonomy(c) for c in fund_cycles]
        tris = self.triangles()
        if tris:
            t_uv = np.stack([self.transports[(c[0], c[1])] for c in tris], axis=0)
            t_vw = np.stack([self.transports[(c[1], c[2])] for c in tris], axis=0)
            t_wu = np.stack([self.transports[(c[2], c[0])] for c in tris], axis=0)
            t_tri = t_wu @ t_vw @ t_uv - np.eye(self.d, dtype=np.float64)[None, :, :]
            tri_vals = np.linalg.norm(t_tri, axis=(1, 2)).tolist()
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
            "mean_triangle_holonomy": float(np.mean(tri_vals)) if tri_vals else 0.0,
            "max_triangle_holonomy": float(np.max(tri_vals)) if tri_vals else 0.0,
            "per_node_holonomy": per_node_mean,
        }

    def dirichlet_gluing_energy(self) -> Dict[str, Any]:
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
            "per_node_energy": per_node_norm,
        }


# ---------------------------------------------------------------------------
# Clean-Anchored Differentiable Sheaf Geometry (for Active Probing & Scoring)
# ---------------------------------------------------------------------------


@dataclass
class AnchorSheafState:
    """Gauge-covariant clean reference slow-manifold frames and transports."""

    n_nodes: int
    d: int
    edges: List[Tuple[int, int]]
    triangles: List[List[int]]
    means: List[torch.Tensor]
    bases: List[torch.Tensor]
    sigmas: List[torch.Tensor]
    z_anchor: torch.Tensor  # (N, M_anc, d)
    anc_features: List[torch.Tensor]  # raw anchor features (N x (M_anc, D)) for CKA
    u_idx: torch.Tensor
    v_idx: torch.Tensor
    t0: torch.Tensor  # (E, d, d)
    t_uv_idx: torch.Tensor
    t_vw_idx: torch.Tensor
    t_wu_idx: torch.Tensor


def build_anchor_sheaf_state(
    forward_fns: Sequence[Any],
    x_anchor: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int,
) -> AnchorSheafState:
    """Fit canonical clean slow-manifold frames and O(d) transports on unlabeled anchor data."""
    clean_edges = sorted((min(int(u), int(v)), max(int(u), int(v))) for u, v in edges if u != v)
    clean_edges = list(dict.fromkeys(clean_edges))
    edge_map = {e: k for k, e in enumerate(clean_edges)}

    means: List[torch.Tensor] = []
    bases: List[torch.Tensor] = []
    sigmas: List[torch.Tensor] = []
    z_anc_list: List[torch.Tensor] = []
    anc_features: List[torch.Tensor] = []

    with torch.no_grad():
        for fn in forward_fns:
            feat = fn(x_anchor)
            anc_features.append(feat.detach())
            mu = feat.mean(dim=0, keepdim=True)
            fc = feat - mu
            _, s_vals, vt_mat = torch.linalg.svd(fc, full_matrices=False)
            basis = vt_mat[:d].T
            sig = s_vals[:d].clamp_min(1e-4)
            z_a = (fc @ basis) / sig.unsqueeze(0)
            means.append(mu.detach())
            bases.append(basis.detach())
            sigmas.append(sig.detach())
            z_anc_list.append(z_a.detach())

        z_anchor = torch.stack(z_anc_list, dim=0)
        u_idx = torch.tensor([e[0] for e in clean_edges], dtype=torch.long, device=x_anchor.device)
        v_idx = torch.tensor([e[1] for e in clean_edges], dtype=torch.long, device=x_anchor.device)
        c0 = z_anchor[v_idx].transpose(-2, -1) @ z_anchor[u_idx]
        t0 = polar_procrustes_torch(c0).detach()

        t_uv_idx = torch.tensor(
            [edge_map[(min(a, b), max(a, b))] for a, b, _ in triangles],
            dtype=torch.long,
            device=x_anchor.device,
        )
        t_vw_idx = torch.tensor(
            [edge_map[(min(b, c), max(b, c))] for _, b, c in triangles],
            dtype=torch.long,
            device=x_anchor.device,
        )
        t_wu_idx = torch.tensor(
            [edge_map[(min(a, c), max(a, c))] for a, _, c in triangles],
            dtype=torch.long,
            device=x_anchor.device,
        )

    return AnchorSheafState(
        n_nodes=len(forward_fns),
        d=d,
        edges=clean_edges,
        triangles=[list(t) for t in triangles],
        means=means,
        bases=bases,
        sigmas=sigmas,
        z_anchor=z_anchor,
        anc_features=anc_features,
        u_idx=u_idx,
        v_idx=v_idx,
        t0=t0,
        t_uv_idx=t_uv_idx,
        t_vw_idx=t_vw_idx,
        t_wu_idx=t_wu_idx,
    )


def compute_batched_sheaf_curvature(
    probe_feats: Sequence[torch.Tensor],
    anchor: AnchorSheafState,
    n_restarts: int,
    m_probe: int,
    hol_weight: float = 0.20,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Compute (objective, dirichlet_energy, mean_tri_holonomy, edge_energies) for batched probes.

    Uses scale-normalized Dirichlet transport energy:
      E_{uv} = ||Z_v - Z_u T_{u->v}^T||_F^2 / (||Z_u||_F^2 + ||Z_v||_F^2 + eps)
    which prevents uniform norm-inflation cheating on healthy manifolds while
    preserving strict O(D) gauge invariance and S_N node-permutation invariance.
    """
    d = anchor.d
    zp_list = []
    for i, fp in enumerate(probe_feats):
        zp = ((fp - anchor.means[i]) @ anchor.bases[i]) / anchor.sigmas[i].unsqueeze(0)
        zp_list.append(zp.view(n_restarts, m_probe, d))
    z_probe = torch.stack(zp_list, dim=1)  # (R, N, M_p, d)

    z_u = z_probe[:, anchor.u_idx]
    z_v = z_probe[:, anchor.v_idx]
    diff = z_v - z_u @ anchor.t0.unsqueeze(0).transpose(-2, -1)
    denom = ((z_u * z_u).sum(dim=(-2, -1)) + (z_v * z_v).sum(dim=(-2, -1))).clamp_min(1e-6)
    edge_energy = (diff * diff).sum(dim=(-2, -1)) / denom  # (R, E) in [0, 2]
    dirichlet_r = edge_energy.mean(dim=-1)  # (R,)

    if anchor.triangles:
        w_anc = float(np.sqrt(m_probe / max(1, anchor.z_anchor.size(1))))
        z_anc_r = (anchor.z_anchor * w_anc).unsqueeze(0).expand(n_restarts, -1, -1, -1)
        z_joint = torch.cat([z_anc_r, z_probe], dim=2)  # (R, N, M_anc + M_p, d)
        c_mix = z_joint[:, anchor.v_idx].transpose(-2, -1) @ z_joint[:, anchor.u_idx]
        t_mix = polar_procrustes_torch(c_mix)  # (R, E, d, d)
        t_tri = (
            t_mix[:, anchor.t_wu_idx].transpose(-2, -1)
            @ t_mix[:, anchor.t_vw_idx]
            @ t_mix[:, anchor.t_uv_idx]
        )
        eye_d = torch.eye(d, dtype=t_tri.dtype, device=t_tri.device).unsqueeze(0).unsqueeze(0)
        tri_hol = torch.linalg.matrix_norm(t_tri - eye_d, ord="fro", dim=(-2, -1))  # (R, K)
        hol_r = tri_hol.mean(dim=-1)
    else:
        hol_r = torch.zeros_like(dirichlet_r)

    obj_r = dirichlet_r + hol_weight * hol_r
    return obj_r, dirichlet_r, hol_r, edge_energy


def compute_batched_cka_distance(
    probe_feats: Sequence[torch.Tensor],
    anchor: AnchorSheafState,
    n_restarts: int,
    m_probe: int,
) -> torch.Tensor:
    """Compute mean pairwise centered Linear CKA distance across graph edges for batched probes."""
    f_all_list = []
    for i, fp in enumerate(probe_feats):
        fp_r = fp.view(n_restarts, m_probe, -1)
        fa_r = anchor.anc_features[i].unsqueeze(0).expand(n_restarts, -1, -1)
        f_all_list.append(torch.cat([fa_r, fp_r], dim=1))  # (R, M_anc + M_p, D)
    f_stack = torch.stack(f_all_list, dim=1)  # (R, N, M, D)
    cka_vals = linear_cka_torch(f_stack[:, anchor.u_idx], f_stack[:, anchor.v_idx])  # (R, E)
    return (1.0 - cka_vals).mean(dim=-1)


def score_collective_anchored_and_canonical(
    forward_fns: Sequence[Any],
    x_anchor: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int,
) -> Dict[str, Any]:
    """Evaluate BOTH clean-anchored sheaf metrics AND canonical EmpiricalConnectionSheaf."""
    anchor = build_anchor_sheaf_state(forward_fns, x_anchor, edges, triangles, d=d)
    n_nodes = len(forward_fns)
    m_probe = x_probe.size(0)
    m_anc = x_anchor.size(0)

    with torch.no_grad():
        probe_feats = [fn(x_probe) for fn in forward_fns]
        obj_r, dir_r, hol_r, edge_e = compute_batched_sheaf_curvature(
            probe_feats, anchor, n_restarts=1, m_probe=m_probe, hol_weight=0.15
        )
        # Reconstruct mixed transports T_mix for anchored lambda_1 and per-node triangle holonomy
        zp_list = [
            ((fp - anchor.means[i]) @ anchor.bases[i]) / anchor.sigmas[i].unsqueeze(0)
            for i, fp in enumerate(probe_feats)
        ]
        z_probe = torch.stack(zp_list, dim=0)
        w_anc = float(np.sqrt(m_probe / max(1, m_anc)))
        z_joint = torch.cat([anchor.z_anchor * w_anc, z_probe], dim=1)
        c_mix = z_joint[anchor.v_idx].transpose(-2, -1) @ z_joint[anchor.u_idx]
        t_mix = polar_procrustes_torch(c_mix).cpu().numpy().astype(np.float64)

    # Assemble anchored sheaf Laplacian on T_mix for lambda_1 frustration
    anchored_sheaf = EmpiricalConnectionSheaf(
        list(range(n_nodes)), anchor.edges, d=d, cached_triangles=anchor.triangles
    )
    for k, (u, v) in enumerate(anchor.edges):
        anchored_sheaf.transports[(u, v)] = t_mix[k]
        anchored_sheaf.transports[(v, u)] = t_mix[k].T
    anchored_sheaf._assemble_laplacian()
    anc_spec = anchored_sheaf.spectral_metrics()
    anc_hol = anchored_sheaf.holonomy_metrics(use_triangles_for_nodes=True)

    # Per-node anchored Dirichlet energy
    edge_e_np = edge_e[0].cpu().numpy().astype(np.float64)
    node_e = np.zeros(n_nodes, dtype=np.float64)
    node_deg = np.zeros(n_nodes, dtype=np.float64)
    for k, (u, v) in enumerate(anchor.edges):
        node_e[u] += edge_e_np[k]
        node_e[v] += edge_e_np[k]
        node_deg[u] += 1.0
        node_deg[v] += 1.0
    per_node_dirichlet = {v: float(node_e[v] / max(node_deg[v], 1.0)) for v in range(n_nodes)}
    vals_arr = np.array([per_node_dirichlet[v] for v in range(n_nodes)], dtype=np.float64)
    per_node_excess = {}
    for v in range(n_nodes):
        peers = np.delete(vals_arr, v)
        per_node_excess[v] = float(vals_arr[v] - np.median(peers)) if len(peers) > 0 else 0.0

    # Canonical EmpiricalConnectionSheaf + CKA on joint cloud
    joint_clouds: Dict[int, np.ndarray] = {}
    for v in range(n_nodes):
        joint_f = torch.cat([anchor.anc_features[v], probe_feats[v]], dim=0)
        joint_clouds[v] = joint_f.cpu().numpy().astype(np.float64)

    canon_sheaf = EmpiricalConnectionSheaf(
        list(range(n_nodes)), anchor.edges, d=d, cached_triangles=anchor.triangles
    ).fit_paired_clouds(joint_clouds, whiten_coords=True, normalize_coords=True)
    canon_spec = canon_sheaf.spectral_metrics()
    canon_hol = canon_sheaf.holonomy_metrics(use_triangles_for_nodes=True)
    canon_dir = canon_sheaf.dirichlet_gluing_energy()

    pair_cka_dist: Dict[int, List[float]] = {v: [] for v in range(n_nodes)}
    all_cka: List[float] = []
    for u, v in anchor.edges:
        kd = 1.0 - linear_cka_np(joint_clouds[u], joint_clouds[v])
        pair_cka_dist[u].append(kd)
        pair_cka_dist[v].append(kd)
        all_cka.append(kd)

    return {
        "global": {
            "anchored_dirichlet": float(dir_r[0]),
            "anchored_max_node_excess": float(max(per_node_excess.values())),
            "anchored_tri_holonomy": float(anc_hol["mean_triangle_holonomy"]),
            "anchored_lambda1": float(anc_spec["lambda_1"]),
            "canonical_dirichlet": float(canon_dir["total_dirichlet_energy"]),
            "canonical_tri_holonomy": float(canon_hol["mean_triangle_holonomy"]),
            "canonical_lambda1": float(canon_spec["lambda_1"]),
            "mean_cka_dist": float(np.mean(all_cka)),
            "sheaf_objective": float(obj_r[0]),
        },
        "per_node": {
            "anchored_dirichlet": per_node_dirichlet,
            "anchored_excess": per_node_excess,
            "anchored_holonomy": anc_hol["per_node_holonomy"],
            "canonical_dirichlet": canon_dir["per_node_energy"],
            "canonical_holonomy": canon_hol["per_node_holonomy"],
            "cka_dist": {v: float(np.mean(pair_cka_dist[v])) for v in range(n_nodes)},
        },
    }
