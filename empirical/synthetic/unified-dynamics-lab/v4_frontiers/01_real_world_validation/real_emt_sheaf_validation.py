"""Track 1A: Real Published Longitudinal EMT scRNA-seq Validation (NCBI GEO GSE147405).

Downloads/verifies real Cook & Vanderhyden (2020, Nature Communications, PMID 32358524)
TGF-beta1 longitudinal EMT scRNA-seq time courses across three human cancer cell lines
(A549 lung, DU145 prostate, OVCA420 ovarian) and benchmarks:
  - Unoriented O(2) Procrustes (exposing det(T) = -1 reflection flips & p90 = 2.000 saturation)
  - Special-Orthogonal Kabsch Procrustes SO(2) and SO(3) with unsupervised Z_2
    orientation synchronization (spectral signed-Laplacian / MST sign sync across neighbor
    tangent bases before transport)
  - Scalar graph Fiedler lambda_2 & total expression variance
  - Unsupervised Joint Multi-Scale Curvature + Fiedler Diagnostic (strictly z-standardized
    from the 0d baseline distribution)

Zero-leakage guarantees:
  - Canonical EMT evaluation markers (VIM, FN1, CDH2, CDH1, EPCAM, SNAI1, ZEB1, SERPINE1)
    are strictly excluded from the gene-expression feature matrix used for k-NN & sheaf fits.
  - HVG selection, PCA projection, Z_2 orientation sync, and 0d z-standardization are
    completely unsupervised (never touch post-0d Time labels).
  - Matched fixed subsample size per cell line (n=100 for A549/DU145, n=60 for OVCA420,
    sampling without replacement) eliminates graph-size spectral artifacts.
  - Evaluates BOTH cell-cycle/depth-regressed PCA24 (primary confounder-controlled) and
    unregressed PCA24 + raw HVG64.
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

import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import pandas as pd
import scipy.linalg as sla
import torch
from scipy.stats import mannwhitneyu
from sklearn.decomposition import PCA
from sklearn.metrics import roc_auc_score

torch.set_num_threads(2)

HERE = Path(__file__).resolve().parent
ROOT_DIR = HERE.parent.parent
DATA_DIR = HERE / "data"
RESULTS_DIR = HERE / "results"
ESTIMATOR_DIR = ROOT_DIR / "v3_frontiers" / "02_empirical_sheaf"

if str(ESTIMATOR_DIR) not in sys.path:
    sys.path.insert(0, str(ESTIMATOR_DIR))

from empirical_sheaf_estimator import scalar_graph_baselines


GEO_ACCESSION = "GSE147405"
GEO_BASE_URL = "https://ftp.ncbi.nlm.nih.gov/geo/series/GSE147nnn/GSE147405/suppl/"
EXCLUDED_EVAL_MARKERS = {
    "VIM",
    "FN1",
    "CDH2",
    "CDH1",
    "EPCAM",
    "SNAI1",
    "ZEB1",
    "SERPINE1",
}
MES_MARKERS = ["VIM", "FN1", "CDH2"]
EPI_MARKERS = ["CDH1", "EPCAM"]
FORWARD_TIMEPOINTS = ["0d", "8h", "1d", "3d", "7d"]
ALL_TIMEPOINTS = ["0d", "8h", "1d", "3d", "7d", "8h_rm", "1d_rm", "3d_rm"]

CELL_LINE_CONFIGS: List[Tuple[str, int]] = [
    ("A549", 100),
    ("DU145", 100),
    ("OVCA420", 60),
]


def sha256_file(path: Path) -> str:
    """Compute SHA-256 hex digest of a local file."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_provenance(cell_lines: Sequence[str]) -> Dict[str, Any]:
    """Verify presence and SHA-256 checksums of all downloaded GEO files."""
    files_info: Dict[str, Any] = {}
    for cell in cell_lines:
        for kind in ("metadata", "UMI_matrix"):
            fname = f"GSE147405_{cell}_TGFB1_TimeCourse_{kind}.csv.gz"
            fpath = DATA_DIR / fname
            if not fpath.exists():
                raise FileNotFoundError(
                    f"Missing real GEO file {fpath}. Download from {GEO_BASE_URL}{fname}"
                )
            files_info[fname] = {
                "url": f"{GEO_BASE_URL}{fname}",
                "bytes": fpath.stat().st_size,
                "sha256": sha256_file(fpath),
            }
    return {
        "accession": GEO_ACCESSION,
        "pubmed_id": "32358524",
        "citation": "Cook & Vanderhyden (2020) Nature Communications: Context specificity of the EMT transcriptional response",
        "files": files_info,
    }


def load_cell_line_expression(
    cell: str,
) -> Tuple[pd.DataFrame, np.ndarray, List[str], Dict[str, int]]:
    """Load aligned metadata and log1p(CP10K) expression matrix (genes x cells)."""
    meta_path = DATA_DIR / f"GSE147405_{cell}_TGFB1_TimeCourse_metadata.csv.gz"
    umi_path = DATA_DIR / f"GSE147405_{cell}_TGFB1_TimeCourse_UMI_matrix.csv.gz"
    meta = pd.read_csv(meta_path, index_col=0)
    umi = pd.read_csv(umi_path, index_col=0)
    common = [c for c in meta.index if c in umi.columns]
    meta = meta.loc[common]
    umi = umi[common]
    lib = umi.sum(axis=0).values.astype(np.float64)
    norm = np.log1p((umi.values.astype(np.float64) / np.maximum(lib, 1.0)[None, :]) * 1e4)
    genes = list(umi.index)
    g2i = {g: i for i, g in enumerate(genes)}
    return meta, norm, genes, g2i


def build_unsupervised_representations(
    meta: pd.DataFrame,
    norm: np.ndarray,
    genes: Sequence[str],
    n_hvg: int = 256,
    n_pca: int = 24,
) -> Dict[str, np.ndarray]:
    """Construct zero-leakage expression manifolds strictly excluding EMT markers."""
    non_marker_idx = [i for i, g in enumerate(genes) if g not in EXCLUDED_EVAL_MARKERS]
    vars_all = np.var(norm[non_marker_idx], axis=1)
    top_rel = np.argsort(vars_all)[-n_hvg:]
    hvg_idx = [non_marker_idx[i] for i in top_rel]
    x_hvg = norm[hvg_idx].T  # (n_cells, n_hvg)
    x_hvg_c = x_hvg - x_hvg.mean(axis=0, keepdims=True)

    # Unregressed unsupervised PCA24
    x_pca24_raw = PCA(n_components=n_pca, random_state=0).fit_transform(x_hvg_c)

    # Confounder-controlled: regress out cell cycle (S.Score, G2M.Score), log1p(nCount_RNA), percent.mito
    confounders = np.column_stack(
        [
            np.ones(len(meta), dtype=np.float64),
            meta["S.Score"].values.astype(np.float64),
            meta["G2M.Score"].values.astype(np.float64),
            np.log1p(meta["nCount_RNA"].values.astype(np.float64)),
            meta["percent.mito"].values.astype(np.float64),
        ]
    )
    beta, _, _, _ = np.linalg.lstsq(confounders, x_hvg_c, rcond=None)
    x_hvg_resid = x_hvg_c - confounders @ beta
    x_pca24_reg = PCA(n_components=n_pca, random_state=0).fit_transform(x_hvg_resid)

    return {
        "pca24_regressed": x_pca24_reg,
        "pca24_unregressed": x_pca24_raw,
        "hvg64_raw": x_hvg_c[:, -64:],
    }


# ---------------------------------------------------------------------------
# Special-Orthogonal Kabsch Procrustes SO(d) & Unsupervised Z_2 Orientation Sync
# ---------------------------------------------------------------------------


def svd_procrustes_o(cross_cov: np.ndarray) -> np.ndarray:
    """Standard O(d) Procrustes transport T = U V^T (allows det = -1 reflections)."""
    u_mat, _, vt_mat = np.linalg.svd(cross_cov, full_matrices=False)
    return u_mat @ vt_mat


def svd_procrustes_so(cross_cov: np.ndarray) -> np.ndarray:
    """Special-Orthogonal Kabsch-Umeyama Procrustes SO(d) transport (det = +1).

    Works on either a single (d, d) matrix or a batch (E, d, d). When det(U V^T) < 0,
    flips the sign of the singular vector corresponding to the smallest singular value
    (last column of U, since np.linalg.svd sorts singular values descending).
    """
    arr = np.asarray(cross_cov, dtype=np.float64)
    u_mat, _, vt_mat = np.linalg.svd(arr, full_matrices=False)
    t_mat = u_mat @ vt_mat
    if arr.ndim == 2:
        if float(np.linalg.det(t_mat)) < 0.0:
            u_adj = u_mat.copy()
            u_adj[:, -1] *= -1.0
            t_mat = u_adj @ vt_mat
        return t_mat
    dets = np.linalg.det(t_mat)
    flip = dets < 0.0
    if np.any(flip):
        u_adj = u_mat[flip].copy()
        u_adj[:, :, -1] *= -1.0
        t_mat[flip] = u_adj @ vt_mat[flip]
    return t_mat


def _mst_z2_component_signs(
    comp_nodes: List[int],
    comp_edges: List[Tuple[int, int, float, float]],
) -> Dict[int, float]:
    """Propagate Z_2 signs along the maximum spanning tree weighted by g * |det|."""
    comp_edges_sorted = sorted(comp_edges, key=lambda x: (x[2], -x[0], -x[1]), reverse=True)
    parent = {u: u for u in comp_nodes}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    tree_adj: Dict[int, List[Tuple[int, float]]] = {u: [] for u in comp_nodes}
    for u, v, _weight, s_uv in comp_edges_sorted:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            tree_adj[u].append((v, s_uv))
            tree_adj[v].append((u, s_uv))

    root = min(comp_nodes)
    signs = {root: 1.0}
    stack = [root]
    while stack:
        u = stack.pop()
        for v, s_uv in tree_adj[u]:
            if v not in signs:
                signs[v] = signs[u] * s_uv
                stack.append(v)
    return signs


def synchronize_z2_orientations(
    n_nodes: int,
    edges: Sequence[Tuple[int, int]],
    conductances: np.ndarray,
    bases: np.ndarray,
    method: str = "spectral",
) -> np.ndarray:
    """Unsupervised Z_2 orientation synchronization across neighbor tangent bases.

    Determines per-vertex sign s_v in {+1, -1} (flipping the last column of B_v when
    s_v == -1) so that relative basis orientations det(B_v^T B_u) are globally
    consistent up to a single global orientation per connected component.

    Crucially, because flipping B_v[:, -1] cancels per-vertex SVD sign flips of
    odd parity, this makes SO(d) Kabsch Procrustes strictly invariant to arbitrary
    ambient O(D) orthogonal transformations (including det(Q) = -1 reflections).
    """
    if method == "none" or len(edges) == 0:
        return np.ones(n_nodes, dtype=np.float64)

    u_idx = np.array([u for u, _ in edges], dtype=np.int64)
    v_idx = np.array([v for _, v in edges], dtype=np.int64)
    cross_covs = np.einsum("eik,eil->ekl", bases[v_idx], bases[u_idx])
    dets = np.linalg.det(cross_covs)
    s_uvs = np.where(dets >= 0.0, 1.0, -1.0)
    abs_dets = np.abs(dets)

    adj: List[List[int]] = [[] for _ in range(n_nodes)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    signs = np.ones(n_nodes, dtype=np.float64)
    visited = [False] * n_nodes

    for root in range(n_nodes):
        if visited[root]:
            continue
        comp: List[int] = []
        stack = [root]
        visited[root] = True
        while stack:
            curr = stack.pop()
            comp.append(curr)
            for nxt in adj[curr]:
                if not visited[nxt]:
                    visited[nxt] = True
                    stack.append(nxt)
        if len(comp) <= 1:
            continue

        comp.sort()
        comp_set = set(comp)
        if method == "spectral":
            c_map = {node: idx for idx, node in enumerate(comp)}
            m = len(comp)
            lap = np.zeros((m, m), dtype=np.float64)
            for e_i, (u, v) in enumerate(edges):
                if u in comp_set:
                    iu, iv = c_map[u], c_map[v]
                    g = float(conductances[e_i])
                    w = g * float(s_uvs[e_i])
                    lap[iu, iu] += g
                    lap[iv, iv] += g
                    lap[iu, iv] -= w
                    lap[iv, iu] -= w
            vals, vecs = sla.eigh(lap, subset_by_index=[0, min(1, m - 1)], check_finite=False)
            gap = float(vals[1] - vals[0]) if len(vals) > 1 else 1.0
            z_vec = vecs[:, 0]
            if gap > 1e-10 and float(np.min(np.abs(z_vec))) > 1e-10:
                for idx, node in enumerate(comp):
                    signs[node] = 1.0 if z_vec[idx] >= 0.0 else -1.0
                continue

        # MST orientation synchronization (primary when method=="mst", or fallback for spectral)
        comp_edges = [
            (u, v, float(conductances[e_i]) * float(abs_dets[e_i]), float(s_uvs[e_i]))
            for e_i, (u, v) in enumerate(edges)
            if u in comp_set
        ]
        comp_signs = _mst_z2_component_signs(comp, comp_edges)
        for node, s_val in comp_signs.items():
            signs[node] = s_val

    return signs


class SpecialOrthogonalConnectionSheaf:
    """Connection sheaf supporting both O(d) and Z_2-synchronized SO(d) Kabsch Procrustes."""

    def __init__(
        self,
        n_nodes: int,
        edges: Sequence[Tuple[int, int]],
        conductances: np.ndarray,
        d: int,
        special_orthogonal: bool = True,
        sync_method: str = "spectral",
        cached_triangles: Optional[List[Tuple[int, int, int]]] = None,
    ) -> None:
        self.n_nodes = int(n_nodes)
        self.edges = list(edges)
        self.conductances = np.asarray(conductances, dtype=np.float64)
        self.d = int(d)
        self.special_orthogonal = bool(special_orthogonal)
        self.sync_method = str(sync_method) if special_orthogonal else "none"
        self._triangles_list = (
            cached_triangles if cached_triangles is not None else self._find_triangles()
        )
        self.bases: Optional[np.ndarray] = None
        self.coords: Optional[np.ndarray] = None
        self.transports_arr: Optional[np.ndarray] = None
        self.transports: Dict[Tuple[int, int], np.ndarray] = {}
        self.z2_signs: Optional[np.ndarray] = None
        self.laplacian: Optional[np.ndarray] = None

    def _find_triangles(self) -> List[Tuple[int, int, int]]:
        edge_set = set(self.edges)
        adj: List[List[int]] = [[] for _ in range(self.n_nodes)]
        for u, v in self.edges:
            adj[u].append(v)
            adj[v].append(u)
        tris: List[Tuple[int, int, int]] = []
        for u in range(self.n_nodes):
            nbrs = sorted(w for w in adj[u] if w > u)
            for idx, v in enumerate(nbrs):
                for w in nbrs[idx + 1 :]:
                    if (v, w) in edge_set:
                        tris.append((u, v, w))
        return tris

    def fit_from_bases(
        self,
        x_centered: np.ndarray,
        raw_bases: np.ndarray,
    ) -> "SpecialOrthogonalConnectionSheaf":
        """Fit Z_2-synchronized transports and sheaf Laplacian from precomputed tangent bases."""
        bases = raw_bases[:, :, : self.d].copy()
        if self.special_orthogonal:
            signs = synchronize_z2_orientations(
                self.n_nodes, self.edges, self.conductances, bases, method=self.sync_method
            )
            bases[signs < 0.0, :, -1] *= -1.0
        else:
            signs = np.ones(self.n_nodes, dtype=np.float64)

        self.z2_signs = signs
        self.bases = bases
        self.coords = np.einsum("nd,ndk->nk", x_centered, bases)  # (N, d)

        if self.edges:
            u_idx = np.array([u for u, _ in self.edges], dtype=np.int64)
            v_idx = np.array([v for _, v in self.edges], dtype=np.int64)
            cross_covs = np.einsum("eik,eil->ekl", bases[v_idx], bases[u_idx])
            if self.special_orthogonal:
                t_arr = svd_procrustes_so(cross_covs)
            else:
                t_arr = svd_procrustes_o(cross_covs)
        else:
            t_arr = np.empty((0, self.d, self.d), dtype=np.float64)

        self.transports_arr = t_arr
        self.transports.clear()
        for e_i, (u, v) in enumerate(self.edges):
            self.transports[(u, v)] = t_arr[e_i]
            self.transports[(v, u)] = t_arr[e_i].T

        self._assemble_laplacian()
        return self

    def _assemble_laplacian(self) -> None:
        d = self.d
        n = self.n_nodes
        lap = np.zeros((n * d, n * d), dtype=np.float64)
        eye_d = np.eye(d, dtype=np.float64)
        t_arr = self.transports_arr
        assert t_arr is not None
        for e_i, (u, v) in enumerate(self.edges):
            g_e = max(0.0, float(self.conductances[e_i]))
            if g_e == 0.0:
                continue
            iu, iv = u * d, v * d
            t_uv = t_arr[e_i]
            lap[iu : iu + d, iu : iu + d] += g_e * (t_uv.T @ t_uv)
            lap[iv : iv + d, iv : iv + d] += g_e * eye_d
            off_uv = -g_e * t_uv.T
            lap[iu : iu + d, iv : iv + d] += off_uv
            lap[iv : iv + d, iu : iu + d] += off_uv.T
        self.laplacian = 0.5 * (lap + lap.T)

    def metrics(self) -> Dict[str, float]:
        """Compute spectral frustration, triangle holonomy, det statistics, and Dirichlet energy."""
        assert self.laplacian is not None
        assert self.coords is not None
        assert self.transports_arr is not None

        d = self.d
        hi = min(d, self.laplacian.shape[0] - 1)
        vals = sla.eigvalsh(self.laplacian, subset_by_index=[0, hi], check_finite=False)
        vals = np.maximum(vals, 0.0)
        lam_1 = float(vals[0])
        lam_d = float(vals[min(d - 1, hi)])
        lam_dp1 = float(vals[hi])

        if self._triangles_list:
            edge_lookup: Dict[Tuple[int, int], Tuple[int, bool]] = {}
            for e_i, (u, v) in enumerate(self.edges):
                edge_lookup[(u, v)] = (e_i, False)
                edge_lookup[(v, u)] = (e_i, True)
            e0 = np.array([edge_lookup[(u, v)][0] for u, v, _ in self._triangles_list], dtype=np.int64)
            e1 = np.array([edge_lookup[(v, w)][0] for _, v, w in self._triangles_list], dtype=np.int64)
            e2 = np.array([edge_lookup[(w, u)][0] for u, _, w in self._triangles_list], dtype=np.int64)
            t_uv = self.transports_arr[e0]  # u < v
            t_vw = self.transports_arr[e1]  # v < w
            t_wu = np.swapaxes(self.transports_arr[e2], 1, 2)  # w -> u = (u -> w)^T
            t_prod = t_wu @ t_vw @ t_uv
            tri_hol = np.linalg.norm(t_prod - np.eye(d, dtype=np.float64)[None, :, :], axis=(1, 2))
            neg_det_frac = float(np.mean(np.linalg.det(t_prod) < 0.0))
            mean_tri = float(np.mean(tri_hol))
            p90_tri = float(np.percentile(tri_hol, 90))
            max_tri = float(np.max(tri_hol))
        else:
            neg_det_frac = 0.0
            mean_tri = 0.0
            p90_tri = 0.0
            max_tri = 0.0

        if len(self.edges) > 0:
            u_idx = np.array([u for u, _ in self.edges], dtype=np.int64)
            v_idx = np.array([v for _, v in self.edges], dtype=np.int64)
            transported_u = np.einsum("eij,ej->ei", self.transports_arr, self.coords[u_idx])
            diff = self.coords[v_idx] - transported_u
            dirichlet = float(0.5 * np.sum(self.conductances * np.sum(diff * diff, axis=1)))
            edge_dets = np.linalg.det(self.transports_arr)
            neg_det_edge_frac = float(np.mean(edge_dets < 0.0))
            min_edge_det = float(np.min(edge_dets))
        else:
            dirichlet = 0.0
            neg_det_edge_frac = 0.0
            min_edge_det = 1.0

        return {
            "mean_triangle_holonomy": mean_tri,
            "p90_triangle_holonomy": p90_tri,
            "max_triangle_holonomy": max_tri,
            "lambda_1": lam_1,
            "lambda_d_plus_1": lam_dp1,
            "spectral_gap": lam_dp1 - lam_d,
            "dirichlet_energy": dirichlet,
            "neg_det_triangle_frac": neg_det_frac,
            "neg_det_edge_frac": neg_det_edge_frac,
            "min_edge_det": min_edge_det,
        }


def _build_knn_and_tangent_bases(
    x_sub: np.ndarray,
    k_graph: int = 8,
    k_pca: int = 20,
    max_d: int = 3,
) -> Tuple[np.ndarray, List[Tuple[int, int]], np.ndarray, np.ndarray, List[Tuple[int, int, int]]]:
    """Build deterministic k-NN graph and batched top-max_d local SVD tangent bases."""
    n_sub = x_sub.shape[0]
    x_c = x_sub - x_sub.mean(axis=0, keepdims=True)
    if x_c.shape[1] > 24:
        u_pca, s_pca, _ = np.linalg.svd(x_c, full_matrices=False)
        z_knn = u_pca[:, :16] * s_pca[:16]
    else:
        z_knn = x_c

    norms = np.sum(z_knn * z_knn, axis=1)
    d2 = np.maximum(0.0, norms[:, None] + norms[None, :] - 2.0 * (z_knn @ z_knn.T))
    np.fill_diagonal(d2, -1.0)
    k_pca_eff = min(k_pca, n_sub - 1)
    k_graph_eff = min(k_graph, n_sub - 1)
    nbrs = np.argsort(d2, axis=1, kind="stable")[:, : k_pca_eff + 1]
    row_idx = np.arange(n_sub)[:, None]
    dists = np.sqrt(np.maximum(0.0, d2[row_idx, nbrs]))
    sigma = float(np.median(dists[:, 1 : k_graph_eff + 1])) + 1e-8

    edges: List[Tuple[int, int]] = []
    conds: List[float] = []
    edge_set = set()
    for i in range(n_sub):
        for pos in range(1, k_graph_eff + 1):
            j = int(nbrs[i, pos])
            key = (min(i, j), max(i, j))
            if key not in edge_set and i != j:
                edge_set.add(key)
                edges.append(key)
                conds.append(float(np.exp(-(dists[i, pos] ** 2) / (2.0 * sigma ** 2))))

    # Batched local tangent SVD across all N vertices simultaneously
    patches = x_c[nbrs]  # (N, k_pca_eff + 1, D)
    patches_c = patches - patches.mean(axis=1, keepdims=True)
    _, _, vt_batch = np.linalg.svd(patches_c, full_matrices=False)
    if vt_batch.shape[1] < max_d:
        pad = np.zeros(
            (n_sub, max_d - vt_batch.shape[1], vt_batch.shape[2]), dtype=np.float64
        )
        vt_batch = np.concatenate([vt_batch, pad], axis=1)
    bases_max = np.swapaxes(vt_batch[:, :max_d, :], 1, 2)  # (N, D, max_d)

    adj: List[List[int]] = [[] for _ in range(n_sub)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    tris: List[Tuple[int, int, int]] = []
    for u in range(n_sub):
        ns = sorted(w for w in adj[u] if w > u)
        for idx, v in enumerate(ns):
            for w in ns[idx + 1 :]:
                if (v, w) in edge_set:
                    tris.append((u, v, w))

    return x_c, edges, np.asarray(conds, dtype=np.float64), bases_max, tris


def evaluate_subsample_sheaf(
    x_sub: np.ndarray,
    d_slow: int = 2,
    k_graph: int = 8,
    k_pca: int = 20,
    group: str = "SO",
    sync_method: str = "spectral",
) -> Dict[str, float]:
    """Evaluate a single connection sheaf (O(d) or Z_2-synced SO(d)) + scalar baselines."""
    n_sub = x_sub.shape[0]
    x_c, edges, conds, bases_max, tris = _build_knn_and_tangent_bases(
        x_sub, k_graph=k_graph, k_pca=k_pca, max_d=max(d_slow, 2)
    )
    is_so = group.upper() == "SO"
    sheaf = SpecialOrthogonalConnectionSheaf(
        n_sub,
        edges,
        conds,
        d=d_slow,
        special_orthogonal=is_so,
        sync_method=sync_method,
        cached_triangles=tris,
    ).fit_from_bases(x_c, bases_max)
    m = sheaf.metrics()
    base = scalar_graph_baselines(n_sub, edges, conds, x_c)
    m["scalar_fiedler_lambda2"] = float(base["scalar_fiedler_lambda2"])
    m["total_expression_variance"] = float(base["total_expression_variance"])
    return m


def evaluate_subsample_bundle(
    x_sub: np.ndarray,
    k_graph: int = 8,
    k_pca: int = 20,
    sync_method: str = "spectral",
) -> Dict[str, float]:
    """Benchmark O(2), SO(2), SO(3), and scalar baselines on the same subsample in one pass."""
    n_sub = x_sub.shape[0]
    x_c, edges, conds, bases_3, tris = _build_knn_and_tangent_bases(
        x_sub, k_graph=k_graph, k_pca=k_pca, max_d=3
    )
    base = scalar_graph_baselines(n_sub, edges, conds, x_c)

    out: Dict[str, float] = {
        "scalar_fiedler_lambda2": float(base["scalar_fiedler_lambda2"]),
        "total_expression_variance": float(base["total_expression_variance"]),
    }
    specs = [
        ("o2", 2, False),
        ("so2", 2, True),
        ("so3", 3, True),
    ]
    for prefix, d_slow, is_so in specs:
        sheaf = SpecialOrthogonalConnectionSheaf(
            n_sub,
            edges,
            conds,
            d=d_slow,
            special_orthogonal=is_so,
            sync_method=sync_method,
            cached_triangles=tris,
        ).fit_from_bases(x_c, bases_3)
        m = sheaf.metrics()
        for k, v in m.items():
            out[f"{prefix}_{k}"] = float(v)
    return out


def verify_real_data_gauge_invariance(
    x_sub: np.ndarray,
    seed: int = 777,
    sync_method: str = "spectral",
) -> Dict[str, Any]:
    """Verify O(D) gauge invariance directly on real GSE147405 cells for O(2), SO(2), SO(3)."""
    rng = np.random.default_rng(seed)
    d_amb = x_sub.shape[1]
    q_rand, _ = np.linalg.qr(rng.standard_normal((d_amb, d_amb)))
    m_orig = evaluate_subsample_bundle(x_sub, sync_method=sync_method)
    m_rot = evaluate_subsample_bundle(x_sub @ q_rand.T, sync_method=sync_method)

    by_group: Dict[str, Dict[str, float]] = {}
    for g in ("o2", "so2", "so3"):
        by_group[g] = {
            "lambda_1_abs_diff": float(abs(m_orig[f"{g}_lambda_1"] - m_rot[f"{g}_lambda_1"])),
            "triangle_holonomy_abs_diff": float(
                abs(m_orig[f"{g}_mean_triangle_holonomy"] - m_rot[f"{g}_mean_triangle_holonomy"])
            ),
            "p90_holonomy_abs_diff": float(
                abs(m_orig[f"{g}_p90_triangle_holonomy"] - m_rot[f"{g}_p90_triangle_holonomy"])
            ),
            "dirichlet_energy_abs_diff": float(
                abs(m_orig[f"{g}_dirichlet_energy"] - m_rot[f"{g}_dirichlet_energy"])
            ),
        }

    return {
        "ambient_dim": int(d_amb),
        "q_det": float(np.linalg.det(q_rand)),
        "sync_method": sync_method,
        "lambda_1_abs_diff": by_group["so2"]["lambda_1_abs_diff"],
        "triangle_holonomy_abs_diff": by_group["so2"]["triangle_holonomy_abs_diff"],
        "p90_holonomy_abs_diff": by_group["so2"]["p90_holonomy_abs_diff"],
        "dirichlet_energy_abs_diff": by_group["so2"]["dirichlet_energy_abs_diff"],
        "by_group": by_group,
    }


def _add_unsupervised_joint_diagnostics(
    raw_samples: Dict[str, List[Dict[str, float]]],
    eligible_tps: Sequence[str],
) -> None:
    """Compute unsupervised Joint Multi-Scale Curvature + Fiedler Diagnostics.

    Standardizes strictly from the 0d baseline mean & std (never uses post-0d labels).
    """
    curv_keys = [
        "so2_mean_triangle_holonomy",
        "so2_p90_triangle_holonomy",
        "so2_lambda_1",
        "so3_mean_triangle_holonomy",
        "so3_p90_triangle_holonomy",
        "so3_lambda_1",
    ]
    base_rows = raw_samples["0d"]
    stats: Dict[str, Tuple[float, float]] = {}
    for k in curv_keys + ["scalar_fiedler_lambda2"]:
        vals = np.array([r[k] for r in base_rows], dtype=np.float64)
        stats[k] = (float(np.mean(vals)), max(float(np.std(vals)), 1e-8))

    for tp in eligible_tps:
        for row in raw_samples[tp]:
            z_curv_terms = [(row[k] - stats[k][0]) / stats[k][1] for k in curv_keys]
            z_curv = float(np.mean(z_curv_terms))
            z_fiedler = float(
                (row["scalar_fiedler_lambda2"] - stats["scalar_fiedler_lambda2"][0])
                / stats["scalar_fiedler_lambda2"][1]
            )
            row["z_multiscale_curvature"] = z_curv
            row["z_scalar_fiedler"] = z_fiedler
            row["joint_curvature_fiedler_l2"] = float(
                np.sqrt(max(0.0, z_curv) ** 2 + max(0.0, z_fiedler) ** 2)
            )
            row["joint_curvature_fiedler_linear"] = float(0.5 * z_curv + 0.5 * z_fiedler)


def analyze_cell_line(
    cell: str,
    n_sub: int,
    n_boot: int = 20,
    seed: int = 2026,
    sync_method: str = "spectral",
) -> Dict[str, Any]:
    """Run full Track 1A longitudinal O(2) vs SO(2) vs SO(3) evaluation on one cell line."""
    meta, norm, genes, g2i = load_cell_line_expression(cell)
    reps = build_unsupervised_representations(meta, norm, genes, n_hvg=256, n_pca=24)

    avail_mes = [g for g in MES_MARKERS if g in g2i]
    avail_epi = [g for g in EPI_MARKERS if g in g2i]
    time_counts = {tp: int((meta["Time"] == tp).sum()) for tp in ALL_TIMEPOINTS}

    marker_trajectory: Dict[str, Dict[str, float]] = {}
    for tp in ALL_TIMEPOINTS:
        idx_tp = np.where((meta["Time"] == tp).values)[0]
        if len(idx_tp) == 0:
            continue
        row: Dict[str, float] = {
            "n_cells": int(len(idx_tp)),
            "pseudotime_mean": float(meta["Pseudotime"].iloc[idx_tp].mean()),
            "pseudotime_std": float(meta["Pseudotime"].iloc[idx_tp].std()),
            "s_score_mean": float(meta["S.Score"].iloc[idx_tp].mean()),
            "g2m_score_mean": float(meta["G2M.Score"].iloc[idx_tp].mean()),
            "ncount_rna_mean": float(meta["nCount_RNA"].iloc[idx_tp].mean()),
        }
        for g in avail_mes + avail_epi:
            row[g] = float(norm[g2i[g], idx_tp].mean())
        row["mes_composite"] = float(np.mean([row[g] for g in avail_mes]))
        row["epi_composite"] = float(np.mean([row[g] for g in avail_epi]))
        marker_trajectory[tp] = row

    eligible_tps = [tp for tp in ALL_TIMEPOINTS if time_counts.get(tp, 0) >= n_sub]
    forward_tps = [tp for tp in FORWARD_TIMEPOINTS if tp in eligible_tps]

    metric_names = [
        "o2_mean_triangle_holonomy",
        "o2_p90_triangle_holonomy",
        "o2_lambda_1",
        "o2_dirichlet_energy",
        "o2_neg_det_triangle_frac",
        "so2_mean_triangle_holonomy",
        "so2_p90_triangle_holonomy",
        "so2_lambda_1",
        "so2_lambda_d_plus_1",
        "so2_spectral_gap",
        "so2_dirichlet_energy",
        "so2_neg_det_triangle_frac",
        "so2_neg_det_edge_frac",
        "so3_mean_triangle_holonomy",
        "so3_p90_triangle_holonomy",
        "so3_lambda_1",
        "so3_lambda_d_plus_1",
        "so3_spectral_gap",
        "so3_dirichlet_energy",
        "so3_neg_det_triangle_frac",
        "so3_neg_det_edge_frac",
        "scalar_fiedler_lambda2",
        "total_expression_variance",
        "z_multiscale_curvature",
        "z_scalar_fiedler",
        "joint_curvature_fiedler_l2",
        "joint_curvature_fiedler_linear",
    ]

    mode_results: Dict[str, Any] = {}
    for mode_name, x_mat in reps.items():
        rng = np.random.default_rng(seed)
        raw_samples: Dict[str, List[Dict[str, float]]] = {}
        for tp in eligible_tps:
            idx_tp = np.where((meta["Time"] == tp).values)[0]
            rows = []
            for _ in range(n_boot):
                sub = rng.choice(idx_tp, size=n_sub, replace=False)
                rows.append(evaluate_subsample_bundle(x_mat[sub], sync_method=sync_method))
            raw_samples[tp] = rows

        _add_unsupervised_joint_diagnostics(raw_samples, eligible_tps)

        summary_by_time: Dict[str, Dict[str, Dict[str, float]]] = {}
        for tp in eligible_tps:
            summary_by_time[tp] = {}
            for m in metric_names:
                vals = np.array([r[m] for r in raw_samples[tp]], dtype=np.float64)
                summary_by_time[tp][m] = {
                    "mean": float(np.mean(vals)),
                    "std": float(np.std(vals)),
                }

        auroc_vs_0d: Dict[str, Dict[str, Dict[str, float]]] = {}
        base_rows = raw_samples["0d"]
        for tp in eligible_tps:
            if tp == "0d":
                continue
            auroc_vs_0d[tp] = {}
            for m in metric_names:
                v0 = [r[m] for r in base_rows]
                vt = [r[m] for r in raw_samples[tp]]
                auc = float(roc_auc_score([0] * len(v0) + [1] * len(vt), v0 + vt))
                _, pval = mannwhitneyu(v0, vt, alternative="two-sided")
                auroc_vs_0d[tp][m] = {"auroc": auc, "p_value": float(pval)}

        peak_timing: Dict[str, str] = {}
        for m in metric_names:
            best_tp = max(
                forward_tps[1:],
                key=lambda tp: summary_by_time[tp][m]["mean"],
            )
            peak_timing[m] = best_tp

        mode_results[mode_name] = {
            "eligible_timepoints": eligible_tps,
            "summary_by_time": summary_by_time,
            "auroc_vs_0d": auroc_vs_0d,
            "forward_peak_timepoint": peak_timing,
        }

    # Gauge invariance test on real 0d subsample (spectral & MST)
    idx_0d = np.where((meta["Time"] == "0d").values)[0][:n_sub]
    gauge_check = verify_real_data_gauge_invariance(
        reps["pca24_regressed"][idx_0d], seed=777, sync_method=sync_method
    )
    gauge_check_mst = verify_real_data_gauge_invariance(
        reps["pca24_regressed"][idx_0d], seed=778, sync_method="mst"
    )

    overt_mes_peak = max(
        forward_tps[1:],
        key=lambda tp: marker_trajectory[tp]["mes_composite"],
    )

    return {
        "cell_line": cell,
        "n_genes_total": int(len(genes)),
        "n_cells_total": int(len(meta)),
        "n_sub_matched": int(n_sub),
        "n_bootstraps": int(n_boot),
        "sync_method": sync_method,
        "timepoint_counts": time_counts,
        "available_mes_markers": avail_mes,
        "available_epi_markers": avail_epi,
        "overt_mes_peak_timepoint": overt_mes_peak,
        "marker_trajectory": marker_trajectory,
        "gauge_invariance_real_data": gauge_check,
        "gauge_invariance_mst": gauge_check_mst,
        "representations": mode_results,
    }


def run_track1a() -> Dict[str, Any]:
    """Execute full Track 1A validation on GSE147405 and save JSON results."""
    t0 = time.perf_counter()
    provenance = verify_provenance([c for c, _ in CELL_LINE_CONFIGS])
    cell_results: Dict[str, Any] = {}
    for cell, n_sub in CELL_LINE_CONFIGS:
        print(
            f"[Track 1A] Analyzing real GSE147405 {cell} "
            f"(n_sub={n_sub}, 20 subsamples/tp, O(2) vs SO(2) vs SO(3))..."
        )
        cell_results[cell] = analyze_cell_line(
            cell, n_sub=n_sub, n_boot=20, seed=2026, sync_method="spectral"
        )

    runtime_s = time.perf_counter() - t0
    out = {
        "provenance": provenance,
        "config": {
            "groups_benchmarked": ["O(2)", "SO(2)", "SO(3)"],
            "z2_orientation_sync": "spectral_signed_laplacian_with_mst_fallback",
            "k_graph": 8,
            "k_pca": 20,
            "n_hvg": 256,
            "n_pca": 24,
            "excluded_eval_markers": sorted(EXCLUDED_EVAL_MARKERS),
            "zero_label_leakage": True,
        },
        "runtime_seconds": round(runtime_s, 3),
        "cell_lines": cell_results,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out_path = RESULTS_DIR / "track1a_emt_metrics.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"[Track 1A] Completed in {runtime_s:.2f}s -> {out_path}")
    return out


if __name__ == "__main__":
    run_track1a()
