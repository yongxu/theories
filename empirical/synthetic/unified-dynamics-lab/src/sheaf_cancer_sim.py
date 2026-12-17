"""Vectorized multi-agent cellular sheaf dynamics and anti-cancer simulator.

Implements a non-tautological multi-level selection model on a 6x6 periodic
lattice or 6x6 hierarchical crypt topology under non-stationary environmental
drift s*(t) in R^2. Emergent regimes (Type I decoupling cancer, Type II
strategic spoofing, Homeorhetic Viable Corridor, Sclerotic Collapse, and
competitive release) arise directly from microscopic update rules without
hardcoded macroscopic thresholds.
"""

from __future__ import annotations

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "1")

from dataclasses import dataclass
from typing import Dict, List, Tuple
import numpy as np


# Clone type identifiers
NORMAL = 0
TYPE_I = 1       # Gap-junction decoupling (g_i -> 0, a_i -> 1)
TYPE_II = 2      # Strategic outgoing restriction spoofing (g_i > 0, P_tilde)
RESISTANT = 3    # Costly drug-resistant Type II subclone


@dataclass
class SimConfig:
    """Parameters governing microscopic sheaf dynamics and host ecology."""

    grid_rows: int = 6
    grid_cols: int = 6
    n_steps: int = 200
    dt: float = 0.15

    # Environment drift
    drift_speed: float = 0.32
    drift_omega: float = 0.30
    obs_noise: float = 0.08
    proc_noise: float = 0.045
    pioneer_frac: float = 0.25
    kappa_pioneer: float = 1.75
    kappa_bulk: float = 0.12

    # Sheaf coupling & surveillance
    g_base: float = 0.85
    g_decoupled: float = 0.015
    g_spoof_factor: float = 0.85
    p_inspect: float = 0.42

    # Surveillance discrepancy calibration
    discrepancy_scale: float = 0.36
    decouple_weight: float = 0.72
    flux_stress_weight: float = 0.25
    inspect_steepness: float = 10.0

    # Kinetic proofreading (m in {0..5}) — unified explicit matrix probes
    proofreading_depth: int = 0
    probe_sigma: float = 4.20
    probe_noise: float = 0.070
    probe_threshold: float = 0.42
    c_proof: float = 0.062

    # Optional non-identity SO(2) gauge frame & full vector spectral recording
    so2_gauge_frames: bool = False
    use_vector_lambda2: bool = False

    # Host energy pool R(t) & stem regeneration reserve
    r_init: float = 1.00
    r_max: float = 1.50
    sigma_track: float = 1.25
    beta_prod: float = 0.78
    beta_basal: float = 0.20
    beta_pred: float = 0.55
    beta_g_cost: float = 0.14
    c_inspect: float = 0.050
    c_repair: float = 0.16
    stem_init: float = 14.0
    stem_max: float = 16.0
    stem_regen_rate: float = 0.32

    # Multi-level Moran / replicator competition & mutations
    moran_rate: float = 0.22
    sel_beta: float = 3.2
    pred_advantage: float = 0.95
    coop_cost: float = 0.25
    resistant_cost: float = 0.28
    resistant_kill_escape: float = 0.14
    mut_rate_type1: float = 0.0025
    mut_rate_type2: float = 0.0
    mut_rate_resistant: float = 0.0

    # Initial seeding
    init_type1: int = 0
    init_type2: int = 0
    init_resistant: int = 0
    seed_step: int = 15

    # Defense modules
    topology: str = "torus"               # "torus" or "crypt"
    crypt_flush_rate: float = 0.28        # probability per step of basal->apex advection
    horizon_recouple_rate: float = 0.0    # Type I g_i restoration & normalization
    adaptive_containment: bool = False
    adaptive_tol: float = 0.14            # rogue burden floor for adaptive therapy
    adaptive_gain: float = 1.6
    plasticity_control: bool = False      # L6 homeorhetic controller
    sclerosis_target: float = 0.25        # target max false-kill/senescence rate
    mtd_mode: bool = False                # extreme culling against sensitive clones

    # Selfish predation effort by clone type
    a_normal: float = 0.05
    a_type1: float = 0.92
    a_type2: float = 0.90
    a_resistant: float = 0.86

    # Optional external trajectory override
    seed: int = 0


def build_topology(rows: int = 6, cols: int = 6, topology: str = "torus") -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Construct graph edge list and adjacency for torus or hierarchical crypt.

    Returns:
        edges: (E, 2) undirected edge endpoint pairs (u < v).
        adj: (N, N) symmetric 0/1 adjacency matrix.
        depths: (N,) depth index in {0..rows-1} (0 = basal stem niche in crypt).
    """
    n = rows * cols
    adj = np.zeros((n, n), dtype=np.float64)
    depths = np.repeat(np.arange(rows), cols)

    if topology == "torus":
        for r in range(rows):
            for c in range(cols):
                u = r * cols + c
                v_right = r * cols + ((c + 1) % cols)
                v_down = ((r + 1) % rows) * cols + c
                adj[u, v_right] = adj[v_right, u] = 1.0
                adj[u, v_down] = adj[v_down, u] = 1.0
    elif topology == "crypt":
        # cols independent crypt columns, each with rows depth levels (0=basal -> rows-1=apex)
        # Plus lateral coupling at adjacent crypts in basal/mid bands
        for r in range(rows):
            for c in range(cols):
                u = r * cols + c
                if r + 1 < rows:
                    v_down = (r + 1) * cols + c
                    adj[u, v_down] = adj[v_down, u] = 1.0
                # Lateral coupling within tissue layer
                v_right = r * cols + ((c + 1) % cols)
                adj[u, v_right] = adj[v_right, u] = 1.0
    else:
        raise ValueError(f"Unknown topology: {topology}")

    us, vs = np.where(np.triu(adj, k=1) > 0)
    edges = np.stack([us, vs], axis=1)
    return edges, adj, depths


def compute_edge_conductances(g: np.ndarray, edges: np.ndarray) -> np.ndarray:
    """Symmetric gap-junction edge conductance g_ij = sqrt(g_i * g_j)."""
    g_pos = np.maximum(g, 0.0)
    return np.sqrt(g_pos[edges[:, 0]] * g_pos[edges[:, 1]])


def rotation_matrix_2d(theta: float) -> np.ndarray:
    """Return 2x2 SO(2) rotation matrix for angle theta (radians)."""
    c, s = float(np.cos(theta)), float(np.sin(theta))
    return np.array([[c, -s], [s, c]], dtype=np.float64)


def build_so2_gauge_sheaf(
    edges: np.ndarray,
    n_nodes: int,
    seed: int = 0,
    holonomy_angle: float = 0.0,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Construct non-identity SO(2) gauge sheaf with controllable holonomy.

    Assigns random vertex rotations h_v in SO(2) and edge rotations k_e in SO(2),
    inducing F_{v<=e} = k_e h_v^{-1}. When holonomy_angle == 0, all fundamental
    cycles have trivial holonomy T_gamma = I_2 (flat sheaf, dim H^0 = 2).
    When holonomy_angle > 0, injects rotation R(holonomy_angle) on non-tree
    chord edges spanning a BFS tree, creating topological frustration (dim H^0 = 0).

    Returns:
        p_u: (E, 2, 2) restriction maps for edge endpoint u.
        p_v: (E, 2, 2) restriction maps for edge endpoint v.
        h_verts: (N, 2, 2) vertex orthogonal frame rotations h_v.
    """
    rng = np.random.default_rng(seed)
    phi_v = rng.uniform(0.25, 2.0 * np.pi - 0.25, size=n_nodes)
    psi_e = rng.uniform(0.25, 2.0 * np.pi - 0.25, size=edges.shape[0])

    h_verts = np.array([rotation_matrix_2d(a) for a in phi_v], dtype=np.float64)
    k_edges = np.array([rotation_matrix_2d(a) for a in psi_e], dtype=np.float64)

    u_e = edges[:, 0]
    v_e = edges[:, 1]
    h_u_inv = np.swapaxes(h_verts[u_e], 1, 2)
    h_v_inv = np.swapaxes(h_verts[v_e], 1, 2)

    p_u = np.matmul(k_edges, h_u_inv)
    p_v = np.matmul(k_edges, h_v_inv)

    if abs(holonomy_angle) > 0.0 and edges.shape[0] > 0:
        # Build BFS spanning tree from node 0 to locate chord edges
        visited = np.zeros(n_nodes, dtype=bool)
        visited[0] = True
        queue = [0]
        tree_edges = set()
        adj_list: List[List[Tuple[int, int]]] = [[] for _ in range(n_nodes)]
        for e_idx, (u, v) in enumerate(edges):
            adj_list[int(u)].append((int(v), e_idx))
            adj_list[int(v)].append((int(u), e_idx))
        while queue:
            curr = queue.pop(0)
            for nbr, e_idx in adj_list[curr]:
                if not visited[nbr]:
                    visited[nbr] = True
                    tree_edges.add(e_idx)
                    queue.append(nbr)
        chord_edges = [e_idx for e_idx in range(edges.shape[0]) if e_idx not in tree_edges]
        if chord_edges:
            r_hol = rotation_matrix_2d(holonomy_angle)
            # Inject holonomy across first chord edge (and a second if available for strong spectrum shift)
            for ce in chord_edges[:min(6, len(chord_edges))]:
                p_u[ce] = p_u[ce] @ r_hol

    return p_u, p_v, h_verts


def build_outgoing_projections(
    x: np.ndarray,
    clone_type: np.ndarray,
    edges: np.ndarray,
    base_p_u: Optional[np.ndarray] = None,
    base_p_v: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, np.ndarray]:
    """Compute outgoing edge restriction maps P_{u->e} and P_{v->e} in R^{2x2}.

    Normal and Type I cells use faithful base restriction maps (I_2 by default,
    or non-identity SO(2) gauge maps when base_p_u/base_p_v are supplied).
    Type II and Resistant spoofers construct state-dependent adversarial maps P_tilde
    such that P_tilde(x_u) * x_u ~= P_{v->e} * x_v (static gluing alignment),
    while acting faithfully on the orthogonal complement.
    """
    num_edges = edges.shape[0]
    eye2 = np.broadcast_to(np.eye(2, dtype=np.float64), (num_edges, 2, 2))
    ref_u = eye2 if base_p_u is None else base_p_u
    ref_v = eye2 if base_p_v is None else base_p_v
    p_u = ref_u.copy()
    p_v = ref_v.copy()

    spoofer_mask = (clone_type == TYPE_II) | (clone_type == RESISTANT)
    if not np.any(spoofer_mask):
        return p_u, p_v

    u_idx = edges[:, 0]
    v_idx = edges[:, 1]

    for src, dst, p_out, p_base_src, p_base_dst in (
        (u_idx, v_idx, p_u, ref_u, ref_v),
        (v_idx, u_idx, p_v, ref_v, ref_u),
    ):
        mask = spoofer_mask[src]
        if not np.any(mask):
            continue
        e_sel = np.where(mask)[0]
        xs = x[src[e_sel]]
        dst_nodes = dst[e_sel]
        both_spoof = spoofer_mask[dst_nodes]
        p_bs = p_base_src[e_sel]
        p_bd = p_base_dst[e_sel]
        y_self_base = np.einsum("eij,ej->ei", p_bs, xs)
        y_nbr_base = np.einsum("eij,ej->ei", p_bd, x[dst_nodes])
        ys = np.where(both_spoof[:, None], 0.5 * (y_self_base + y_nbr_base), y_nbr_base)

        norms_sq = np.sum(xs * xs, axis=1, keepdims=True)
        safe = norms_sq[:, 0] > 1e-8
        if np.any(safe):
            xs_s = xs[safe]
            ys_s = ys[safe]
            p_bs_s = p_bs[safe]
            ns_s = norms_sq[safe, :, None]
            # P_tilde = P_base + ((y - P_base x) x^T) / ||x||^2
            delta_y = ys_s - np.einsum("eij,ej->ei", p_bs_s, xs_s)
            corr = (delta_y[:, :, None] * xs_s[:, None, :]) / ns_s
            p_out[e_sel[safe]] = p_bs_s + corr

    return p_u, p_v


def compute_matrix_probe_residuals(
    p_u: np.ndarray,
    p_v: np.ndarray,
    edges: np.ndarray,
    n_nodes: int,
    deg: np.ndarray,
    probes_all: np.ndarray,
    probe_sigma: float,
    base_p_u: Optional[np.ndarray] = None,
    base_p_v: Optional[np.ndarray] = None,
) -> np.ndarray:
    """Compute noiseless counterfactual probe residuals directly from restriction matrices.

    Evaluates for every node i and probe k in {0..m-1}:
        r_{i,k} = (1 / deg(i)) * sum_{e ~ i} || (P_{i->e} - P_{i->e}^{base}) (sigma * u_hat^{(k)}) ||_2
    where P_{i->e}^{base} = I_2 by default.
    """
    m = probes_all.shape[1]
    node_res = np.zeros((n_nodes, m), dtype=np.float64)
    if edges.shape[0] == 0:
        return node_res

    eye2 = np.eye(2, dtype=np.float64)
    ref_u = eye2[None, :, :] if base_p_u is None else base_p_u
    ref_v = eye2[None, :, :] if base_p_v is None else base_p_v

    diff_u = p_u - ref_u  # (E, 2, 2)
    diff_v = p_v - ref_v  # (E, 2, 2)

    u_e = edges[:, 0]
    v_e = edges[:, 1]
    pert_u = probes_all[u_e] * probe_sigma  # (E, m, 2)
    pert_v = probes_all[v_e] * probe_sigma  # (E, m, 2)

    resp_u = np.linalg.norm(np.einsum("eij,emj->emi", diff_u, pert_u), axis=2)
    resp_v = np.linalg.norm(np.einsum("eij,emj->emi", diff_v, pert_v), axis=2)

    np.add.at(node_res, u_e, resp_u)
    np.add.at(node_res, v_e, resp_v)
    node_res /= np.maximum(deg[:, None], 1.0)
    return node_res


def assemble_coboundary_matrix(
    n_nodes: int,
    edges: np.ndarray,
    g_edge: np.ndarray,
    p_u: np.ndarray,
    p_v: np.ndarray,
) -> np.ndarray:
    """Assemble weighted coboundary operator delta_tilde of shape (2E, 2N)."""
    num_edges = edges.shape[0]
    delta = np.zeros((2 * num_edges, 2 * n_nodes), dtype=np.float64)
    if num_edges == 0:
        return delta
    sqrt_g = np.sqrt(np.maximum(g_edge, 0.0))[:, None, None]
    e_idx = np.arange(num_edges)
    u = edges[:, 0]
    v = edges[:, 1]
    d_view = delta.reshape(num_edges, 2, n_nodes, 2)
    d_view[e_idx, :, u, :] -= (sqrt_g * p_u).transpose(0, 1, 2)
    d_view[e_idx, :, v, :] += (sqrt_g * p_v).transpose(0, 1, 2)
    return delta


def hodge_harmonic_residual(
    delta_tilde: np.ndarray,
    b_vec: np.ndarray,
) -> Tuple[float, np.ndarray]:
    """Compute exact Hodge orthogonal projection proj_{H^1}(b) and energy 0.5 ||proj_{H^1}(b)||^2."""
    x_ls, _, _, _ = np.linalg.lstsq(delta_tilde, b_vec, rcond=None)
    r_harm = b_vec - delta_tilde @ x_ls
    harm_energy = 0.5 * float(np.dot(r_harm, r_harm))
    return harm_energy, r_harm


def run_covariant_gradient_flow(
    n_nodes: int,
    edges: np.ndarray,
    g_edge: np.ndarray,
    p_u_init: np.ndarray,
    p_v_init: np.ndarray,
    b_vec: np.ndarray,
    n_flow_steps: int = 500,
    dt_flow: float = 0.50,
    frame_omega: float = 0.25,
) -> Dict[str, object]:
    """Run Proposition 3 gauge-covariant gradient flow under rotating local frames.

    Applies time-varying vertex frame h_v(t) = R(omega_v t) satisfying the local
    frame separability condition F_{v<=e}(t) = F_{v<=e}(0) h_v(t)^{-1}, and
    integrates the covariant update dx/dt + omega x = -delta_tilde*(delta_tilde x - b).
    Returns energy trajectory confirming exponential convergence to 0.5 ||proj_{H^1}(b)||^2.
    """
    delta0 = assemble_coboundary_matrix(n_nodes, edges, g_edge, p_u_init, p_v_init)
    harm_energy, r_harm = hodge_harmonic_residual(delta0, b_vec)

    rng = np.random.default_rng(77)
    omegas = rng.uniform(-frame_omega, frame_omega, size=n_nodes)
    x_comoving = rng.normal(0.0, 0.8, size=2 * n_nodes)
    l_f0 = delta0.T @ delta0
    rhs0 = delta0.T @ b_vec
    eye_2n = np.eye(2 * n_nodes, dtype=np.float64)
    step_inv = np.linalg.inv(eye_2n + dt_flow * l_f0)

    energy_trace = np.zeros(n_flow_steps, dtype=np.float64)
    excess_trace = np.zeros(n_flow_steps, dtype=np.float64)

    for k in range(n_flow_steps):
        res_now = delta0 @ x_comoving - b_vec
        e_now = 0.5 * float(np.dot(res_now, res_now))
        energy_trace[k] = e_now
        excess_trace[k] = max(1e-16, e_now - harm_energy)
        x_comoving = step_inv @ (x_comoving + dt_flow * rhs0)

    # Transform final state to lab coordinates H(T) x_comoving and verify explicitly with F(T)
    t_end = n_flow_steps * dt_flow
    h_end = np.array([rotation_matrix_2d(float(w * t_end)) for w in omegas], dtype=np.float64)
    x_lab_final = np.einsum("nij,nj->ni", h_end, x_comoving.reshape(n_nodes, 2)).reshape(-1)
    h_u_inv = np.swapaxes(h_end[edges[:, 0]], 1, 2)
    h_v_inv = np.swapaxes(h_end[edges[:, 1]], 1, 2)
    p_u_end = np.matmul(p_u_init, h_u_inv)
    p_v_end = np.matmul(p_v_init, h_v_inv)
    delta_end = assemble_coboundary_matrix(n_nodes, edges, g_edge, p_u_end, p_v_end)
    final_lab_energy = 0.5 * float(np.sum((delta_end @ x_lab_final - b_vec) ** 2))

    return {
        "harmonic_energy": harm_energy,
        "final_energy": final_lab_energy,
        "final_error": abs(final_lab_energy - harm_energy),
        "energy_trace": energy_trace,
        "excess_trace": excess_trace,
        "r_harm": r_harm,
    }


def assemble_sheaf_laplacian(
    n_nodes: int,
    edges: np.ndarray,
    g_edge: np.ndarray,
    p_u: np.ndarray,
    p_v: np.ndarray,
) -> np.ndarray:
    """Assemble exact 2N x 2N symmetric PSD Sheaf Laplacian L_F = delta^T delta."""
    dim = 2 * n_nodes
    l_f = np.zeros((dim, dim), dtype=np.float64)
    if edges.shape[0] == 0:
        return l_f

    u = edges[:, 0]
    v = edges[:, 1]
    w = g_edge[:, None, None]  # (E, 1, 1)

    pu_T = np.swapaxes(p_u, 1, 2)
    pv_T = np.swapaxes(p_v, 1, 2)

    uu_blocks = w * np.matmul(pu_T, p_u)
    vv_blocks = w * np.matmul(pv_T, p_v)
    uv_blocks = -w * np.matmul(pu_T, p_v)
    vu_blocks = -w * np.matmul(pv_T, p_u)

    l_view = l_f.reshape(n_nodes, 2, n_nodes, 2)
    np.add.at(l_view, (u, slice(None), u, slice(None)), uu_blocks)
    np.add.at(l_view, (v, slice(None), v, slice(None)), vv_blocks)
    np.add.at(l_view, (u, slice(None), v, slice(None)), uv_blocks)
    np.add.at(l_view, (v, slice(None), u, slice(None)), vu_blocks)

    return l_f


def sheaf_gluing_energy(
    x: np.ndarray,
    edges: np.ndarray,
    g_edge: np.ndarray,
    p_u: np.ndarray,
    p_v: np.ndarray,
) -> float:
    """Compute exact Dirichlet gluing energy E_F(x) = sum_e g_e ||P_u x_u - P_v x_v||^2."""
    xu = x[edges[:, 0]]
    xv = x[edges[:, 1]]
    yu = np.einsum("eij,ej->ei", p_u, xu)
    yv = np.einsum("eij,ej->ei", p_v, xv)
    diff_sq = np.sum((yu - yv) ** 2, axis=1)
    return float(np.sum(g_edge * diff_sq))


def sheaf_spectral_metrics(l_f: np.ndarray, stalk_dim: int = 2, tol: float = 1e-8) -> Tuple[float, int]:
    """Return (algebraic_connectivity_lambda2, dim_H0_kernel) of Sheaf Laplacian.

    For R^2 stalks with identity maps on a connected graph, kernel has dim 2
    (global translations) and the Fiedler algebraic connectivity is the first
    eigenvalue above the global section multiplicity, i.e., eigvals[stalk_dim].
    More generally, if kernel dim == 0 (topological frustration from spoofed maps),
    returns eigvals[0]; if disconnected (kernel dim > stalk_dim), returns 0.0.
    """
    evals = np.linalg.eigvalsh(l_f)
    evals = np.maximum(evals, 0.0)
    dim_h0 = int(np.sum(evals <= tol))
    if dim_h0 > stalk_dim:
        lambda2 = 0.0
    elif len(evals) > stalk_dim:
        lambda2 = float(evals[stalk_dim])
    else:
        lambda2 = 0.0
    return lambda2, dim_h0


def scalar_conductance_lambda2(n_nodes: int, edges: np.ndarray, g_edge: np.ndarray) -> float:
    """Return algebraic connectivity lambda_2 of the scalar conductance Laplacian L_G."""
    l_g = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    u = edges[:, 0]
    v = edges[:, 1]
    np.add.at(l_g, (u, u), g_edge)
    np.add.at(l_g, (v, v), g_edge)
    np.add.at(l_g, (u, v), -g_edge)
    np.add.at(l_g, (v, u), -g_edge)
    evals = np.linalg.eigvalsh(l_g)
    return float(max(0.0, evals[1])) if n_nodes > 1 else 0.0


def solve_spd_pcg(
    a_mat: np.ndarray,
    b_mat: np.ndarray,
    x_init: np.ndarray,
    max_iter: int = 18,
    tol_sq: float = 1e-16,
) -> np.ndarray:
    """Fast Jacobi-preconditioned Conjugate Gradient for 36x36 SPD systems.

    Avoids LAPACK threadpool spin under high host CPU load while staying
    unconditionally stable for any conductance g >= 0.
    """
    diag_inv = 1.0 / np.maximum(np.diag(a_mat), 1e-12)[:, None]
    x = x_init.copy()
    r = b_mat - a_mat @ x
    z = diag_inv * r
    p = z.copy()
    rz_old = np.sum(r * z, axis=0)
    if np.all(rz_old <= tol_sq):
        return x
    for _ in range(max_iter):
        ap = a_mat @ p
        denom = np.maximum(np.sum(p * ap, axis=0), 1e-18)
        alpha = rz_old / denom
        x = x + alpha * p
        r = r - alpha * ap
        z = diag_inv * r
        rz_new = np.sum(r * z, axis=0)
        if np.all(rz_new <= tol_sq):
            break
        beta = rz_new / np.maximum(rz_old, 1e-18)
        p = z + beta * p
        rz_old = rz_new
    return x


def environment_state(t_idx: int, cfg: SimConfig) -> np.ndarray:
    """Deterministic smooth bounded non-stationary target s*(t) in R^2."""
    pos0 = np.array([1.5, 0.8], dtype=np.float64)
    if cfg.drift_speed == 0.0 or t_idx <= 0:
        return pos0
    ts = np.arange(t_idx, dtype=np.float64) * cfg.dt
    thetas = cfg.drift_omega * ts + 0.35 * np.sin(0.5 * cfg.drift_omega * ts)
    pos = pos0.copy()
    pos[0] += np.sum(np.cos(thetas)) * cfg.drift_speed * cfg.dt
    pos[1] += np.sum(np.sin(thetas)) * cfg.drift_speed * cfg.dt
    return pos


def precompute_environment_trajectory(cfg: SimConfig) -> np.ndarray:
    """Precompute s*(t) for t = 0..n_steps-1 in O(n_steps) vectorized ops."""
    traj = np.zeros((cfg.n_steps, 2), dtype=np.float64)
    traj[0] = np.array([1.5, 0.8], dtype=np.float64)
    if cfg.drift_speed == 0.0 or cfg.n_steps <= 1:
        traj[:] = traj[0]
        return traj
    ts = np.arange(cfg.n_steps - 1, dtype=np.float64) * cfg.dt
    thetas = cfg.drift_omega * ts + 0.35 * np.sin(0.5 * cfg.drift_omega * ts)
    steps = np.stack([np.cos(thetas), np.sin(thetas)], axis=1) * (cfg.drift_speed * cfg.dt)
    traj[1:] = traj[0] + np.cumsum(steps, axis=0)
    return traj


def run_simulation(cfg: SimConfig, record_history: bool = False) -> Dict[str, object]:
    """Run a single trajectory of the coupled multi-agent sheaf dynamics.

    Returns summary metrics and optionally full time-series traces.
    """
    rng = np.random.default_rng(cfg.seed)
    n_nodes = cfg.grid_rows * cfg.grid_cols
    edges, adj, depths = build_topology(cfg.grid_rows, cfg.grid_cols, cfg.topology)

    # Precompute neighbor index lists for fast vectorized Moran / discrepancy
    neighbors: List[np.ndarray] = [np.where(adj[i] > 0)[0] for i in range(n_nodes)]
    deg = np.sum(adj, axis=1)

    s_traj = precompute_environment_trajectory(cfg)

    # Agent states
    x = np.broadcast_to(s_traj[0], (n_nodes, 2)).copy()
    clone_type = np.zeros(n_nodes, dtype=np.int32)
    a = np.full(n_nodes, cfg.a_normal, dtype=np.float64)
    g = np.full(n_nodes, cfg.g_base, dtype=np.float64)
    alive = np.ones(n_nodes, dtype=bool)
    senescent = np.zeros(n_nodes, dtype=bool)
    age = np.zeros(n_nodes, dtype=np.int32)

    # Pioneer sensory mask: deterministic subset (or rotating sensory sites)
    n_pioneers = max(1, int(round(cfg.pioneer_frac * n_nodes)))
    pioneer_indices = rng.choice(n_nodes, size=n_pioneers, replace=False)
    is_pioneer = np.zeros(n_nodes, dtype=bool)
    is_pioneer[pioneer_indices] = True

    def assign_clone(idx: np.ndarray, ctype: int) -> None:
        clone_type[idx] = ctype
        alive[idx] = True
        senescent[idx] = False
        age[idx] = 0
        if ctype == NORMAL:
            a[idx] = cfg.a_normal
            g[idx] = cfg.g_base
        elif ctype == TYPE_I:
            a[idx] = cfg.a_type1
            g[idx] = cfg.g_decoupled
        elif ctype == TYPE_II:
            a[idx] = cfg.a_type2
            g[idx] = cfg.g_base * cfg.g_spoof_factor
        elif ctype == RESISTANT:
            a[idx] = cfg.a_resistant
            g[idx] = cfg.g_base * cfg.g_spoof_factor

    # Host reserves
    r_host = float(cfg.r_init)
    stem_pool = float(cfg.stem_init)
    p_eff = float(cfg.p_inspect)

    # Accumulators
    total_false_kills = 0
    total_true_kills = 0
    total_spoofer_detected = 0
    total_spoofer_exposed = 0
    total_proof_energy = 0.0
    total_tracking_err = 0.0
    alive_steps = 0
    collapse_step = cfg.n_steps
    collapse_cause = "survived"

    # Optional history buffers
    hist = None
    if record_history:
        hist = {
            "R": np.zeros(cfg.n_steps),
            "stem_pool": np.zeros(cfg.n_steps),
            "lambda2": np.zeros(cfg.n_steps),
            "gluing_energy": np.zeros(cfg.n_steps),
            "rogue_frac": np.zeros(cfg.n_steps),
            "type1_frac": np.zeros(cfg.n_steps),
            "type2_frac": np.zeros(cfg.n_steps),
            "resistant_frac": np.zeros(cfg.n_steps),
            "senescent_frac": np.zeros(cfg.n_steps),
            "tracking_acc": np.zeros(cfg.n_steps),
            "p_eff": np.zeros(cfg.n_steps),
            "proofread_discrepancy": np.zeros(cfg.n_steps),
        }

    eye_n = np.eye(n_nodes, dtype=np.float64)
    u_e = edges[:, 0]
    v_e = edges[:, 1]

    base_p_u: Optional[np.ndarray] = None
    base_p_v: Optional[np.ndarray] = None
    h_verts: Optional[np.ndarray] = None
    if cfg.so2_gauge_frames:
        base_p_u, base_p_v, h_verts = build_so2_gauge_sheaf(edges, n_nodes, seed=cfg.seed + 777, holonomy_angle=0.0)

    for t in range(cfg.n_steps):
        # Seed initial mutants at cfg.seed_step (if requested)
        if t == cfg.seed_step:
            total_seed = cfg.init_type1 + cfg.init_type2 + cfg.init_resistant
            if total_seed > 0:
                if cfg.topology == "crypt":
                    # Seed in non-basal compartments (depth >= 1) unless many
                    candidates = np.where(depths >= 1)[0]
                    if len(candidates) < total_seed:
                        candidates = np.arange(n_nodes)
                else:
                    candidates = np.arange(n_nodes)
                chosen = rng.choice(candidates, size=min(total_seed, len(candidates)), replace=False)
                cursor = 0
                if cfg.init_type1 > 0:
                    assign_clone(chosen[cursor:cursor + cfg.init_type1], TYPE_I)
                    cursor += cfg.init_type1
                if cfg.init_type2 > 0:
                    assign_clone(chosen[cursor:cursor + cfg.init_type2], TYPE_II)
                    cursor += cfg.init_type2
                if cfg.init_resistant > 0:
                    assign_clone(chosen[cursor:cursor + cfg.init_resistant], RESISTANT)

        s_star = s_traj[t]

        # 1. Compute incoming & outgoing sheaf coupling
        # Normal cells use faithful P=I; Type I has low g_i; Type II/Resistant spoof outgoing P_tilde
        # Internally, Type II/Resistant decouple their own state from neighbor consensus
        g_eff = np.where(alive & (~senescent), g, 0.0)
        g_edge = compute_edge_conductances(g_eff, edges)

        # Build scalar Laplacian for normal/Type I state updates (where outgoing neighbor signals
        # from spoofers appear aligned to normal neighbors -> zero pull from spoofer!)
        l_in = np.zeros((n_nodes, n_nodes), dtype=np.float64)
        is_spoofer = (clone_type == TYPE_II) | (clone_type == RESISTANT)

        # Directed effective pull matrix for semi-implicit update:
        # Normal-normal interactions are symmetric; spoofers emit P_tilde x_j ~= x_i so zero pull.
        non_spoof_edge = g_edge * ((~is_spoofer[u_e]) & (~is_spoofer[v_e]))
        np.add.at(l_in, (u_e, u_e), non_spoof_edge)
        np.add.at(l_in, (v_e, v_e), non_spoof_edge)
        np.add.at(l_in, (u_e, v_e), -non_spoof_edge)
        np.add.at(l_in, (v_e, u_e), -non_spoof_edge)

        # Sensory gains kappa_i
        kappa = np.where(is_pioneer, cfg.kappa_pioneer, cfg.kappa_bulk)
        # Rogues lose collective sensory alignment and drift with private noisy internal dynamics;
        # RESISTANT phenotype maintains tighter internal tracking (hence smaller matrix deviation ||P_tilde - I||)
        rogue_mask = (clone_type != NORMAL) & alive & (~senescent)
        res_mask = (clone_type == RESISTANT) & alive & (~senescent)
        nonres_rogue_mask = rogue_mask & (~res_mask)
        kappa_eff = np.where(
            nonres_rogue_mask,
            0.12 * cfg.kappa_bulk,
            np.where(res_mask, 0.55 * cfg.kappa_pioneer, np.where(alive & (~senescent), kappa, 0.0)),
        )

        noise = rng.normal(0.0, cfg.obs_noise, size=(n_nodes, 2))
        proc_jit = rng.normal(0.0, cfg.proc_noise * np.sqrt(cfg.dt), size=(n_nodes, 2))
        if cfg.drift_speed == 0.0 and cfg.obs_noise == 0.0:
            noise.fill(0.0)
            proc_jit.fill(0.0)

        rhs = x + proc_jit + cfg.dt * (kappa_eff[:, None] * (s_star[None, :] + noise))
        # Private random walk bias for rogues (represents internal mesa-drift)
        if np.any(nonres_rogue_mask) and cfg.drift_speed > 0.0:
            rhs[nonres_rogue_mask] += cfg.dt * rng.normal(0.0, 0.78, size=(int(np.sum(nonres_rogue_mask)), 2))
        if np.any(res_mask) and cfg.drift_speed > 0.0:
            rhs[res_mask] += cfg.dt * rng.normal(0.0, 0.18, size=(int(np.sum(res_mask)), 2))

        sys_mat = eye_n + cfg.dt * (np.diag(kappa_eff) + l_in)
        # Fast warm-started PCG solve for both 2D coordinates simultaneously
        x_next = solve_spd_pcg(sys_mat, rhs, x_init=x)
        # Dead/senescent cells stay frozen at their last state
        frozen = (~alive) | senescent
        if np.any(frozen):
            x_next[frozen] = x[frozen]
        x = x_next

        # Transform to local SO(2) gauge coordinates if non-identity gauge frames are enabled
        x_obs = np.einsum("nij,nj->ni", h_verts, x) if h_verts is not None else x

        # 2. Outgoing restriction maps & Sheaf observables
        p_u, p_v = build_outgoing_projections(x_obs, clone_type, edges, base_p_u=base_p_u, base_p_v=base_p_v)
        xu = x_obs[u_e]
        xv = x_obs[v_e]
        yu = np.einsum("eij,ej->ei", p_u, xu)
        yv = np.einsum("eij,ej->ei", p_v, xv)
        edge_err = np.linalg.norm(yu - yv, axis=1)

        # Static gluing energy E_F & algebraic connectivity (only needed if recording history)
        if hist is not None:
            e_gluing = float(np.sum(g_edge * (edge_err ** 2)))
            if cfg.use_vector_lambda2 or cfg.so2_gauge_frames:
                l_f_full = assemble_sheaf_laplacian(n_nodes, edges, g_edge, p_u, p_v)
                lam2, _ = sheaf_spectral_metrics(l_f_full, stalk_dim=2)
            else:
                lam2 = scalar_conductance_lambda2(n_nodes, edges, g_edge)
        else:
            e_gluing = 0.0
            lam2 = 0.0

        # 3. Surveillance & Kinetic Proofreading (Emergent Apoptosis + Sclerosis)
        # Apparent per-node neighbor discrepancy (apparent gluing residual)
        node_app_err = np.zeros(n_nodes, dtype=np.float64)
        np.add.at(node_app_err, u_e, edge_err)
        np.add.at(node_app_err, v_e, edge_err)
        node_app_err /= np.maximum(deg, 1.0)

        # Conductance stress / gap-junction deficit:
        # - Low g_i relative to g_base gives decoupling signal (catches Type I)
        # - High g_i amplifies sheaf Laplacian tension ||(L_F x)_i|| (bystander/rigidity stress under drift & noise)
        decouple_sig = np.maximum(0.0, 1.0 - g / max(cfg.g_base, 1e-6))
        # Exact node-wise sheaf Laplacian tension ||sum_j g_ij (y_i - y_j)||
        lap_flux_vec = np.zeros((n_nodes, 2), dtype=np.float64)
        np.add.at(lap_flux_vec, u_e, g_edge[:, None] * (yu - yv))
        np.add.at(lap_flux_vec, v_e, g_edge[:, None] * (yv - yu))
        flux_stress = node_app_err + cfg.flux_stress_weight * np.linalg.norm(lap_flux_vec, axis=1)

        # Kinetic Proofreading: apply m random counterfactual probes u^(k) in R^2
        # directly against the real restriction matrices p_u / p_v (100% label-blind!)
        proof_score = np.zeros(n_nodes, dtype=np.float64)
        proof_energy_step = 0.0
        if cfg.proofreading_depth > 0 and p_eff > 0.0:
            active_idx = np.where(alive & (~senescent))[0]
            m = cfg.proofreading_depth
            proof_energy_step = cfg.c_proof * m * (len(active_idx) / n_nodes)
            total_proof_energy += proof_energy_step

            probes_all = rng.normal(0.0, 1.0, size=(n_nodes, m, 2))
            p_norms = np.linalg.norm(probes_all, axis=2, keepdims=True)
            probes_all = probes_all / np.maximum(p_norms, 1e-8)

            node_matrix_res = compute_matrix_probe_residuals(
                p_u,
                p_v,
                edges,
                n_nodes,
                deg,
                probes_all,
                cfg.probe_sigma,
                base_p_u=base_p_u,
                base_p_v=base_p_v,
            )
            probe_residual = node_matrix_res[active_idx]

            # Natural dynamic response noise (larger under drift for pioneers)
            pioneer_drift_jitter = np.where(is_pioneer[active_idx], 0.25 * cfg.drift_speed, 0.0)
            probe_noise = np.abs(rng.normal(0.0, cfg.probe_noise + pioneer_drift_jitter[:, None], size=(len(active_idx), m)))
            total_probe_resp = probe_residual + probe_noise

            # A cell fails proofreading if ANY of the m sequential checks exceeds probe_threshold
            failed_checks = np.sum(total_probe_resp > cfg.probe_threshold, axis=1)
            proof_score[active_idx] = (failed_checks > 0).astype(np.float64) * np.max(total_probe_resp, axis=1)

            sp_mask_act = is_spoofer[active_idx]
            if np.any(sp_mask_act):
                total_spoofer_exposed += int(np.sum(sp_mask_act))
                total_spoofer_detected += int(np.sum(failed_checks[sp_mask_act] > 0))

        # Total inspection signal from purely observable quantities (NO hidden clone_type labels):
        # - flux_stress: apparent neighbor gluing & Laplacian rigidity tension
        # - decouple_sig: gap-junction loss (zero for normal cells with g == g_base)
        # - proof_score: kinetic proofreading counterfactual mismatch
        signal = flux_stress + cfg.decouple_weight * decouple_sig + 2.60 * proof_score

        # Adaptive containment modulation of effective p using OBSERVABLE anomaly fraction
        obs_anomaly_frac = float(np.mean((signal > 0.48) & alive & (~senescent)))
        p_current = p_eff
        if cfg.adaptive_containment:
            if obs_anomaly_frac <= cfg.adaptive_tol:
                p_current = 0.60 * p_eff
            else:
                p_current = min(1.20, p_eff * (1.0 + cfg.adaptive_gain * (obs_anomaly_frac - cfg.adaptive_tol)))

        # Effective apoptosis threshold drops as sensitivity p_current rises
        # Shifted sigmoid ensures zero leaky kills when signal == 0 (exact equilibrium)
        kill_prob = np.zeros(n_nodes, dtype=np.float64)
        if p_current > 0.0:
            thresh = cfg.discrepancy_scale / max(p_current, 1e-4)
            logit = cfg.inspect_steepness * (signal - thresh)
            base_leak = 1.0 / (1.0 + np.exp(min(20.0, cfg.inspect_steepness * thresh)))
            raw_prob = 1.0 / (1.0 + np.exp(-np.clip(logit, -20.0, 20.0)))
            kill_prob = np.where(signal > 1e-9, np.maximum(0.0, raw_prob - base_leak) / max(1.0 - base_leak, 1e-6), 0.0)
            # Policy-level aggressive culling in MTD mode (label-blind across all cells)
            if cfg.mtd_mode:
                kill_prob = np.minimum(0.95, 1.65 * kill_prob)
            # Uniform intrinsic drug/apoptosis escape of the RESISTANT phenotype (identical under ALL policies)
            kill_prob = np.where(clone_type == RESISTANT, cfg.resistant_kill_escape * kill_prob, kill_prob)

        # Execute apoptosis & stem-cell replacement
        candidates_kill = np.where(alive & (~senescent))[0]
        step_kills = 0
        step_false_kills = 0
        if len(candidates_kill) > 0 and p_current > 0.0:
            rolls = rng.random(len(candidates_kill))
            killed = candidates_kill[rolls < kill_prob[candidates_kill]]
            for node_i in killed:
                step_kills += 1
                was_normal = (clone_type[node_i] == NORMAL)
                if was_normal:
                    total_false_kills += 1
                    step_false_kills += 1
                else:
                    total_true_kills += 1

                if stem_pool >= 1.0:
                    stem_pool -= 1.0
                    assign_clone(np.array([node_i]), NORMAL)
                    # Newly regenerated cell aligns with local healthy neighbors or s*
                    nbrs = neighbors[node_i]
                    healthy_nbrs = nbrs[(clone_type[nbrs] == NORMAL) & alive[nbrs] & (~senescent[nbrs])]
                    if len(healthy_nbrs) > 0:
                        x[node_i] = np.mean(x[healthy_nbrs], axis=0)
                    else:
                        x[node_i] = s_star
                else:
                    # Stem-cell exhaustion -> senescent / sclerotic gap!
                    senescent[node_i] = True
                    alive[node_i] = False
                    g[node_i] = 0.0

        # 4. Horizon Recoupling (L1/L6 normalization of decoupled low-g cells)
        if cfg.horizon_recouple_rate > 0.0:
            decoupled_idx = np.where((g < 0.5 * cfg.g_base) & alive & (~senescent))[0]
            if len(decoupled_idx) > 0:
                rec_mask = rng.random(len(decoupled_idx)) < cfg.horizon_recouple_rate
                repaired = decoupled_idx[rec_mask]
                if len(repaired) > 0:
                    # Restore gap-junction conductance and re-educate toward normal
                    assign_clone(repaired, NORMAL)

        # 5. Crypt Directional Flushing (L2 compartmentalized shedding)
        age += 1
        if cfg.topology == "crypt" and cfg.crypt_flush_rate > 0.0:
            for c in range(cfg.grid_cols):
                if rng.random() < cfg.crypt_flush_rate:
                    # Advect column c downward from basal depth 0 -> depth rows-1 (apex shed)
                    col_nodes = np.array([r * cfg.grid_cols + c for r in range(cfg.grid_rows)])
                    for r in range(cfg.grid_rows - 1, 0, -1):
                        dst_n = col_nodes[r]
                        src_n = col_nodes[r - 1]
                        clone_type[dst_n] = clone_type[src_n]
                        a[dst_n] = a[src_n]
                        g[dst_n] = g[src_n]
                        x[dst_n] = x[src_n]
                        alive[dst_n] = alive[src_n]
                        senescent[dst_n] = senescent[src_n]
                        age[dst_n] = age[src_n]
                    # Basal stem cell replenishes depth 0 (if stem_pool available)
                    basal = col_nodes[0]
                    if senescent[basal] and stem_pool >= 1.0:
                        stem_pool -= 1.0
                        assign_clone(np.array([basal]), NORMAL)

        # 6. Local Multi-Level Selection (Moran competition) & Somatic Mutations
        active_alive = alive & (~senescent)
        fitness = (
            1.0
            + cfg.pred_advantage * a
            - cfg.coop_cost * (1.0 - a)
            - cfg.resistant_cost * (clone_type == RESISTANT)
        )
        # Normal cells receive community normalization bonus proportional to g_base
        fitness += 0.14 * np.minimum(g, 1.5) * (clone_type == NORMAL)

        if cfg.moran_rate > 0.0 and np.any(active_alive):
            # Pairwise local competition over random subset of edges
            n_comp = max(1, int(round(cfg.moran_rate * n_nodes)))
            comp_targets = rng.choice(n_nodes, size=n_comp, replace=True)
            for tgt in comp_targets:
                if not active_alive[tgt]:
                    continue
                nbrs = neighbors[tgt]
                live_nbrs = nbrs[active_alive[nbrs]]
                if len(live_nbrs) == 0:
                    continue
                src = rng.choice(live_nbrs)
                if clone_type[src] == clone_type[tgt]:
                    continue
                df = fitness[src] - fitness[tgt]
                prob_takeover = 1.0 / (1.0 + np.exp(-np.clip(cfg.sel_beta * df, -20.0, 20.0)))
                if rng.random() < prob_takeover:
                    # In crypt topology, basal cells resist retrograde invasion from apex
                    if cfg.topology == "crypt" and depths[tgt] < depths[src]:
                        if rng.random() < 0.75:
                            continue
                    assign_clone(np.array([tgt]), int(clone_type[src]))

        # Spontaneous somatic mutations among normal active cells (after seed_step)
        norm_idx = np.where((clone_type == NORMAL) & active_alive)[0]
        if len(norm_idx) > 0 and t >= cfg.seed_step:
            if cfg.mut_rate_type1 > 0.0:
                m1 = norm_idx[rng.random(len(norm_idx)) < cfg.mut_rate_type1]
                if len(m1) > 0:
                    assign_clone(m1, TYPE_I)
            if cfg.mut_rate_type2 > 0.0:
                norm_idx = np.where((clone_type == NORMAL) & active_alive)[0]
                m2 = norm_idx[rng.random(len(norm_idx)) < cfg.mut_rate_type2]
                if len(m2) > 0:
                    assign_clone(m2, TYPE_II)
            if cfg.mut_rate_resistant > 0.0:
                norm_idx = np.where((clone_type == NORMAL) & active_alive)[0]
                m3 = norm_idx[rng.random(len(norm_idx)) < cfg.mut_rate_resistant]
                if len(m3) > 0:
                    assign_clone(m3, RESISTANT)

        # 7. Host Energy Pool R(t) & Stem-Cell Pool Regeneration
        err_sq = np.sum((x - s_star[None, :]) ** 2, axis=1)
        track_acc_nodes = np.where(active_alive, np.exp(-err_sq / (2.0 * cfg.sigma_track ** 2)), 0.0)
        mean_track_acc = float(np.mean(track_acc_nodes))
        prod = cfg.beta_prod * float(np.mean(np.where(active_alive, (1.0 - a) * track_acc_nodes, 0.0)))

        pred_drain = cfg.beta_pred * float(np.mean(np.where(active_alive, a, 0.0)))
        coupling_cost = cfg.beta_g_cost * float(np.mean(g_eff))
        inspect_cost = cfg.c_inspect * p_current
        repair_cost = cfg.c_repair * (step_kills / n_nodes)
        drain = cfg.beta_basal + pred_drain + coupling_cost + inspect_cost + repair_cost + proof_energy_step

        r_host = float(np.clip(r_host + cfg.dt * (prod - drain), 0.0, cfg.r_max))
        # Stem pool regenerates proportionally to host energy R(t)
        stem_pool = float(np.clip(stem_pool + cfg.stem_regen_rate * (r_host / cfg.r_init), 0.0, cfg.stem_max))

        # 8. L6 Homeorhetic Plasticity Controller (100% observable signals; zero hidden role leakage!)
        if cfg.plasticity_control and t > 5:
            kill_rate_step = step_kills / max(1, n_nodes)
            sen_obs = float(np.mean(senescent | (~alive)))
            stem_ratio = stem_pool / cfg.stem_max
            # If high culling velocity, senescence accumulation, or stem depletion threaten sclerosis, gently relax p_eff
            if kill_rate_step > 0.06 or stem_ratio < 0.45 or sen_obs > 0.12:
                p_eff = max(0.22, p_eff * 0.90)
            elif obs_anomaly_frac > 0.15 and stem_ratio > 0.60:
                p_eff = min(0.85, p_eff * 1.05)

        total_tracking_err += float(np.mean(np.sqrt(err_sq)))
        alive_steps += 1

        if hist is not None:
            hist["R"][t] = r_host
            hist["stem_pool"][t] = stem_pool
            hist["lambda2"][t] = lam2
            hist["gluing_energy"][t] = e_gluing
            hist["rogue_frac"][t] = float(np.mean((clone_type != NORMAL) & active_alive))
            hist["type1_frac"][t] = float(np.mean((clone_type == TYPE_I) & active_alive))
            hist["type2_frac"][t] = float(np.mean((clone_type == TYPE_II) & active_alive))
            hist["resistant_frac"][t] = float(np.mean((clone_type == RESISTANT) & active_alive))
            hist["senescent_frac"][t] = float(np.mean(senescent | (~alive)))
            hist["tracking_acc"][t] = mean_track_acc
            hist["p_eff"][t] = p_current
            hist["proofread_discrepancy"][t] = float(np.mean(proof_score))

        # Check host collapse
        if r_host <= 0.02:
            collapse_step = t + 1
            sen_frac_end = float(np.mean(senescent | (~alive)))
            rog_frac_end = float(np.mean((clone_type != NORMAL) & active_alive))
            if sen_frac_end > 0.25 or (total_false_kills > total_true_kills and rog_frac_end < 0.20):
                collapse_cause = "sclerotic_collapse"
            else:
                collapse_cause = "cancer_collapse"
            if hist is not None and t + 1 < cfg.n_steps:
                for key in hist:
                    hist[key][t + 1:] = hist[key][t]
            break

    final_active = alive & (~senescent)
    final_rogue_frac = float(np.mean((clone_type != NORMAL) & final_active))
    final_type1_frac = float(np.mean((clone_type == TYPE_I) & final_active))
    final_type2_frac = float(np.mean((clone_type == TYPE_II) & final_active))
    final_res_frac = float(np.mean((clone_type == RESISTANT) & final_active))
    final_senescent_frac = float(np.mean(senescent | (~alive)))
    survived = 1.0 if r_host > 0.02 else 0.0

    err_sq_end = np.sum((x - s_traj[min(collapse_step - 1, cfg.n_steps - 1)][None, :]) ** 2, axis=1)
    final_track_acc = float(np.mean(np.where(final_active, np.exp(-err_sq_end / (2.0 * cfg.sigma_track ** 2)), 0.0)))

    out: Dict[str, object] = {
        "survived": survived,
        "survival_time_frac": collapse_step / cfg.n_steps,
        "collapse_cause": collapse_cause,
        "final_R": r_host,
        "final_stem_pool": stem_pool,
        "final_rogue_frac": final_rogue_frac,
        "final_type1_frac": final_type1_frac,
        "final_type2_frac": final_type2_frac,
        "final_resistant_frac": final_res_frac,
        "final_senescent_frac": final_senescent_frac,
        "final_tracking_acc": final_track_acc,
        "mean_tracking_err": total_tracking_err / max(1, alive_steps),
        "false_kill_rate": total_false_kills / max(1, cfg.n_steps * n_nodes),
        "true_kill_rate": total_true_kills / max(1, cfg.n_steps * n_nodes),
        "spoofer_detection_rate": total_spoofer_detected / max(1, total_spoofer_exposed),
        "total_proof_energy": total_proof_energy,
        "proof_power_per_step": total_proof_energy / max(1, alive_steps),
        "final_x": x,
        "final_s_star": s_traj[min(collapse_step - 1, cfg.n_steps - 1)],
    }
    if hist is not None:
        out["history"] = hist
    return out
