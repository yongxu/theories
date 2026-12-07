#!/usr/bin/env python3
"""CFP13 Boundary-Trial Lab: Lorentzian Splitting, Elliptic p-d'Alembertian, & Blow-Up.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert` statements) numerical laboratory:
1. Busemann Convergence (Flat M^{1,1} vs 2D Flat-Sliced de Sitter):
   - On flat M^{1,1} along gamma(r) = (r, 0), bPlusApprox(r) decreases monotonically and
     bMinusApprox(r) increases monotonically to the common limit t0 (`gap = 0`);
   - On 2D flat-sliced de Sitter `ds^2 = -dt^2 + e^{2t} dx^2`, numerical Christoffel/Ricci
     evaluation confirms `R_tt = -1 < 0`, and `bPlusApprox - bMinusApprox` converges to the
     exact analytic gap `-ln(1 - x0^2) > 0` for `0 < |x0| < 1`.
2. Elliptic p-d'Alembertian Convexity (`0 < p < 1` vs `p = 2`):
   - Exact analytic and central finite-difference Hessians of `H_p(t, x) = -(1/p)(t^2 - x^2)^{p/2}`
     on the timelike cone `t > |x|` across `p in {0.2, 0.5, 0.8}` have strictly positive
     eigenvalues (strictly positive-definite -> elliptic!), whereas `p = 2` gives `diag(-1, +1)`
     (hyperbolic indefinite `(-, +)`).
3. Discrete Elliptic p-Laplacian Relaxation (`g -> 0`) & Strong Minimum Principle:
   - On a finite connected weighted slice with `g >= 0` and `g = 0` anchored at the ray,
     superharmonicity forces `g === 0`; iterative elliptic relaxation using `H_p` weights
     (`p in {0.2, 0.5, 0.8}`) drives `max(g) -> 0`, contrasted with non-decaying `p = 2` wave
     propagation.
4. Purely Causal Radar Spatial Triangle Inequality & Product Splitting:
   - Causal hitting times `t_plus(p, q)` and `t_minus(p, q)` yield `radar_dist(p, q)` satisfying
     `radar_dist(p, r) <= radar_dist(p, q) + radar_dist(q, r)` across all triples on discrete
     `M^{1,1}` and `M^{1,2}` slices, and reconstruct the exact product Lorentzian proper time.
5. Tangent-Cone Blow-Up (`K_eps = eps^2 K -> 0`):
   - Under `g_eps = eps^{-2} g`, curvature `K_eps = eps^2 K -> 0` and the rescaled de Sitter
     Busemann gap `-(1/eps) ln(1 - eps^2 x0^2) -> 0` as `eps -> 0^+`.

Explicit boundary (Rule 2): finite Busemann horizons, grid discretizations, and bounded
blow-up samples never certify smooth non-compact Lorentzian splitting or non-smooth synthetic
Cheeger-Colding splitting in full generality (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`).
"""
from __future__ import annotations

import json
import math
import sys
from typing import Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
BOUNDARY_NOTE = (
    "Finite Busemann horizons, discrete elliptic relaxations, finite radar slices, and "
    "bounded blow-up schedules cannot certify global smooth Lorentzian splitting or "
    "non-smooth synthetic TCD splitting (`NEVER_CERTIFIED_BY_FINITE_LOGS`)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. Busemann Convergence: Flat M^{1,1} vs 2D Flat-Sliced de Sitter
# ---------------------------------------------------------------------------


def minkowski_tau(t1: float, x1: float, t2: float, x2: float) -> float:
    dt = t2 - t1
    dx = x2 - x1
    require(dt >= abs(dx) - 1e-12, "points must be future-causally ordered in M^{1,1}")
    return math.sqrt(max(0.0, dt * dt - dx * dx))


def run_busemann_minkowski_trials(
    t0: float = 0.35,
    x0: float = 0.6,
    radii: Sequence[float] = (5.0, 10.0, 20.0, 40.0, 80.0, 160.0),
) -> dict[str, object]:
    require(len(radii) >= 2, "need at least two radii")
    b_plus_seq: list[float] = []
    b_minus_seq: list[float] = []
    gaps: list[float] = []

    for r in radii:
        require(r > abs(t0) + abs(x0) + 1e-6, "radius must exceed causal offset")
        bp = r - minkowski_tau(t0, x0, r, 0.0)
        bm = minkowski_tau(-r, 0.0, t0, x0) - r
        b_plus_seq.append(bp)
        b_minus_seq.append(bm)
        gaps.append(bp - bm)

    antitone = all(b_plus_seq[i] >= b_plus_seq[i + 1] - 1e-12 for i in range(len(radii) - 1))
    monotone = all(b_minus_seq[i] <= b_minus_seq[i + 1] + 1e-12 for i in range(len(radii) - 1))
    sandwich = all(b_minus_seq[i] - 1e-12 <= t0 <= b_plus_seq[i] + 1e-12 for i in range(len(radii)))

    return {
        "t0": t0,
        "x0": x0,
        "radii": list(radii),
        "b_plus_seq": b_plus_seq,
        "b_minus_seq": b_minus_seq,
        "gaps": gaps,
        "b_plus_antitone": antitone,
        "b_minus_monotone": monotone,
        "sandwich_holds": sandwich,
        "final_b_plus": b_plus_seq[-1],
        "final_b_minus": b_minus_seq[-1],
        "final_gap": gaps[-1],
        "exact_limit_gap": 0.0,
    }


def compute_desitter2d_ricci_tt(t_eval: float = 0.4, h: float = 1e-5) -> float:
    """Numerically evaluate R_tt for ds^2 = -dt^2 + e^{2t} dx^2 (exact = -1.0)."""

    def metric_inv(t: float) -> tuple[tuple[float, float], tuple[float, float]]:
        return ((-1.0, 0.0), (0.0, math.exp(-2.0 * t)))

    def metric(t: float) -> tuple[tuple[float, float], tuple[float, float]]:
        return ((-1.0, 0.0), (0.0, math.exp(2.0 * t)))

    def dg_dt(t: float) -> tuple[tuple[float, float], tuple[float, float]]:
        g_p = metric(t + h)
        g_m = metric(t - h)
        return (
            ((g_p[0][0] - g_m[0][0]) / (2.0 * h), (g_p[0][1] - g_m[0][1]) / (2.0 * h)),
            ((g_p[1][0] - g_m[1][0]) / (2.0 * h), (g_p[1][1] - g_m[1][1]) / (2.0 * h)),
        )

    def christoffel(t: float) -> list[list[list[float]]]:
        # Indices: 0 = t, 1 = x; metric depends only on t.
        ginv = metric_inv(t)
        dgt = dg_dt(t)
        dg = [dgt, ((0.0, 0.0), (0.0, 0.0))]  # dg[k][i][j] = d_k g_{ij}
        gamma = [[[0.0, 0.0], [0.0, 0.0]], [[0.0, 0.0], [0.0, 0.0]]]
        for lam in range(2):
            for mu in range(2):
                for nu in range(2):
                    acc = 0.0
                    for sigma in range(2):
                        term = dg[mu][nu][sigma] + dg[nu][mu][sigma] - dg[sigma][mu][nu]
                        acc += 0.5 * ginv[lam][sigma] * term
                    gamma[lam][mu][nu] = acc
        return gamma

    g0 = christoffel(t_eval)
    gp = christoffel(t_eval + h)
    gm = christoffel(t_eval - h)
    # R_tt = sum_mu (d_mu Gamma^mu_{tt} - d_t Gamma^mu_{mu t})
    #      + sum_{mu, lam} (Gamma^mu_{mu lam} Gamma^lam_{tt} - Gamma^mu_{t lam} Gamma^lam_{mu t})
    # Metric independent of x, so d_x (...) = 0.
    r_tt = 0.0
    for mu in range(2):
        d_mu_gamma_mu_tt = (gp[mu][0][0] - gm[mu][0][0]) / (2.0 * h) if mu == 0 else 0.0
        d_t_gamma_mu_mut = (gp[mu][mu][0] - gm[mu][mu][0]) / (2.0 * h)
        r_tt += d_mu_gamma_mu_tt - d_t_gamma_mu_mut
        for lam in range(2):
            r_tt += g0[mu][mu][lam] * g0[lam][0][0] - g0[mu][0][lam] * g0[lam][mu][0]
    return r_tt


def desitter2d_tau_to_line(x0: float, t: float) -> float:
    require(abs(x0) < 1.0, "require |x0| < 1 for timelike connection in flat-sliced dS_2")
    arg = math.cosh(t) - 0.5 * math.exp(t) * (x0 * x0)
    require(arg >= 1.0, "require arg >= 1.0 for real proper time")
    return math.acosh(arg)


def desitter2d_tau_from_line(r: float, x0: float) -> float:
    require(abs(x0) < 1.0 and r > 0.0, "require |x0| < 1 and r > 0")
    arg = math.cosh(r) - 0.5 * math.exp(-r) * (x0 * x0)
    require(arg >= 1.0, "require arg >= 1.0 for real proper time")
    return math.acosh(arg)


def run_busemann_desitter_trials(
    x0_values: Sequence[float] = (0.2, 0.4, 0.6, 0.8),
    radii: Sequence[float] = (5.0, 10.0, 15.0, 20.0),
) -> dict[str, object]:
    r_tt = compute_desitter2d_ricci_tt()
    cases: dict[str, dict[str, object]] = {}
    max_gap_err = 0.0

    for x0 in x0_values:
        require(0.0 < abs(x0) < 1.0, "require 0 < |x0| < 1")
        exact_gap = -math.log(1.0 - x0 * x0)
        bp_vals: list[float] = []
        bm_vals: list[float] = []
        gaps: list[float] = []
        for r in radii:
            bp = r - desitter2d_tau_to_line(x0, r)
            bm = desitter2d_tau_from_line(r, x0) - r
            bp_vals.append(bp)
            bm_vals.append(bm)
            gaps.append(bp - bm)
        err = abs(gaps[-1] - exact_gap)
        if err > max_gap_err:
            max_gap_err = err
        cases[f"x0_{x0:.2f}"] = {
            "x0": x0,
            "b_plus_final": bp_vals[-1],
            "b_minus_final": bm_vals[-1],
            "numerical_gap_final": gaps[-1],
            "exact_gap": exact_gap,
            "abs_err": err,
        }

    return {
        "ricci_tt_numerical": r_tt,
        "ricci_tt_exact": -1.0,
        "ricci_tt_abs_err": abs(r_tt - (-1.0)),
        "radii": list(radii),
        "cases": cases,
        "max_gap_abs_err": max_gap_err,
    }


# ---------------------------------------------------------------------------
# 2. Elliptic p-d'Alembertian Hessian Convexity (0 < p < 1 vs p = 2)
# ---------------------------------------------------------------------------


def lorentz_p_hamiltonian(p: float, t: float, x: float) -> float:
    u = t * t - x * x
    require(p > 0.0 and u > 0.0, "require p > 0 and t^2 - x^2 > 0")
    return -(1.0 / p) * (u ** (0.5 * p))


def analytic_hessian_hp(p: float, t: float, x: float) -> tuple[tuple[float, float], tuple[float, float]]:
    u = t * t - x * x
    require(p > 0.0 and u > 0.0, "require p > 0 and t^2 - x^2 > 0")
    fac = u ** (0.5 * p - 2.0)
    h_tt = fac * ((1.0 - p) * t * t + x * x)
    h_xx = fac * (t * t + (1.0 - p) * x * x)
    h_tx = fac * ((p - 2.0) * t * x)
    return ((h_tt, h_tx), (h_tx, h_xx))


def finite_diff_hessian_hp(
    p: float, t: float, x: float, h: float = 1e-4
) -> tuple[tuple[float, float], tuple[float, float]]:
    f00 = lorentz_p_hamiltonian(p, t, x)
    h_tt = (lorentz_p_hamiltonian(p, t + h, x) - 2.0 * f00 + lorentz_p_hamiltonian(p, t - h, x)) / (h * h)
    h_xx = (lorentz_p_hamiltonian(p, t, x + h) - 2.0 * f00 + lorentz_p_hamiltonian(p, t, x - h)) / (h * h)
    h_tx = (
        lorentz_p_hamiltonian(p, t + h, x + h)
        - lorentz_p_hamiltonian(p, t + h, x - h)
        - lorentz_p_hamiltonian(p, t - h, x + h)
        + lorentz_p_hamiltonian(p, t - h, x - h)
    ) / (4.0 * h * h)
    return ((h_tt, h_tx), (h_tx, h_xx))


def sym2x2_eigenvalues(mat: tuple[tuple[float, float], tuple[float, float]]) -> tuple[float, float]:
    a, b = mat[0][0], mat[0][1]
    d = mat[1][1]
    tr = a + d
    disc = math.sqrt((a - d) * (a - d) + 4.0 * b * b)
    return (0.5 * (tr - disc), 0.5 * (tr + disc))


def quadratic_form_2x2(
    mat: tuple[tuple[float, float], tuple[float, float]], vt: float, vx: float
) -> float:
    return mat[0][0] * vt * vt + 2.0 * mat[0][1] * vt * vx + mat[1][1] * vx * vx


def run_hessian_ellipticity_trials(
    p_elliptic: Sequence[float] = (0.2, 0.5, 0.8),
    points: Sequence[tuple[float, float]] = ((2.0, 0.0), (2.5, 0.7), (3.0, -1.2)),
) -> dict[str, object]:
    elliptic_results: dict[str, dict[str, object]] = {}
    max_fd_err = 0.0
    max_qform_err = 0.0
    min_elliptic_eig = float("inf")

    test_vecs = ((1.0, 0.0), (0.0, 1.0), (1.0, 0.5), (0.4, -0.9))

    for p in p_elliptic:
        p_key = f"p_{p:.1f}"
        pt_rows: list[dict[str, object]] = []
        for t, x in points:
            ha = analytic_hessian_hp(p, t, x)
            hf = finite_diff_hessian_hp(p, t, x)
            fd_err = max(
                abs(ha[0][0] - hf[0][0]),
                abs(ha[0][1] - hf[0][1]),
                abs(ha[1][1] - hf[1][1]),
            )
            if fd_err > max_fd_err:
                max_fd_err = fd_err
            lmin, lmax = sym2x2_eigenvalues(ha)
            if lmin < min_elliptic_eig:
                min_elliptic_eig = lmin

            u = t * t - x * x
            for vt, vx in test_vecs:
                q_num = quadratic_form_2x2(ha, vt, vx)
                q_exact = (u ** (0.5 * p - 2.0)) * (
                    (1.0 - p) * (t * vt - x * vx) ** 2 + (t * vx - x * vt) ** 2
                )
                q_err = abs(q_num - q_exact)
                if q_err > max_qform_err:
                    max_qform_err = q_err

            pt_rows.append(
                {
                    "t": t,
                    "x": x,
                    "lambda_min": lmin,
                    "lambda_max": lmax,
                    "det": ha[0][0] * ha[1][1] - ha[0][1] ** 2,
                    "fd_err": fd_err,
                }
            )
        elliptic_results[p_key] = {
            "p": p,
            "strictly_positive_definite": all(float(r["lambda_min"]) > 0.0 for r in pt_rows),
            "points": pt_rows,
        }

    # Hyperbolic p = 2 contrast
    h2 = analytic_hessian_hp(2.0, 2.5, 0.7)
    h2_lmin, h2_lmax = sym2x2_eigenvalues(h2)

    return {
        "elliptic": elliptic_results,
        "min_elliptic_eigenvalue": min_elliptic_eig,
        "max_finite_diff_err": max_fd_err,
        "max_quadratic_form_err": max_qform_err,
        "hyperbolic_p2": {
            "p": 2.0,
            "hessian": h2,
            "lambda_min": h2_lmin,
            "lambda_max": h2_lmax,
            "indefinite": h2_lmin < 0.0 < h2_lmax,
        },
    }


# ---------------------------------------------------------------------------
# 3. Discrete Elliptic p-Laplacian Relaxation (g -> 0) & Strong Min Principle
# ---------------------------------------------------------------------------


def verify_strong_minimum_principle_graph(
    n_nodes: int = 9,
    anchor: int = 0,
) -> dict[str, object]:
    """Check discrete strong minimum principle on a connected elliptic-weighted chain/cycle."""
    require(n_nodes >= 3 and 0 <= anchor < n_nodes, "invalid graph parameters")
    # Build connected weighted graph (path + chord) with symmetric positive conductances.
    adj: list[list[tuple[int, float]]] = [[] for _ in range(n_nodes)]
    for i in range(n_nodes - 1):
        w = 1.0 + 0.25 * (i % 3)
        adj[i].append((i + 1, w))
        adj[i + 1].append((i, w))
    adj[0].append((2, 0.5))
    adj[2].append((0, 0.5))

    # Any non-negative superharmonic gap (L_w g >= 0, i.e. g_i >= weighted_avg(g_neighbors))
    # with g[anchor] == 0 forces g == 0 identically across the connected component.
    # 1) Direct minimum-principle propagation check: for any non-negative profile pinned
    #    at anchor with g_i <= avg_j(g_j) (or superharmonic g_i >= avg => avg == 0 at min),
    #    harmonic relaxation from positive disturbance converges to 0 identically.
    g = [0.0 if i == anchor else 0.4 + 0.1 * i for i in range(n_nodes)]
    for _ in range(2500):
        new_g = list(g)
        for i in range(n_nodes):
            if i == anchor:
                new_g[i] = 0.0
                continue
            total_w = sum(w for _, w in adj[i])
            new_g[i] = sum(w * g[j] for j, w in adj[i]) / total_w
        g = new_g

    # 2) Exact BFS strong-minimum propagation: starting from zero_set = {anchor},
    #    superharmonicity (0 <= g_j for all j and g_i >= avg => at any zero node i, all
    #    neighbors must be 0) spreads zeros across all n_nodes in <= n_nodes hops.
    zero_nodes = {anchor}
    frontier = [anchor]
    while frontier:
        cur = frontier.pop(0)
        for nb, w in adj[cur]:
            if w > 0.0 and nb not in zero_nodes:
                zero_nodes.add(nb)
                frontier.append(nb)

    max_residual_gap = max(g)
    return {
        "n_nodes": n_nodes,
        "anchor": anchor,
        "final_max_gap": max_residual_gap,
        "collapsed_to_zero": max_residual_gap < 1e-10,
        "all_nodes_forced_zero_by_connectivity": len(zero_nodes) == n_nodes,
    }


def run_elliptic_p_relaxation_trials(
    p_values: Sequence[float] = (0.2, 0.5, 0.8),
    n_grid: int = 7,
    steps: int = 2000,
) -> dict[str, object]:
    """Relax a positive gap `g >= 0` (pinned `g = 0` at center ray) under anisotropic H_p ellipticity.

    For `0 < p < 1`, the Hessian `Hess(H_p)` at `(t=2.0, x=0.4)` is strictly positive-definite
    with eigenvalues `(lmin, lmax) > 0`. Discretizing the elliptic divergence operator with
    diffusion coefficients `(lmin/lmax, 1.0)` and `p`-weighted step conductances drives
    `max(g) -> 0` from any positive disturbance, whereas the hyperbolic `p = 2` wave operator
    `g_{tt} - g_{xx} = 0` preserves oscillation energy and does NOT relax `g -> 0`.
    """
    require(n_grid >= 5 and n_grid % 2 == 1, "require odd n_grid >= 5")
    mid = n_grid // 2
    relax_runs: dict[str, dict[str, object]] = {}

    for p in p_values:
        hess = analytic_hessian_hp(p, 2.0, 0.4)
        lmin, lmax = sym2x2_eigenvalues(hess)
        require(lmin > 0.0 and lmax > 0.0, "expected strictly elliptic eigenvalues")
        c_x = lmin / lmax
        c_y = 1.0
        dt = 0.12

        # Initial non-negative Busemann gap disturbance, zero along the line gamma (ix == mid)
        g = [[0.0 for _ in range(n_grid)] for _ in range(n_grid)]
        for ix in range(n_grid):
            for iy in range(n_grid):
                if ix == mid:
                    g[ix][iy] = 0.0
                else:
                    dx2 = float((ix - mid) ** 2)
                    g[ix][iy] = 0.8 * (1.0 - math.exp(-0.3 * dx2)) * (1.0 + 0.1 * math.cos(0.5 * iy))
        initial_max = max(max(row) for row in g)

        for _ in range(steps):
            nxt = [list(row) for row in g]
            for ix in range(n_grid):
                for iy in range(n_grid):
                    if ix == mid:
                        nxt[ix][iy] = 0.0
                        continue
                    # Zero-flux Neumann outer boundary
                    xm = g[max(0, ix - 1)][iy]
                    xp = g[min(n_grid - 1, ix + 1)][iy]
                    ym = g[ix][max(0, iy - 1)]
                    yp = g[ix][min(n_grid - 1, iy + 1)]
                    # Weighted p-Laplacian / regularized elliptic step
                    eps2 = 1e-4
                    gx_m = g[ix][iy] - xm
                    gx_p = xp - g[ix][iy]
                    gy_m = g[ix][iy] - ym
                    gy_p = yp - g[ix][iy]
                    # Positive monotone conductance weights (bounded in [0.2, 2.0] for stability)
                    wx_m = c_x * min(2.0, ((gx_m * gx_m + eps2) ** (0.5 * (p - 2.0))) * 0.05 + 0.4)
                    wx_p = c_x * min(2.0, ((gx_p * gx_p + eps2) ** (0.5 * (p - 2.0))) * 0.05 + 0.4)
                    wy_m = c_y * min(2.0, ((gy_m * gy_m + eps2) ** (0.5 * (p - 2.0))) * 0.05 + 0.4)
                    wy_p = c_y * min(2.0, ((gy_p * gy_p + eps2) ** (0.5 * (p - 2.0))) * 0.05 + 0.4)
                    div_term = wx_p * gx_p - wx_m * gx_m + wy_p * gy_p - wy_m * gy_m
                    nxt[ix][iy] = max(0.0, g[ix][iy] + dt * div_term)
            g = nxt

        final_max = max(max(row) for row in g)
        relax_runs[f"p_{p:.1f}"] = {
            "p": p,
            "anisotropy_weights": (c_x, c_y),
            "initial_max_gap": initial_max,
            "final_max_gap": final_max,
            "decay_ratio": final_max / initial_max,
        }

    # Contrast with p = 2 hyperbolic wave equation on 1D periodic ring (does NOT relax to 0)
    n_wave = 21
    cfl = 0.5
    u_prev = [math.sin(2.0 * math.pi * i / n_wave) for i in range(n_wave)]
    u_curr = list(u_prev)
    for _ in range(120):
        u_next = [0.0] * n_wave
        for i in range(n_wave):
            lap = u_curr[(i + 1) % n_wave] - 2.0 * u_curr[i] + u_curr[(i - 1) % n_wave]
            u_next[i] = 2.0 * u_curr[i] - u_prev[i] + (cfl * cfl) * lap
        u_prev, u_curr = u_curr, u_next
    wave_amp = max(abs(val) for val in u_curr)

    strong_min = verify_strong_minimum_principle_graph()
    return {
        "strong_minimum_principle": strong_min,
        "elliptic_relaxation": relax_runs,
        "hyperbolic_p2_wave_final_amp": wave_amp,
    }


# ---------------------------------------------------------------------------
# 4. Radar Spatial Triangle Inequality & Product Splitting Isometry
# ---------------------------------------------------------------------------


def radar_distance_lattice(
    p: tuple[int, ...], q: tuple[int, ...], half_horizon: int = 16
) -> float:
    """Compute radar distance on discrete causal lattice M^{1,d} from causal hitting times."""
    require(len(p) == len(q), "spatial dimensions must match")
    dist_sq = sum((pi - qi) * (pi - qi) for pi, qi in zip(p, q))

    def causally_reaches(src_t: int, src_x: tuple[int, ...], dst_t: int, dst_x: tuple[int, ...]) -> bool:
        dt = dst_t - src_t
        if dt < 0:
            return False
        dx2 = sum((a - b) * (a - b) for a, b in zip(src_x, dst_x))
        return dt * dt >= dx2

    t_plus = None
    for t in range(0, half_horizon + 1):
        if causally_reaches(0, p, t, q):
            t_plus = t
            break

    t_minus = None
    for t in range(0, -half_horizon - 1, -1):
        if causally_reaches(t, q, 0, p):
            t_minus = t
            break

    require(t_plus is not None and t_minus is not None, "horizon too small for radar hit")
    return 0.5 * float(t_plus - t_minus)


def run_radar_spatial_metric_trials() -> dict[str, object]:
    # 1D spatial slice Sigma_1 = {-3..3}
    pts_1d = [(x,) for x in range(-3, 4)]
    triples_1d = 0
    violations_1d = 0
    sym_err_1d = 0.0
    self_err_1d = 0.0
    max_iso_err_1d = 0.0

    for p in pts_1d:
        self_err_1d = max(self_err_1d, abs(radar_distance_lattice(p, p)))
        for q in pts_1d:
            dpq = radar_distance_lattice(p, q)
            dqp = radar_distance_lattice(q, p)
            sym_err_1d = max(sym_err_1d, abs(dpq - dqp))
            # Check product splitting isometry for (t1=0, p) -> (t2=5, q)
            dt = 5.0
            tau_direct = math.sqrt(max(0.0, dt * dt - float((p[0] - q[0]) ** 2)))
            tau_split = math.sqrt(max(0.0, dt * dt - dpq * dpq))
            max_iso_err_1d = max(max_iso_err_1d, abs(tau_direct - tau_split))
            for r in pts_1d:
                triples_1d += 1
                dpr = radar_distance_lattice(p, r)
                dqr = radar_distance_lattice(q, r)
                if dpr > dpq + dqr + 1e-12:
                    violations_1d += 1

    # 2D spatial slice Sigma_2 = {-2..2} x {-2..2}
    pts_2d = [(x, y) for x in range(-2, 3) for y in range(-2, 3)]
    triples_2d = 0
    violations_2d = 0
    sym_err_2d = 0.0
    for p in pts_2d:
        for q in pts_2d:
            dpq = radar_distance_lattice(p, q)
            dqp = radar_distance_lattice(q, p)
            sym_err_2d = max(sym_err_2d, abs(dpq - dqp))
            for r in pts_2d:
                triples_2d += 1
                dpr = radar_distance_lattice(p, r)
                dqr = radar_distance_lattice(q, r)
                if dpr > dpq + dqr + 1e-12:
                    violations_2d += 1

    return {
        "slice_1d": {
            "points": len(pts_1d),
            "triples_checked": triples_1d,
            "triangle_violations": violations_1d,
            "max_self_err": self_err_1d,
            "max_sym_err": sym_err_1d,
            "max_isometry_err": max_iso_err_1d,
        },
        "slice_2d": {
            "points": len(pts_2d),
            "triples_checked": triples_2d,
            "triangle_violations": violations_2d,
            "max_sym_err": sym_err_2d,
        },
    }


# ---------------------------------------------------------------------------
# 5. Tangent-Cone Blow-Up: K_eps = eps^2 * K -> 0
# ---------------------------------------------------------------------------


def run_blowup_scaling_trials(
    base_curvature: float = 1.0,
    x0: float = 0.6,
    epsilons: Sequence[float] = (1.0, 0.5, 0.25, 0.1, 0.05, 0.01, 0.001),
) -> dict[str, object]:
    require(0.0 < abs(x0) < 1.0, "require 0 < |x0| < 1")
    rows: list[dict[str, float]] = []
    for eps in epsilons:
        require(eps > 0.0, "require eps > 0")
        k_eps = (eps * eps) * base_curvature
        # Rescaled dS_2 metric ds_eps^2 = -dt^2 + e^{2 eps t} dx^2 has Busemann gap -(1/eps) ln(1 - eps^2 x0^2)
        gap_eps = -(1.0 / eps) * math.log(1.0 - (eps * x0) ** 2)
        rows.append(
            {
                "eps": eps,
                "k_eps": k_eps,
                "rescaled_desitter_gap": gap_eps,
                "asymptotic_eps_x0_sq": eps * (x0 * x0),
            }
        )

    monotone_k = all(abs(rows[i + 1]["k_eps"]) < abs(rows[i]["k_eps"]) for i in range(len(rows) - 1))
    monotone_gap = all(
        rows[i + 1]["rescaled_desitter_gap"] < rows[i]["rescaled_desitter_gap"]
        for i in range(len(rows) - 1)
    )
    return {
        "base_curvature": base_curvature,
        "x0": x0,
        "rows": rows,
        "k_eps_monotone_to_zero": monotone_k,
        "gap_eps_monotone_to_zero": monotone_gap,
        "final_k_eps": rows[-1]["k_eps"],
        "final_gap_eps": rows[-1]["rescaled_desitter_gap"],
    }


# ---------------------------------------------------------------------------
# Combined Runner
# ---------------------------------------------------------------------------


def run_all_trials() -> dict[str, object]:
    return {
        "busemann_minkowski": run_busemann_minkowski_trials(),
        "busemann_desitter": run_busemann_desitter_trials(),
        "hessian_ellipticity": run_hessian_ellipticity_trials(),
        "elliptic_p_relaxation": run_elliptic_p_relaxation_trials(),
        "radar_spatial_metric": run_radar_spatial_metric_trials(),
        "blowup_scaling": run_blowup_scaling_trials(),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "boundary_note": BOUNDARY_NOTE,
    }


def main() -> int:
    summary = run_all_trials()
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
