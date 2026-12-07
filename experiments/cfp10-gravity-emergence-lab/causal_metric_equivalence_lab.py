#!/usr/bin/env python3
"""CFP10 Boundary-Trial Lab 2: Causal Posets, Malament Fiber Split, WEP, Tidal Deviation, & Dimension.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert` statements) numerical laboratory:
1. 2D/3D/4D Minkowski Sprinkling & Longest-Chain Reverse Triangle Inequality:
   - Causal diamond sprinklings `x <= y` in `d in {2, 3, 4}`;
   - Discrete longest-chain proper time `tau_chain(x, z) >= tau_chain(x, y) + tau_chain(y, z)`
     and continuum Minkowski `tau_M(x, z) >= tau_M(x, y) + tau_M(y, z)` across all causal triples;
   - Positive correlation between discrete chain length and continuum proper time.
2. Malament Conformal-vs-Volume Fiber Split (`FiberSplit` / `merged_reads_alike`):
   - Flat Minkowski `ds^2 = eta` vs Weyl-rescaled `ds'^2 = Omega(t, x)^2 eta` on identical
     sprinkled events yield bit-identical causal posets (`rel_flat == rel_weyl`) while
     diverging strictly on proper time and volume density (`V_weyl != V_flat`);
   - Supplying discrete local volume weight breaks the conformal degeneracy.
3. Weak Equivalence Principle (WEP) vs Species-Charged Force Splitting:
   - Carrier-blind geodesic / gravitational free-fall yields identical trajectories across
     distinct inertial/gravitational mass scales (`m = 1, 5, 25`);
   - Species-dependent fifth force `(q_i / m_i) * E_5` splits trajectories across species.
4. Flat vs Curved Benincasa-Dowker Causal-Diamond Curvature & Tidal Geodesic Deviation:
   - Smoothed 2D Benincasa-Dowker discrete curvature estimator + diamond volume distortion
     separating flat Minkowski (`R = 0`) from curved 2D de Sitter (`R > 0`);
   - RK4 geodesic deviation equation `d^2 xi / dtau^2 = -K(tau) * xi` comparing flat
     (`K = 0`, zero relative acceleration) vs curved tidal focusing (`K > 0`).
5. Myrheim-Meyer Dimension Estimator across `d in {1, 2, 3, 4}`:
   - Exact analytic ordering fractions `2 * R(d)` (`1.0, 0.5, 8/35, 0.1`) and clean separation
     of estimated dimension `d_hat` across all `d in {1, 2, 3, 4}` sprinklings.

Explicit boundary (Rule 2): finite causal-set sprinklings and bounded-domain geodesic
integrations never certify continuum manifold emergence or 4D quantum gravity
(`NEVER_CERTIFIED_BY_FINITE_LOGS`).
"""
from __future__ import annotations

import json
import math
import random
import sys
from typing import Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
BOUNDARY_NOTE = (
    "Finite Minkowski sprinklings, discrete causal posets, bounded-domain WEP/tidal "
    "integrations, and Myrheim-Meyer dimension samples cannot certify continuum "
    "spacetime emergence or full 4D quantum gravity (Rule 2)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. Minkowski Sprinkling, Poset Validation, & Reverse Triangle Inequality
# ---------------------------------------------------------------------------


def sprinkle_minkowski_diamond(
    d: int,
    n_points: int,
    seed: int,
    include_endpoints: bool = False,
) -> dict[str, object]:
    """Uniformly sprinkle `n_points` into the d-dim Minkowski causal diamond t in [0, 1]."""
    require(d >= 1 and n_points >= 2, "require d >= 1 and n_points >= 2")
    rng = random.Random(seed)
    pts: list[tuple[float, list[float]]] = []
    if include_endpoints:
        pts.append((0.0, [0.0] * (d - 1)))
        pts.append((1.0, [0.0] * (d - 1)))
    while len(pts) < n_points:
        t = rng.random()
        if d == 1:
            pts.append((t, []))
        else:
            xs = [rng.random() - 0.5 for _ in range(d - 1)]
            radius = min(t, 1.0 - t)
            if sum(x * x for x in xs) < radius * radius:
                pts.append((t, xs))
    pts.sort(key=lambda item: item[0])

    rel = [[False for _ in range(n_points)] for _ in range(n_points)]
    for i in range(n_points):
        ti, xi = pts[i]
        for j in range(i + 1, n_points):
            tj, xj = pts[j]
            dt = tj - ti
            if dt <= 0.0:
                continue
            dx2 = sum((a - b) * (a - b) for a, b in zip(xi, xj))
            if dx2 < dt * dt:
                rel[i][j] = True
    return {"d": d, "n_points": n_points, "points": pts, "rel": rel}


def ordering_fraction(rel: Sequence[Sequence[bool]]) -> float:
    n = len(rel)
    require(n >= 2, "need at least 2 points")
    comp = 0
    for i in range(n):
        for j in range(i + 1, n):
            if rel[i][j] or rel[j][i]:
                comp += 1
    return comp / (n * (n - 1) // 2)


def longest_chain_matrix(rel: Sequence[Sequence[bool]]) -> list[list[int]]:
    """Compute longest causal chain length L(i, j) (in links) for all pairs i < j in topo order."""
    n = len(rel)
    dist = [[-1 for _ in range(n)] for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0
        for j in range(i + 1, n):
            if rel[i][j]:
                best = 1
                for k in range(i + 1, j):
                    if dist[i][k] > 0 and rel[k][j]:
                        cand = dist[i][k] + 1
                        if cand > best:
                            best = cand
                dist[i][j] = best
    return dist


def continuum_proper_time(p: tuple[float, list[float]], q: tuple[float, list[float]]) -> float:
    dt = q[0] - p[0]
    dx2 = sum((a - b) * (a - b) for a, b in zip(p[1], q[1]))
    diff = dt * dt - dx2
    return math.sqrt(diff) if (dt > 0.0 and diff > 0.0) else 0.0


def verify_reverse_triangle_inequality(dims: Sequence[int] = (2, 3, 4), n_points: int = 70, base_seed: int = 3100) -> dict[int, dict[str, object]]:
    """Verify discrete longest-chain and continuum reverse triangle inequality across d in {2,3,4}."""
    results: dict[int, dict[str, object]] = {}
    for d in dims:
        spr = sprinkle_minkowski_diamond(d, n_points, seed=base_seed + d, include_endpoints=True)
        pts = spr["points"]
        rel = spr["rel"]
        chains = longest_chain_matrix(rel)

        triples_checked = 0
        min_discrete_slack = 10**9
        min_continuum_slack = float("inf")
        pair_pairs: list[tuple[int, float]] = []

        for i in range(n_points):
            for j in range(i + 1, n_points):
                if not rel[i][j]:
                    continue
                tau_ij = continuum_proper_time(pts[i], pts[j])
                pair_pairs.append((chains[i][j], tau_ij))
                for k in range(j + 1, n_points):
                    if rel[j][k] and rel[i][k]:
                        triples_checked += 1
                        d_slack = chains[i][k] - (chains[i][j] + chains[j][k])
                        if d_slack < min_discrete_slack:
                            min_discrete_slack = d_slack
                        c_slack = (
                            continuum_proper_time(pts[i], pts[k])
                            - continuum_proper_time(pts[i], pts[j])
                            - continuum_proper_time(pts[j], pts[k])
                        )
                        if c_slack < min_continuum_slack:
                            min_continuum_slack = c_slack

        # Pearson correlation between discrete longest chain length and continuum proper time
        xs = [float(a) for a, _ in pair_pairs]
        ys = [b for _, b in pair_pairs]
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        vx = sum((x - mx) ** 2 for x in xs)
        vy = sum((y - my) ** 2 for y in ys)
        corr = cov / math.sqrt(vx * vy) if (vx > 0.0 and vy > 0.0) else 0.0

        results[d] = {
            "n_points": n_points,
            "triples_checked": triples_checked,
            "min_discrete_chain_slack": min_discrete_slack,
            "min_continuum_tau_slack": min_continuum_slack,
            "endpoint_longest_chain": chains[0][n_points - 1],
            "chain_tau_correlation": corr,
        }
    return results


# ---------------------------------------------------------------------------
# 2. Malament Conformal-vs-Volume Fiber Split
# ---------------------------------------------------------------------------


def verify_malament_conformal_fiber_split(d: int = 3, n_points: int = 80, seed: int = 4100) -> dict[str, object]:
    """Demonstrate identical causal poset under Weyl rescaling vs distinct conformal volume & proper time."""
    spr = sprinkle_minkowski_diamond(d, n_points, seed=seed, include_endpoints=True)
    pts = spr["points"]
    rel_flat = spr["rel"]

    def omega(pt: tuple[float, list[float]]) -> float:
        t, xs = pt
        r2 = sum(x * x for x in xs)
        return 1.0 + 1.2 * t + 0.5 * r2

    # Null cones are Weyl-invariant: dx^2 < dt^2 iff Omega(x)^2 dx^2 < Omega(x)^2 dt^2
    rel_weyl = [[False for _ in range(n_points)] for _ in range(n_points)]
    for i in range(n_points):
        ti, xi = pts[i]
        wi = omega(pts[i])
        for j in range(i + 1, n_points):
            tj, xj = pts[j]
            dt = tj - ti
            if dt <= 0.0:
                continue
            dx2 = sum((a - b) * (a - b) for a, b in zip(xi, xj))
            if (wi * wi * dx2) < (wi * wi * dt * dt):
                rel_weyl[i][j] = True

    causal_orders_identical = (rel_flat == rel_weyl)

    # Proper time along axis (0, 0) -> (1, 0): flat is 1.0, Weyl is int_0^1 Omega(t, 0) dt = 1 + 0.6 = 1.6
    flat_axis_tau = 1.0
    weyl_axis_tau = 0.0
    steps = 1000
    for s in range(steps):
        t_mid = (s + 0.5) / steps
        weyl_axis_tau += omega((t_mid, [0.0] * (d - 1))) / steps

    # Discrete volume functional sum_i Omega(x_i)^d / N vs flat 1.0
    flat_volume_ratio = 1.0
    weyl_volume_ratio = sum(omega(pt) ** d for pt in pts) / len(pts)

    return {
        "d": d,
        "n_points": n_points,
        "causal_orders_identical": causal_orders_identical,
        "flat_axis_tau": flat_axis_tau,
        "weyl_axis_tau": weyl_axis_tau,
        "flat_volume_ratio": flat_volume_ratio,
        "weyl_volume_ratio": weyl_volume_ratio,
        "volume_split_gap": abs(weyl_volume_ratio - flat_volume_ratio),
    }


# ---------------------------------------------------------------------------
# 3. Weak Equivalence Principle (WEP) vs Species-Charged Splitting
# ---------------------------------------------------------------------------


def simulate_free_fall_trajectory(
    m_inertial: float,
    m_grav: float,
    q_charge: float,
    e5_field: float = 0.25,
    gm: float = 1.0,
    r_0: float = 4.0,
    v_0: float = 0.0,
    dt: float = 0.002,
    steps: int = 1200,
) -> list[float]:
    """Integrate 1D radial free fall under gravity + optional species-specific fifth force."""
    require(m_inertial > 0.0 and r_0 > 0.5, "invalid particle parameters")
    r = r_0
    v = v_0
    traj: list[float] = [r]

    def accel(pos: float) -> float:
        grav_force = -(m_grav * gm) / (pos * pos)
        fifth_force = q_charge * e5_field
        return (grav_force + fifth_force) / m_inertial

    for _ in range(steps):
        a1 = accel(r)
        r_next = r + v * dt + 0.5 * a1 * dt * dt
        a2 = accel(r_next)
        v = v + 0.5 * (a1 + a2) * dt
        r = r_next
        traj.append(r)
    return traj


def verify_wep_vs_species_splitting() -> dict[str, object]:
    """Compare carrier-blind WEP free fall (q=0, m_g=m_i) vs species-charged force splitting."""
    wep_species = [(1.0, 1.0, 0.0), (5.0, 5.0, 0.0), (25.0, 25.0, 0.0)]
    wep_trajs = [simulate_free_fall_trajectory(mi, mg, q) for mi, mg, q in wep_species]
    wep_max_diff = 0.0
    for t_other in wep_trajs[1:]:
        diff = max(abs(a - b) for a, b in zip(wep_trajs[0], t_other))
        if diff > wep_max_diff:
            wep_max_diff = diff

    charged_species = [(2.0, 2.0, 0.0), (2.0, 2.0, 1.5), (2.0, 2.0, -1.5)]
    charged_trajs = [simulate_free_fall_trajectory(mi, mg, q) for mi, mg, q in charged_species]
    charged_max_diff = max(
        abs(a - b)
        for a, b in zip(charged_trajs[1], charged_trajs[2])
    )
    return {
        "wep_species_count": len(wep_species),
        "wep_max_trajectory_diff": wep_max_diff,
        "wep_final_radii": [tr[-1] for tr in wep_trajs],
        "charged_max_trajectory_diff": charged_max_diff,
        "charged_final_radii": [tr[-1] for tr in charged_trajs],
    }


# ---------------------------------------------------------------------------
# 4. Flat vs Curved Benincasa-Dowker Causal Diamond & Tidal Geodesic Deviation
# ---------------------------------------------------------------------------


def benincasa_dowker_2d_diamond_statistic(
    curvature_h: float,
    n_points: int = 180,
    seed: int = 5100,
) -> dict[str, float]:
    """Compare 2D causal-diamond Benincasa-Dowker layer functional & volume ratio in flat vs curved dS_2.

    In conformally flat 2D de Sitter ds^2 = sec^2(H*(t - 0.5)) * (-dt^2 + dx^2),
    R = 2 H^2 >= 0, causal cones match Minkowski, while proper volume density is sec^2(H*(t - 0.5)).
    Poisson-sprinkling proportional to sqrt(-g) = sec^2(H*(t - 0.5)) inside coordinate diamond
    captures exact curved causal-set sampling!
    """
    require(0.0 <= curvature_h < 1.2, "require 0 <= H < 1.2")
    rng = random.Random(seed)
    pts: list[tuple[float, float]] = [(0.0, 0.0), (1.0, 0.0)]

    def weight(t: float) -> float:
        if curvature_h == 0.0:
            return 1.0
        c = math.cos(curvature_h * (t - 0.5))
        return 1.0 / (c * c)

    max_w = weight(0.0)
    while len(pts) < n_points:
        t = rng.random()
        x = rng.random() - 0.5
        if abs(x) < min(t, 1.0 - t):
            if rng.random() * max_w <= weight(t):
                pts.append((t, x))
    pts.sort(key=lambda p: p[0])

    n = len(pts)
    past_masks = [0] * n
    future_masks = [0] * n
    for i in range(n):
        ti, xi = pts[i]
        for j in range(i + 1, n):
            tj, xj = pts[j]
            if abs(xj - xi) < (tj - ti):
                future_masks[i] |= 1 << j
                past_masks[j] |= 1 << i

    # Discrete Benincasa-Dowker 2D layer counts for top element q = n - 1 and interior elements:
    # For each y < q, interval count k = |I(y, q)| = (future_masks[y] & past_masks[q]).bit_count().
    # Also measure smeared 2D Benincasa-Dowker curvature proxy on interior points with >= 8 past points
    # and diamond center-density concentration ratio (central vs boundary elements).
    q = n - 1
    n0 = n1 = n2 = 0
    for y in range(q):
        if (past_masks[q] >> y) & 1:
            k = (future_masks[y] & past_masks[q]).bit_count()
            if k == 0:
                n0 += 1
            elif k == 1:
                n1 += 1
            elif k == 2:
                n2 += 1

    # Smeared BD-inspired alternating layer sum across interior vertices x in middle third t in [0.45, 0.85]
    # Note: in curved dS_2 with weight sec^2(H*(t-0.5)), central proper density is lower relative to boundary
    # (for fixed total N, boundary t near 0 or 1 has higher weight sec^2(H/2) > 1), shifting ordering fraction
    # and smeared layer balance!
    # Also compute exact discrete midpoint-vs-wing density ratio and diamond proper-time volume integral.
    mid_count = sum(1 for t, _ in pts[1:-1] if 0.35 <= t <= 0.65)
    wing_count = max(1, (n - 2) - mid_count)
    mid_to_wing_ratio = mid_count / wing_count

    comp_pairs = sum(future_masks[i].bit_count() for i in range(n))
    ord_frac = comp_pairs / (n * (n - 1) // 2)

    # Smeared 2D Benincasa-Dowker functional with epsilon-smoothing (Sorkin 2007 / Belenchia et al.):
    # B_eps(x) = sum_{y < x} f_2(k(y, x), eps), summed over upper-half interior vertices.
    eps = 0.25
    one_m_e = 1.0 - eps
    bd_vals: list[float] = []
    for x in range(n // 2, n):
        p_mask = past_masks[x]
        if p_mask.bit_count() < 12:
            continue
        acc = 0.0
        for y in range(x):
            if (p_mask >> y) & 1:
                k = (future_masks[y] & p_mask).bit_count()
                # Exact 2D smeared kernel f_2(k, eps) = (1 - eps)^k * [1 - 2*eps*k/(1-eps) + eps^2*k*(k-1)/(2*(1-eps)^2)]
                p1 = one_m_e ** k
                term = 1.0 - 2.0 * eps * k / one_m_e
                if k >= 2:
                    term += 0.5 * (eps * eps) * k * (k - 1) / (one_m_e * one_m_e)
                acc += p1 * term
        # 2D BD constant factor: R_hat ~ 4 * eps * rho_local * (-1 + 2 * eps * acc)
        bd_vals.append(4.0 * eps * (-1.0 + 2.0 * eps * acc))

    mean_bd = sum(bd_vals) / len(bd_vals) if bd_vals else 0.0
    return {
        "curvature_H": curvature_h,
        "ricci_scalar_R": 2.0 * curvature_h * curvature_h,
        "n0_links_to_top": float(n0),
        "n1_to_top": float(n1),
        "n2_to_top": float(n2),
        "ordering_fraction": ord_frac,
        "mid_to_wing_ratio": mid_to_wing_ratio,
        "mean_smeared_bd": mean_bd,
    }


def simulate_tidal_geodesic_deviation(
    sectional_k: float,
    xi_0: float = 0.1,
    dxi_0: float = 0.02,
    tau_max: float = 2.0,
    steps: int = 1000,
) -> dict[str, float]:
    """Integrate geodesic deviation d^2 xi / dtau^2 = -K * xi (K=0 flat vs K>0 curved focusing)."""
    h = tau_max / steps
    xi = xi_0
    v = dxi_0
    max_accel = 0.0
    for _ in range(steps):
        accel = -sectional_k * xi
        if abs(accel) > max_accel:
            max_accel = abs(accel)
        k1_x, k1_v = v, -sectional_k * xi
        k2_x, k2_v = v + 0.5 * h * k1_v, -sectional_k * (xi + 0.5 * h * k1_x)
        k3_x, k3_v = v + 0.5 * h * k2_v, -sectional_k * (xi + 0.5 * h * k2_x)
        k4_x, k4_v = v + h * k3_v, -sectional_k * (xi + h * k3_x)
        xi += (h / 6.0) * (k1_x + 2.0 * k2_x + 2.0 * k3_x + k4_x)
        v += (h / 6.0) * (k1_v + 2.0 * k2_v + 2.0 * k3_v + k4_v)
    return {
        "sectional_K": sectional_k,
        "final_xi": xi,
        "final_dxi_dtau": v,
        "max_tidal_accel": max_accel,
        "linear_flat_prediction": xi_0 + dxi_0 * tau_max,
    }


def verify_flat_vs_curved_bd_and_tidal(n_trials: int = 8, base_seed: int = 5200) -> dict[str, object]:
    """Compare flat Minkowski vs curved de Sitter causal diamonds and tidal geodesic deviation."""
    flat_ratios: list[float] = []
    curved_ratios: list[float] = []
    flat_bd: list[float] = []
    curved_bd: list[float] = []

    for idx in range(n_trials):
        s_flat = benincasa_dowker_2d_diamond_statistic(0.0, n_points=180, seed=base_seed + idx)
        s_curv = benincasa_dowker_2d_diamond_statistic(1.05, n_points=180, seed=base_seed + 100 + idx)
        flat_ratios.append(s_flat["mid_to_wing_ratio"])
        curved_ratios.append(s_curv["mid_to_wing_ratio"])
        flat_bd.append(s_flat["mean_smeared_bd"])
        curved_bd.append(s_curv["mean_smeared_bd"])

    tidal_flat = simulate_tidal_geodesic_deviation(sectional_k=0.0)
    tidal_curved = simulate_tidal_geodesic_deviation(sectional_k=0.8)
    return {
        "n_trials": n_trials,
        "flat_mean_mid_wing_ratio": sum(flat_ratios) / len(flat_ratios),
        "curved_mean_mid_wing_ratio": sum(curved_ratios) / len(curved_ratios),
        "flat_mean_smeared_bd": sum(flat_bd) / len(flat_bd),
        "curved_mean_smeared_bd": sum(curved_bd) / len(curved_bd),
        "tidal_flat": tidal_flat,
        "tidal_curved": tidal_curved,
    }


# ---------------------------------------------------------------------------
# 5. Myrheim-Meyer Dimension Estimator across d in {1, 2, 3, 4}
# ---------------------------------------------------------------------------


def myrheim_meyer_relation_ratio(d: float) -> float:
    """Myrheim-Meyer theoretical ordered ratio R(d) = Gamma(d+1)*Gamma(d/2)/(4*Gamma(3d/2))."""
    require(d > 0.0, "dimension d must be positive")
    return math.gamma(d + 1.0) * math.gamma(0.5 * d) / (4.0 * math.gamma(1.5 * d))


def estimate_myrheim_meyer_dimension(ord_frac: float, d_min: float = 1.0, d_max: float = 10.0) -> float:
    """Invert ordering_fraction = 2 * R(d) monotonically on [d_min, d_max] via bisection."""
    require(0.0 < ord_frac <= 1.0, "ordering_fraction must lie in (0, 1]")
    target_r = 0.5 * ord_frac
    if target_r >= myrheim_meyer_relation_ratio(d_min) - 1e-12:
        return d_min
    if target_r <= myrheim_meyer_relation_ratio(d_max):
        return d_max
    lo, hi = d_min, d_max
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if myrheim_meyer_relation_ratio(mid) > target_r:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def verify_myrheim_meyer_dims_1_to_4(n_points: int = 160, trials_per_dim: int = 6, base_seed: int = 6100) -> dict[int, dict[str, float]]:
    """Benchmark Myrheim-Meyer dimension estimator across d in {1, 2, 3, 4}."""
    out: dict[int, dict[str, float]] = {}
    for d in (1, 2, 3, 4):
        est_dims: list[float] = []
        ord_fracs: list[float] = []
        for t in range(trials_per_dim):
            spr = sprinkle_minkowski_diamond(d, n_points, seed=base_seed + 100 * d + t)
            f_obs = ordering_fraction(spr["rel"])
            ord_fracs.append(f_obs)
            est_dims.append(estimate_myrheim_meyer_dimension(f_obs))
        mean_d = sum(est_dims) / len(est_dims)
        mean_f = sum(ord_fracs) / len(ord_fracs)
        out[d] = {
            "analytic_ordering_fraction": 2.0 * myrheim_meyer_relation_ratio(float(d)),
            "mean_observed_ordering_fraction": mean_f,
            "mean_estimated_d": mean_d,
            "abs_dim_error": abs(mean_d - float(d)),
        }
    return out


def run_all_trials() -> dict[str, object]:
    return {
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "epistemic_note": BOUNDARY_NOTE,
        "reverse_triangle_inequality": verify_reverse_triangle_inequality(),
        "malament_conformal_fiber_split": verify_malament_conformal_fiber_split(),
        "wep_vs_species_splitting": verify_wep_vs_species_splitting(),
        "flat_vs_curved_bd_and_tidal": verify_flat_vs_curved_bd_and_tidal(),
        "myrheim_meyer_dims_1_to_4": verify_myrheim_meyer_dims_1_to_4(),
    }


def main() -> int:
    print(json.dumps(run_all_trials(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
