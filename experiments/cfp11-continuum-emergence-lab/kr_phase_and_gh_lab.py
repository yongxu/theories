#!/usr/bin/env python3
"""CFP11 Track 3 Lab 1: Kleitman-Rothschild Suppression, Loomis-Carlip Phase, & Null GH Convergence.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert`, zero external
dependencies) numerical boundary-trial laboratory paired with CFP11a/CFP11b:
1. Kleitman-Rothschild (KR) 3-layer poset (`n = 4*m`, `link_count = 4*m^2`)
   vs. 2D/3D/4D discrete causal diamond grids (`link_count <= d * N`, unbounded
   chain height O(N^{1/d})).
2. Loomis-Carlip partition ratio phase transition across `beta < beta_c`
   (KR combinatorial dominance) vs. `beta > beta_c` (super-exponential KR
   suppression `<= exp(-gamma * n^2)`).
3. Discrete Sormani-Vega null distance on finite causal sets with strictly
   monotone time function `tau`: exact verification of all 4 metric axioms
   (zero-self, strict positivity for distinct points, symmetry, triangle
   inequality) + causal equality `d_tau(x, y) = tau(y) - tau(x)`, and
   Gromov-Hausdorff convergence error decaying as Poisson sprinkling size N
   grows on the 1+1D Minkowski causal diamond.

Explicit limitation (Rule 2 / 验 ⊭): finite posets, asymptotic partition sweeps,
and finite sprinklings cannot certify eternal continuum emergence.
"""
from __future__ import annotations

import heapq
import json
import math
import random
import sys
from typing import Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
EPISTEMIC_BOUNDARY_NOTE = (
    "Finite Kleitman-Rothschild posets, bounded-n Loomis-Carlip sweeps, and "
    "finite Minkowski sprinklings cannot certify eternal continuum spacetime "
    "emergence or 4D non-perturbative quantum gravity (Rule 2)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. KR 3-Layer Pancake Poset vs. 2D/3D/4D Diamond Grids
# ---------------------------------------------------------------------------


def analyze_poset_masks(n: int, future_masks: Sequence[int]) -> dict[str, object]:
    """Compute exact link count, comparable pairs, and longest chain height."""
    require(n >= 0 and len(future_masks) == n, "mask length mismatch")
    past_masks = [0] * n
    for i in range(n):
        require((future_masks[i] >> i) & 1 == 0, f"irreflexivity failed at {i}")
        m = future_masks[i]
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            past_masks[j] |= 1 << i
            m ^= lsb

    comparable_pairs = 0
    link_count = 0
    for i in range(n):
        m = future_masks[i]
        comparable_pairs += m.bit_count()
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            require((future_masks[j] & ~future_masks[i]) == 0, "transitivity failed")
            if (future_masks[i] & past_masks[j]) == 0:
                link_count += 1
            m ^= lsb

    # Longest chain length (height) via topological DP over bitmasks
    dp = [1] * n
    order = sorted(range(n), key=lambda idx: past_masks[idx].bit_count())
    for i in order:
        m = future_masks[i]
        cand = dp[i] + 1
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            if cand > dp[j]:
                dp[j] = cand
            m ^= lsb

    height = max(dp) if n > 0 else 0
    return {
        "n": n,
        "comparable_pairs": comparable_pairs,
        "link_count": link_count,
        "link_density": (link_count / n) if n > 0 else 0.0,
        "height": height,
    }


def build_kr_poset(m: int) -> dict[str, object]:
    """Build the KR 3-layer pancake poset of size 4*m (m bottom, 2m middle, m top)."""
    require(m >= 1, "m must be at least 1")
    n = 4 * m
    bottom_end = m
    mid_end = 3 * m
    all_mid = ((1 << (2 * m)) - 1) << bottom_end
    all_top = ((1 << m) - 1) << mid_end
    all_mid_top = all_mid | all_top

    future_masks = [0] * n
    for i in range(bottom_end):
        future_masks[i] = all_mid_top
    for i in range(bottom_end, mid_end):
        future_masks[i] = all_top

    stats = analyze_poset_masks(n, future_masks)
    stats["m"] = m
    stats["expected_link_count"] = 4 * m * m
    return stats


def _tuple_from_index(idx: int, side: int, dim: int) -> tuple[int, ...]:
    coords = []
    val = idx
    for _ in range(dim):
        coords.append(val % side)
        val //= side
    return tuple(coords)


def build_diamond_grid(dim: int, side: int) -> dict[str, object]:
    """Build a dim-dimensional causal diamond grid {0..side-1}^dim (dim in {2,3,4})."""
    require(dim in (2, 3, 4), "dim must be 2, 3, or 4")
    require(side >= 1, "side must be at least 1")
    n = side ** dim
    coords = [_tuple_from_index(i, side, dim) for i in range(n)]
    future_masks = [0] * n
    for i in range(n):
        ci = coords[i]
        mask = 0
        for j in range(i + 1, n):
            cj = coords[j]
            if all(ci[k] <= cj[k] for k in range(dim)):
                mask |= 1 << j
        future_masks[i] = mask

    stats = analyze_poset_masks(n, future_masks)
    stats["dim"] = dim
    stats["side"] = side
    stats["expected_link_count"] = dim * (side - 1) * (side ** (dim - 1))
    stats["expected_height"] = dim * (side - 1) + 1
    return stats


def compare_kr_vs_diamond_grids() -> dict[str, object]:
    """Compare KR 3-layer pancakes against 2D/3D/4D diamond grids across sizes."""
    kr_rows = [build_kr_poset(m) for m in (2, 4, 6, 8)]
    grid_2d = [build_diamond_grid(2, s) for s in (3, 4, 5, 6)]
    grid_3d = [build_diamond_grid(3, s) for s in (2, 3, 4)]
    grid_4d = [build_diamond_grid(4, s) for s in (2, 3)]
    return {
        "kr": kr_rows,
        "diamond_2d": grid_2d,
        "diamond_3d": grid_3d,
        "diamond_4d": grid_4d,
    }


# ---------------------------------------------------------------------------
# 2. Loomis-Carlip Partition Ratio Phase Transition
# ---------------------------------------------------------------------------


def kr_log_weight(n: float, beta: float, c_act: float, c_kr: float = 0.35) -> float:
    """Log partition weight ln Z_KR(n) = (ln(2)/4 - beta*c_act)*n^2 + c_kr*n^(3/2)."""
    require(n > 0.0 and beta >= 0.0 and c_act > 0.0, "invalid Loomis-Carlip parameters")
    return (math.log(2.0) / 4.0 - beta * c_act) * (n ** 2) + c_kr * (n ** 1.5)


def manifold_log_weight(
    n: float,
    beta: float,
    c_m_ent: float = 1.2,
    c_m_act: float = 0.5,
) -> float:
    """Log partition weight ln Z_man(n) = c_m_ent * n * ln(n) - beta * c_m_act * n."""
    require(n >= 1.0 and beta >= 0.0, "invalid manifold partition parameters")
    return c_m_ent * n * math.log(max(n, 2.0)) - beta * c_m_act * n


def loomis_carlip_critical_beta(c_act: float) -> float:
    """Exact critical inverse temperature beta_c = ln(2) / (4 * c_act)."""
    require(c_act > 0.0, "c_act must be positive")
    return math.log(2.0) / (4.0 * c_act)


def loomis_carlip_phase_sweep(
    c_act: float = 0.25,
    c_kr: float = 0.35,
    n_values: Sequence[int] = (20, 40, 80, 140),
) -> dict[str, object]:
    """Evaluate log partition ratio ln(Z_KR / Z_man) below and above beta_c."""
    beta_c = loomis_carlip_critical_beta(c_act)
    betas_below = [0.25 * beta_c, 0.50 * beta_c, 0.80 * beta_c]
    betas_above = [1.25 * beta_c, 1.75 * beta_c, 2.50 * beta_c]

    below_curves: dict[float, list[dict[str, float]]] = {}
    for beta in betas_below:
        pts = []
        for n in n_values:
            log_ratio = kr_log_weight(float(n), beta, c_act, c_kr) - manifold_log_weight(
                float(n), beta
            )
            pts.append({"n": float(n), "log_ratio": log_ratio})
        below_curves[beta] = pts

    above_curves: dict[float, list[dict[str, float]]] = {}
    for beta in betas_above:
        gamma_gap = beta * c_act - math.log(2.0) / 4.0
        pts = []
        for n in n_values:
            log_ratio = kr_log_weight(float(n), beta, c_act, c_kr) - manifold_log_weight(
                float(n), beta
            )
            ratio = math.exp(log_ratio) if log_ratio > -700.0 else 0.0
            pts.append(
                {
                    "n": float(n),
                    "log_ratio": log_ratio,
                    "ratio": ratio,
                    "gamma_n2_bound": -0.5 * gamma_gap * (float(n) ** 2),
                }
            )
        above_curves[beta] = pts

    return {
        "c_act": c_act,
        "beta_c": beta_c,
        "below_curves": below_curves,
        "above_curves": above_curves,
    }


# ---------------------------------------------------------------------------
# 3. Discrete Sormani-Vega Null Distance & Gromov-Hausdorff Convergence
# ---------------------------------------------------------------------------


def compute_discrete_null_distance(
    future_masks: Sequence[int],
    tau: Sequence[float],
) -> list[list[float]]:
    """Compute all-pairs Sormani-Vega null distance via Hasse-reduced Dijkstra.

    Since any causal chain u = w_0 < ... < w_k = v satisfies
    sum_i (tau[w_{i+1}] - tau[w_i]) = tau[v] - tau[u], restricting edges to
    Hasse links preserves the exact discrete null distance while cutting graph
    density from O(N^2) to O(N log N).
    """
    n = len(future_masks)
    require(len(tau) == n, "tau length mismatch")
    past_masks = [0] * n
    for i in range(n):
        m = future_masks[i]
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            require(tau[j] > tau[i], f"tau must be strictly monotone on {i} -> {j}")
            past_masks[j] |= 1 << i
            m ^= lsb

    adj: list[list[tuple[int, float]]] = [[] for _ in range(n)]
    for i in range(n):
        m = future_masks[i]
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            if (future_masks[i] & past_masks[j]) == 0:
                diff = tau[j] - tau[i]
                adj[i].append((j, diff))
                adj[j].append((i, diff))
            m ^= lsb

    dist_matrix: list[list[float]] = []
    for src in range(n):
        d = [math.inf] * n
        d[src] = 0.0
        pq: list[tuple[float, int]] = [(0.0, src)]
        while pq:
            cur_d, u = heapq.heappop(pq)
            if cur_d > d[u]:
                continue
            for v, w in adj[u]:
                cand = cur_d + w
                if cand < d[v]:
                    d[v] = cand
                    heapq.heappush(pq, (cand, v))
        dist_matrix.append(d)
    return dist_matrix


def verify_null_distance_axioms(
    future_masks: Sequence[int],
    tau: Sequence[float],
    tol: float = 1e-11,
    dist_matrix: Sequence[Sequence[float]] | None = None,
    full_triangle_check: bool = True,
) -> dict[str, object]:
    """Verify reflexivity, strict positivity, symmetry, triangle law, and causal equality."""
    n = len(future_masks)
    d = dist_matrix if dist_matrix is not None else compute_discrete_null_distance(future_masks, tau)

    max_self = 0.0
    min_distinct = math.inf
    max_asym = 0.0
    max_tri_violation = 0.0
    max_causal_err = 0.0
    finite_pairs = 0

    for i in range(n):
        if d[i][i] > max_self:
            max_self = d[i][i]
        row_i = d[i]
        for j in range(n):
            dij = row_i[j]
            if i != j and dij < min_distinct:
                min_distinct = dij
            if math.isfinite(dij):
                finite_pairs += 1
            asym = abs(dij - d[j][i])
            if asym > max_asym:
                max_asym = asym
            if (future_masks[i] >> j) & 1:
                cerr = abs(dij - (tau[j] - tau[i]))
                if cerr > max_causal_err:
                    max_causal_err = cerr
            if full_triangle_check and math.isfinite(dij):
                for k in range(n):
                    dik = row_i[k]
                    dkj = d[k][j]
                    if math.isfinite(dik) and math.isfinite(dkj):
                        viol = dij - (dik + dkj)
                        if viol > max_tri_violation:
                            max_tri_violation = viol

    if not full_triangle_check and n > 0:
        step = max(1, n // 25)
        for i in range(0, n, step):
            row_i = d[i]
            for j in range(0, n, step):
                dij = row_i[j]
                if not math.isfinite(dij):
                    continue
                for k in range(n):
                    viol = dij - (row_i[k] + d[k][j])
                    if viol > max_tri_violation:
                        max_tri_violation = viol

    all_connected = finite_pairs == n * n
    return {
        "n": n,
        "all_connected": all_connected,
        "max_self_dist": max_self,
        "min_distinct_dist": min_distinct,
        "max_symmetry_err": max_asym,
        "max_triangle_violation": max_tri_violation,
        "max_causal_time_diff_err": max_causal_err,
        "axioms_hold": (
            all_connected
            and max_self <= tol
            and min_distinct > 0.0
            and max_asym <= tol
            and max_tri_violation <= tol
            and max_causal_err <= tol
        ),
    }


def _sprinkle_2d_diamond(n_interior: int, seed: int) -> tuple[list[tuple[float, float]], list[int], list[float]]:
    """Sprinkle points into [0, 1]^2 null diamond (including corners (0,0) and (1,1))."""
    require(n_interior >= 2, "n_interior must be >= 2")
    rng = random.Random(seed)
    pts: list[tuple[float, float]] = [(0.0, 0.0)]
    for _ in range(n_interior):
        pts.append((rng.random(), rng.random()))
    pts.append((1.0, 1.0))
    pts.sort(key=lambda uv: uv[0] + uv[1])
    n = len(pts)
    tau = [u + v for u, v in pts]
    future_masks = [0] * n
    for i in range(n):
        ui, vi = pts[i]
        mask = 0
        for j in range(i + 1, n):
            uj, vj = pts[j]
            if ui <= uj and vi <= vj and (ui < uj or vi < vj):
                mask |= 1 << j
        future_masks[i] = mask
    return pts, future_masks, tau


def measure_sprinkling_gh_convergence(
    n_values: Sequence[int] = (25, 60, 140, 260),
    trials_per_n: int = 4,
    base_seed: int = 20261207,
) -> list[dict[str, float]]:
    """Measure covering radius, null-metric distortion, and GH upper bound vs. N."""
    ref_grid = [(i / 20.0, j / 20.0) for i in range(21) for j in range(21)]
    rows: list[dict[str, float]] = []

    for n_int in n_values:
        mean_cover = 0.0
        mean_distortion = 0.0
        mean_gh_ub = 0.0
        all_axioms = True

        for t in range(trials_per_n):
            pts, masks, tau = _sprinkle_2d_diamond(n_int, base_seed + n_int * 31 + t)
            d_disc = compute_discrete_null_distance(masks, tau)
            ax = verify_null_distance_axioms(
                masks,
                tau,
                dist_matrix=d_disc,
                full_triangle_check=(len(pts) <= 80),
            )
            if not ax["axioms_hold"]:
                all_axioms = False

            # Covering radius on dense 21x21 reference grid using exact continuum L1 metric
            eps_cover = 0.0
            for ru, rv in ref_grid:
                nearest = min(abs(ru - pu) + abs(rv - pv) for pu, pv in pts)
                if nearest > eps_cover:
                    eps_cover = nearest

            # Distortion against exact continuum null distance |u1-u2| + |v1-v2|
            max_distort = 0.0
            m = len(pts)
            for i in range(m):
                ui, vi = pts[i]
                row_d = d_disc[i]
                for j in range(i + 1, m):
                    uj, vj = pts[j]
                    d_cont = abs(ui - uj) + abs(vi - vj)
                    err = abs(row_d[j] - d_cont)
                    if err > max_distort:
                        max_distort = err

            gh_ub = eps_cover + 0.5 * max_distort
            mean_cover += eps_cover
            mean_distortion += max_distort
            mean_gh_ub += gh_ub

        inv = 1.0 / trials_per_n
        rows.append(
            {
                "n_total": float(n_int + 2),
                "mean_covering_radius": mean_cover * inv,
                "mean_metric_distortion": mean_distortion * inv,
                "mean_gh_upper_bound": mean_gh_ub * inv,
                "axioms_ok": 1.0 if all_axioms else 0.0,
            }
        )
    return rows


def run_all_trials() -> dict[str, object]:
    """Run all Track 3 Lab 1 benchmarks and return structured JSON-ready summary."""
    poset_cmp = compare_kr_vs_diamond_grids()
    phase = loomis_carlip_phase_sweep()

    # Verify null-distance axioms explicitly on a 4x4 2D diamond grid as well
    side = 4
    n = side * side
    coords = [_tuple_from_index(i, side, 2) for i in range(n)]
    grid_masks = [0] * n
    for i in range(n):
        ci = coords[i]
        m = 0
        for j in range(i + 1, n):
            cj = coords[j]
            if ci[0] <= cj[0] and ci[1] <= cj[1]:
                m |= 1 << j
        grid_masks[i] = m
    grid_tau = [float(u + v) for u, v in coords]
    grid_axioms = verify_null_distance_axioms(grid_masks, grid_tau)
    gh_rows = measure_sprinkling_gh_convergence()

    return {
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "epistemic_note": EPISTEMIC_BOUNDARY_NOTE,
        "kr_vs_diamond_grids": poset_cmp,
        "loomis_carlip_phase": {
            "c_act": phase["c_act"],
            "beta_c": phase["beta_c"],
            "below_keys": sorted(phase["below_curves"].keys()),
            "above_keys": sorted(phase["above_curves"].keys()),
        },
        "diamond_grid_null_axioms": grid_axioms,
        "gh_convergence": gh_rows,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2, sort_keys=True))
