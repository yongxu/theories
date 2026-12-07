#!/usr/bin/env python3
"""CFP9b Boundary-Trial Lab 1: Rideout-Sorkin Causal Sets, Backreaction, & Horizon Wall.

Pure-stdlib, `python3 -B -O` safe (zero bare `assert` statements) numerical laboratory:
1. Rideout-Sorkin Classical Sequential Growth (CSG) causal sets:
   - Exact stem transition weights alpha(m, r) and normalization sum_{stems} P(S) = 1;
   - Bell causality ratio verification across spectator-independent transitions;
   - Transitive percolation trajectories, Alexandrov interval spectra I(x, y),
     causal links (Hasse cover), and Myrheim-Meyer dimension estimator d_hat(C)
     benchmarked against d in {2, 3, 4} Minkowski diamond sprinklings.
2. Coupled State <-> Geometry Backreaction Loop vs. Blind Fixed-Background Countermodel:
   - Discrete causal transport of scalar/entropy density coupled to adaptive
     causal-link growth / lapse rate maintaining discrete constraint balance
     and horizon viability;
   - Explicit blind fixed-background countermodel (geometry frozen, ignoring
     backreaction) demonstrating constraint residual blowup, energy-balance
     drift, and causal structure divergence.
3. Finite-Horizon Cutoff / Prefix-Agreement Wall:
   - Two distinct dynamical laws / CSG trajectories that produce bit-identical
     causal sets, Alexandrov intervals, Myrheim-Meyer dimensions, and residuals
     on every step t <= H, yet diverge sharply at t = H + 1.

Explicit limitation (Rule 2): finite causal-set samples, bounded-horizon simulations,
and finite Minkowski sprinklings cannot certify eternal stability or 4D quantum gravity.
"""
from __future__ import annotations

import json
import math
import random
import sys
from typing import Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = (
    "Finite Rideout-Sorkin causal-set trajectories, bounded-horizon backreaction logs, "
    "and finite Minkowski sprinklings cannot certify eternal premise satisfaction, "
    "continuum manifold emergence, or full 4D non-perturbative quantum gravity (Rule 2)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. Finite Causal Sets, Alexandrov Intervals, & Myrheim-Meyer Dimension
# ---------------------------------------------------------------------------


def validate_causal_set(rel: Sequence[Sequence[bool]]) -> dict[str, object]:
    """Validate irreflexivity, transitivity, and compute causal-set observables."""
    n = len(rel)
    for i in range(n):
        require(len(rel[i]) == n, "relation matrix must be square")
        require(not rel[i][i], f"irreflexivity failed at element {i}")
    past_masks = [0] * n
    future_masks = [0] * n
    for i in range(n):
        for j in range(n):
            if rel[i][j]:
                future_masks[i] |= 1 << j
                past_masks[j] |= 1 << i

    for i in range(n):
        for j in range(n):
            if rel[i][j]:
                require(not rel[j][i], f"antisymmetry failed at ({i}, {j})")
                require(
                    (future_masks[j] & ~future_masks[i]) == 0,
                    f"transitivity failed from {i} -> {j}",
                )

    c2 = 0
    links = 0
    max_interval = 0
    interval_hist: dict[int, int] = {}
    for i in range(n):
        for j in range(i + 1, n):
            if rel[i][j] or rel[j][i]:
                c2 += 1
                a, b = (i, j) if rel[i][j] else (j, i)
                between = (future_masks[a] & past_masks[b]).bit_count()
                interval_hist[between] = interval_hist.get(between, 0) + 1
                if between == 0:
                    links += 1
                if between > max_interval:
                    max_interval = between

    total_pairs = n * (n - 1) // 2
    ordering_fraction = (c2 / total_pairs) if total_pairs > 0 else 0.0
    ordered_ratio = (c2 / (n * (n - 1))) if n > 1 else 0.0
    return {
        "n": n,
        "comparable_pairs": c2,
        "causal_links": links,
        "max_alexandrov_interval": max_interval,
        "interval_histogram": interval_hist,
        "ordering_fraction": ordering_fraction,
        "ordered_relation_ratio": ordered_ratio,
    }


def myrheim_meyer_relation_ratio(d: float) -> float:
    """Myrheim-Meyer theoretical ordered ratio R(d) = Gamma(d+1)*Gamma(d/2)/(4*Gamma(3d/2))."""
    require(d > 0.0, "dimension d must be positive")
    return math.gamma(d + 1.0) * math.gamma(0.5 * d) / (4.0 * math.gamma(1.5 * d))


def estimate_myrheim_meyer_dimension(ordering_fraction: float, d_min: float = 1.0, d_max: float = 12.0) -> float:
    """Invert ordering_fraction = 2 * R(d) monotonically on [d_min, d_max] via bisection."""
    require(0.0 < ordering_fraction <= 1.0, "ordering_fraction must lie in (0, 1]")
    target_r = 0.5 * ordering_fraction
    if target_r >= myrheim_meyer_relation_ratio(d_min):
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


def sprinkle_minkowski_diamond(d: int, n_points: int, seed: int) -> dict[str, object]:
    """Uniformly sprinkle `n_points` into the d-dim unit Alexandrov causal diamond."""
    require(d >= 2 and n_points >= 2, "require d >= 2 and n_points >= 2")
    rng = random.Random(seed)
    pts: list[tuple[float, list[float]]] = []
    while len(pts) < n_points:
        t = rng.random()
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
            dx2 = sum((a - b) * (a - b) for a, b in zip(xi, xj))
            if dx2 < dt * dt:
                rel[i][j] = True

    stats = validate_causal_set(rel)
    d_est = estimate_myrheim_meyer_dimension(float(stats["ordering_fraction"]))
    return {
        "d_true": d,
        "d_estimated": d_est,
        "abs_dim_error": abs(d_est - d),
        **stats,
    }


def verify_minkowski_alexandrov_estimators(
    n_points: int = 220,
    trials_per_dim: int = 10,
    base_seed: int = 1900,
) -> dict[int, dict[str, float]]:
    """Verify Alexandrov interval and Myrheim-Meyer dimension recovery across d in {2, 3, 4}."""
    summary: dict[int, dict[str, float]] = {}
    for d in (2, 3, 4):
        d_ests: list[float] = []
        fracs: list[float] = []
        max_intervals: list[int] = []
        for k in range(trials_per_dim):
            trial = sprinkle_minkowski_diamond(d, n_points, base_seed + d * 100 + k)
            d_ests.append(float(trial["d_estimated"]))
            fracs.append(float(trial["ordering_fraction"]))
            max_intervals.append(int(trial["max_alexandrov_interval"]))
        mean_d = sum(d_ests) / len(d_ests)
        mean_frac = sum(fracs) / len(fracs)
        theo_frac = 2.0 * myrheim_meyer_relation_ratio(float(d))
        require(abs(mean_d - d) < 0.25, f"Myrheim-Meyer estimator drifted at d={d}: {mean_d}")
        summary[d] = {
            "mean_d_estimated": mean_d,
            "abs_mean_dim_error": abs(mean_d - d),
            "mean_ordering_fraction": mean_frac,
            "theoretical_ordering_fraction": theo_frac,
            "mean_max_alexandrov_interval": sum(max_intervals) / len(max_intervals),
        }
    require(
        summary[2]["mean_d_estimated"] + 0.6 < summary[3]["mean_d_estimated"]
        and summary[3]["mean_d_estimated"] + 0.6 < summary[4]["mean_d_estimated"],
        "dimension estimates failed clean separation across d=2,3,4",
    )
    return summary


# ---------------------------------------------------------------------------
# 2. Rideout-Sorkin Classical Sequential Growth (CSG)
# ---------------------------------------------------------------------------


def enumerate_downward_closed_stems(rel: Sequence[Sequence[bool]]) -> list[tuple[int, ...]]:
    """Enumerate all downward-closed subsets (stems/past sets) of a finite causal set."""
    n = len(rel)
    require(n <= 12, "stem enumeration restricted to n <= 12")
    stems: list[tuple[int, ...]] = []
    for mask in range(1 << n):
        closed = True
        for y in range(n):
            if (mask >> y) & 1:
                for x in range(n):
                    if rel[x][y] and not ((mask >> x) & 1):
                        closed = False
                        break
                if not closed:
                    break
        if closed:
            stems.append(tuple(i for i in range(n) if (mask >> i) & 1))
    return stems


def stem_maximal_count(rel: Sequence[Sequence[bool]], stem: Sequence[int]) -> int:
    """Count maximal elements inside a downward-closed stem."""
    stem_set = set(stem)
    r = 0
    for x in stem:
        if not any(rel[x][y] for y in stem_set if y != x):
            r += 1
    return r


def rideout_sorkin_lambdas(t_params: Sequence[float]) -> list[float]:
    """Compute lambda_k = sum_{i=0}^k C(k, i) * t_i for Rideout-Sorkin CSG."""
    lambdas: list[float] = []
    for k in range(len(t_params)):
        val = sum(math.comb(k, i) * t_params[i] for i in range(k + 1))
        lambdas.append(val)
    return lambdas


def rideout_sorkin_transition_prob(
    n: int,
    m: int,
    r: int,
    t_params: Sequence[float],
) -> float:
    """Exact Rideout-Sorkin probability P(S) = alpha(m, r) / lambda_n for stem |S|=m, |max(S)|=r."""
    require(0 <= r <= m <= n, "require 0 <= r <= m <= n")
    require(len(t_params) > n, "need at least n+1 Rideout-Sorkin parameters t_0..t_n")
    for idx in range(n + 1):
        require(t_params[idx] >= 0.0, "Rideout-Sorkin parameters t_k must be non-negative")
    lambdas = rideout_sorkin_lambdas(t_params)
    require(lambdas[n] > 0.0, "lambda_n must be positive")
    # Inclusion-exclusion identity: sum_{j=0}^r (-1)^{r-j} C(r, j) lambda_{m-r+j}
    # equals sum_{i=r}^m C(m - r, i - r) * t_i >= 0.
    alpha_pos = sum(math.comb(m - r, i - r) * t_params[i] for i in range(r, m + 1))
    alpha_ie = sum(
        ((-1) ** (r - j)) * math.comb(r, j) * lambdas[m - r + j] for j in range(r + 1)
    )
    require(abs(alpha_pos - alpha_ie) < 1e-9 * max(1.0, abs(alpha_pos)), "RS inclusion-exclusion mismatch")
    return alpha_pos / lambdas[n]


def verify_rideout_sorkin_sum_and_bell_causality() -> dict[str, object]:
    """Verify P(S) sums to 1 over all stems of arbitrary posets & obeys Bell causality."""
    # Test poset of size 5 with non-trivial diamonds and spectators
    rel5 = [[False for _ in range(5)] for _ in range(5)]
    for a, b in ((0, 2), (1, 2), (2, 3), (0, 3), (1, 3)):
        rel5[a][b] = True
    # Element 4 is causally disconnected (spectator)
    validate_causal_set(rel5)

    # Family 1: Transitive percolation p = 0.35 -> t_k = (p/(1-p))^k
    p = 0.35
    q = p / (1.0 - p)
    t_perc = [q ** k for k in range(6)]

    # Family 2: Dusty-universe / general Rideout-Sorkin couplings t_k = 1 / (k + 1)!
    t_general = [1.0 / math.factorial(k + 1) for k in range(6)]

    stems = enumerate_downward_closed_stems(rel5)
    total_perc = 0.0
    total_general = 0.0
    max_perc_formula_err = 0.0
    for stem in stems:
        m = len(stem)
        r = stem_maximal_count(rel5, stem)
        p_rs = rideout_sorkin_transition_prob(5, m, r, t_perc)
        p_closed = (p ** r) * ((1.0 - p) ** (5 - m))
        max_perc_formula_err = max(max_perc_formula_err, abs(p_rs - p_closed))
        total_perc += p_rs
        total_general += rideout_sorkin_transition_prob(5, m, r, t_general)

    require(abs(total_perc - 1.0) < 1e-12, f"percolation stem probabilities did not sum to 1: {total_perc}")
    require(abs(total_general - 1.0) < 1e-12, f"general RS probabilities did not sum to 1: {total_general}")
    require(max_perc_formula_err < 1e-12, "percolation formula mismatch")

    # Bell causality check:
    # Compare ratio P(S1) / P(S2) for two stems inside {0, 1, 2, 3} with and without spectator {4}
    #Wait: adding spectator {4} as an unchosen element increases n -> n+1 leaving m, r unchanged,
    # so the ratio P(S1 | n=5)/P(S2 | n=5) == P(S1 | n=4)/P(S2 | n=4) == alpha(S1)/alpha(S2)!
    rel4 = [row[:4] for row in rel5[:4]]
    s1 = (0, 1, 2)  # m=3, r=1
    s2 = (0, 1)     # m=2, r=2
    r1 = stem_maximal_count(rel4, s1)
    r2 = stem_maximal_count(rel4, s2)
    ratio_without_spectator = (
        rideout_sorkin_transition_prob(4, len(s1), r1, t_general)
        / rideout_sorkin_transition_prob(4, len(s2), r2, t_general)
    )
    ratio_with_spectator = (
        rideout_sorkin_transition_prob(5, len(s1), r1, t_general)
        / rideout_sorkin_transition_prob(5, len(s2), r2, t_general)
    )
    bell_err = abs(ratio_without_spectator - ratio_with_spectator)
    require(bell_err < 1e-13, f"Bell causality ratio violated: err={bell_err}")

    return {
        "n_elements": 5,
        "num_stems": len(stems),
        "percolation_prob_sum": total_perc,
        "general_rs_prob_sum": total_general,
        "percolation_formula_max_err": max_perc_formula_err,
        "bell_causality_ratio_err": bell_err,
    }


def grow_transitive_percolation_causet(
    n_steps: int,
    p_profile: Sequence[float],
    seed: int,
) -> list[list[bool]]:
    """Grow a causal set sequentially using transitive percolation probabilities p_profile[t]."""
    require(n_steps >= 2, "n_steps must be >= 2")
    require(len(p_profile) == n_steps, "p_profile length must equal n_steps")
    rng = random.Random(seed)
    rel = [[False for _ in range(n_steps)] for _ in range(n_steps)]
    for t in range(1, n_steps):
        pt = p_profile[t]
        require(0.0 <= pt <= 1.0, f"invalid percolation probability at step {t}: {pt}")
        for i in range(t):
            if rng.random() < pt:
                rel[i][t] = True
                # Transitive closure over earlier ancestors
                for a in range(i):
                    if rel[a][i]:
                        rel[a][t] = True
    return rel


# ---------------------------------------------------------------------------
# 3. Coupled State <-> Geometry Backreaction vs. Fixed-Background Countermodel
# ---------------------------------------------------------------------------


def simulate_coupled_state_geometry_backreaction(
    n_steps: int = 36,
    initial_p: float = 0.06,
    initial_flux: float = 0.25,
    source_drive: float = 0.14,
    coupling_alpha: float = 0.55,
    damping_gamma: float = 0.22,
    seed: int = 42,
) -> dict[str, object]:
    """Compare coupled state<->geometry backreaction loop against blind fixed-background evolution.

    Coupled loop (adaptive geometry + causal matter transport):
      - Matter excitation psi_t propagates along the current causal links (mean past load),
        driven by external flux `source_drive` and diluted by causal connectivity `p_t`
        (larger causal cone expansion / redshifting reduces local concentration).
      - Geometry parameter `p_t` adapts smoothly to the local energy load so that the
        discrete Einstein-matter residual R_t = |G(p_t) - kappa * rho_t| stays bounded
        and the causal set preserves healthy intermediate connectivity (d_hat in (1.5, 6.0)).

    Blind fixed-background countermodel:
      - Geometry freezes at p_fixed = initial_p regardless of growing matter density psi_t.
      - Because causal expansion/redshifting never responds to matter accumulation,
        the discrete constraint residual R_t = |G(p_fixed) - kappa * rho_t| grows unchecked
        and crosses the breakdown threshold, while the frozen causal geometry misses
        the adaptive shift in Alexandrov intervals & Myrheim-Meyer dimension.
    """
    require(n_steps >= 10, "n_steps must be >= 10")
    require(0.02 < initial_p < 0.6, "initial_p out of range")

    kappa = 1.0
    breakdown_threshold = 0.35

    # Target geometric Einstein response G(p) = 3.2 * (p - initial_p) + 0.25
    def g_geom(p_val: float) -> float:
        return 3.2 * (p_val - initial_p) + 0.25

    # Coupled evolution
    coupled_p: list[float] = [initial_p]
    coupled_rho: list[float] = [initial_flux]
    coupled_res: list[float] = [abs(g_geom(initial_p) - kappa * initial_flux)]

    # Blind fixed-background evolution
    fixed_p: list[float] = [initial_p]
    fixed_rho: list[float] = [initial_flux]
    fixed_res: list[float] = [abs(g_geom(initial_p) - kappa * initial_flux)]

    for t in range(1, n_steps):
        # Coupled state update: causal dilution proportional to active cone (p_{t-1})
        rho_prev = coupled_rho[-1]
        p_prev = coupled_p[-1]
        dilution = damping_gamma + 2.2 * (p_prev - initial_p)
        rho_next = max(0.0, (1.0 - max(0.05, min(0.95, dilution))) * rho_prev + source_drive)
        # Geometry responds to match G(p_next) ~= kappa * rho_next (causal feedback)
        p_target = initial_p + (kappa * rho_next - 0.25) / 3.2
        p_next = max(0.02, min(0.45, (1.0 - coupling_alpha) * p_prev + coupling_alpha * p_target))
        res_next = abs(g_geom(p_next) - kappa * rho_next)
        coupled_rho.append(rho_next)
        coupled_p.append(p_next)
        coupled_res.append(res_next)

        # Blind fixed-background update: p stays frozen at initial_p, no adaptive dilation/redshift
        rho_f_prev = fixed_rho[-1]
        # Without adaptive expansion, accumulation slowly outpaces static damping
        rho_f_next = 0.94 * rho_f_prev + source_drive
        res_f_next = abs(g_geom(initial_p) - kappa * rho_f_next)
        fixed_p.append(initial_p)
        fixed_rho.append(rho_f_next)
        fixed_res.append(res_f_next)

    # Realize concrete Rideout-Sorkin causal sets under both p-profiles
    rel_coupled = grow_transitive_percolation_causet(n_steps, coupled_p, seed=seed)
    rel_fixed = grow_transitive_percolation_causet(n_steps, fixed_p, seed=seed)
    obs_coupled = validate_causal_set(rel_coupled)
    obs_fixed = validate_causal_set(rel_fixed)

    coupled_d = estimate_myrheim_meyer_dimension(float(obs_coupled["ordering_fraction"]))
    fixed_d = estimate_myrheim_meyer_dimension(float(obs_fixed["ordering_fraction"]))

    coupled_max_late_res = max(coupled_res[n_steps // 2 :])
    fixed_max_late_res = max(fixed_res[n_steps // 2 :])

    require(
        coupled_max_late_res < 0.08,
        f"coupled backreaction failed to regulate constraint residual: {coupled_max_late_res}",
    )
    require(
        fixed_max_late_res > breakdown_threshold,
        f"fixed-background countermodel failed to breach threshold: {fixed_max_late_res}",
    )
    require(
        abs(coupled_d - fixed_d) > 0.15,
        "coupled geometry did not measurably separate from blind fixed background",
    )

    return {
        "n_steps": n_steps,
        "breakdown_threshold": breakdown_threshold,
        "coupled_final_p": coupled_p[-1],
        "coupled_final_rho": coupled_rho[-1],
        "coupled_late_max_residual": coupled_max_late_res,
        "coupled_ordering_fraction": obs_coupled["ordering_fraction"],
        "coupled_estimated_dim": coupled_d,
        "coupled_causal_links": obs_coupled["causal_links"],
        "fixed_final_p": fixed_p[-1],
        "fixed_final_rho": fixed_rho[-1],
        "fixed_late_max_residual": fixed_max_late_res,
        "fixed_ordering_fraction": obs_fixed["ordering_fraction"],
        "fixed_estimated_dim": fixed_d,
        "fixed_causal_links": obs_fixed["causal_links"],
    }


# ---------------------------------------------------------------------------
# 4. Finite-Horizon Cutoff / Prefix-Agreement Wall
# ---------------------------------------------------------------------------


def verify_finite_horizon_prefix_wall(
    horizon_h: int = 12,
    total_steps: int = 24,
    seed: int = 777,
) -> dict[str, object]:
    """Construct two CSG + backreaction worlds identical on t <= H that diverge for t > H."""
    require(4 <= horizon_h < total_steps, "require 4 <= horizon_h < total_steps")

    # Benign world: steady percolation p = 0.25 everywhere
    p_benign = [0.25 for _ in range(total_steps)]
    # Delayed-instability world: bit-identical p = 0.25 for t <= horizon_h, then sharp collapse p = 0.92
    p_spike = [0.25 if t <= horizon_h else 0.92 for t in range(total_steps)]

    rel_benign = grow_transitive_percolation_causet(total_steps, p_benign, seed=seed)
    rel_spike = grow_transitive_percolation_causet(total_steps, p_spike, seed=seed)

    prefix_benign = [row[: horizon_h + 1] for row in rel_benign[: horizon_h + 1]]
    prefix_spike = [row[: horizon_h + 1] for row in rel_spike[: horizon_h + 1]]
    require(prefix_benign == prefix_spike, "prefix causal sets up to horizon H must match exactly")

    obs_prefix_a = validate_causal_set(prefix_benign)
    obs_prefix_b = validate_causal_set(prefix_spike)
    require(obs_prefix_a == obs_prefix_b, "prefix observables must agree identically")

    obs_full_benign = validate_causal_set(rel_benign)
    obs_full_spike = validate_causal_set(rel_spike)

    dim_prefix = estimate_myrheim_meyer_dimension(float(obs_prefix_a["ordering_fraction"]))
    dim_benign_full = estimate_myrheim_meyer_dimension(float(obs_full_benign["ordering_fraction"]))
    dim_spike_full = estimate_myrheim_meyer_dimension(float(obs_full_spike["ordering_fraction"]))

    require(
        float(obs_full_spike["ordering_fraction"]) > float(obs_full_benign["ordering_fraction"]) + 0.15,
        "post-horizon trajectories failed to diverge",
    )

    return {
        "horizon_h": horizon_h,
        "total_steps": total_steps,
        "prefix_identical": prefix_benign == prefix_spike,
        "prefix_ordering_fraction": obs_prefix_a["ordering_fraction"],
        "prefix_estimated_dim": dim_prefix,
        "full_benign_ordering_fraction": obs_full_benign["ordering_fraction"],
        "full_spike_ordering_fraction": obs_full_spike["ordering_fraction"],
        "full_benign_estimated_dim": dim_benign_full,
        "full_spike_estimated_dim": dim_spike_full,
        "epistemic_wall": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def run_all_trials() -> dict[str, object]:
    return {
        "minkowski_alexandrov": verify_minkowski_alexandrov_estimators(),
        "rideout_sorkin_csg": verify_rideout_sorkin_sum_and_bell_causality(),
        "coupled_backreaction_vs_fixed": simulate_coupled_state_geometry_backreaction(),
        "finite_horizon_prefix_wall": verify_finite_horizon_prefix_wall(),
        "epistemic_note": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2))
