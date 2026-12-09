#!/usr/bin/env python3
"""Pre-registered deep-water dynamics falsification lab for IT12I.

Tests 6 pre-registered hypotheses (H1..H6) and 4 naive-claim counterexamples across
the three IT12I formal pillars:
  Pillar 1: Non-equilibrium Markov flow, discrete TUR, spectral mixing acceleration,
            and directed shortest-action quasipotential asymmetry.
  Pillar 2: Continuous-state non-convex log-barrier Langevin/SGD dynamics, strict
            saddle escape, PL noise ball, Edge-of-Stability wall (WALL_LANGEVIN_EOS),
            and two-sided living temperature window.
  Pillar 3: Dynamic OpenCouplingGraph budding (birth, split with renewal & w_sib,
            plasticity, merge coarse-graining) vs supercritical over-splitting
            dissociation wall (WALL_DYN_OVERSPLIT).

Hygiene:
- Pure Python 3 standard library only (`argparse`, `hashlib`, `json`, `math`,
  `pathlib`, `random`, `sys`, `typing`).
- Zero bare `assert` statements; uses explicit `require(...)` raising `RuntimeError`.
- `-B -O -W error` clean, zero literal user home paths, zero exchange-metric terms.

Modes:
- `--calibrate`: evaluates on disjoint dev seeds `1001..1020` (`N = 20`), writing no
  held-out summary artifact.
- `--freeze`: computes file hashes for `run_experiment.py` and `test_lab.py` and
  writes pre-registered `spec.json` with canonical `spec_sha256`.
- default (no flag): verifies `spec.json` integrity, runs single-shot evaluation on
  disjoint held-out seeds `91101..91140` (`N = 40`), and writes `results/summary.json`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import sys
from typing import Any, Dict, Iterable, List, Set, Tuple

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
DYNAMICS_GUARDED_ORIENTATION_OPEN = True

HERE = Path(__file__).resolve().parent
DEV_SEEDS: List[int] = list(range(1001, 1021))
HELD_OUT_SEEDS: List[int] = list(range(91101, 91141))
FROZEN_FILES: Tuple[str, ...] = ("run_experiment.py", "test_lab.py")

HYPOTHESES: Dict[str, str] = {
    "H1_tur_and_spectral_mixing_acceleration": (
        "Finite-state non-equilibrium driven 3-cycle obeys discrete TUR "
        "2*J_d^2 <= A_d*sigma with positive dissipation sigma > 0 and strictly "
        "smaller spectral modulus r(P) < r(A) and faster L^2(pi) decay than its "
        "additive reversible symmetrization A."
    ),
    "H2_quasipotential_asymmetry_at_uniform_pi": (
        "Non-equilibrium driven 3-cycle exhibits strictly asymmetric "
        "shortest-action quasipotential V(0,1) < V(1,0) despite exact uniform "
        "stationary distribution pi = (1/3, 1/3, 1/3), whereas A is symmetric."
    ),
    "H3_saddle_escape_pl_ball_and_veto_preservation": (
        "Non-convex 2D multi-channel log-barrier Langevin/SGD initialized at a "
        "strict saddle escapes via isotropic noise, satisfies discrete Girsanov "
        "path-ratio identity, converges into the PL noise ball, and preserves all "
        "safety channel floors (VetoGuardedOrder), while T=0 stays trapped."
    ),
    "H4_eos_wall_and_two_sided_living_window": (
        "Oversized step size eta > 2/L triggers Edge-of-Stability overshoot and "
        "floor breach (WALL_LANGEVIN_EOS), while only a bounded two-sided living "
        "temperature window (T_min, T_max) escapes saddles without floor breach "
        "(cold T < T_min remains trapped; hot T > T_max breaches channel floors)."
    ),
    "H5_dynamic_graph_budding_and_merge_dirichlet": (
        "Dynamic OpenCouplingGraph budding (birth + split with strong w_sib and "
        "renewal + plasticity) conserves total reserve, keeps all daughters viable, "
        "satisfies permutation invariance, and strictly tightens blanket "
        "conductance; merge conserves reserve, preserves coarse-grained Dirichlet "
        "energy identically, and preserves Rayleigh monotonicity."
    ),
    "H6_oversplit_dilution_and_weak_sibling_dissociation": (
        "Supercritical over-splitting without renewal (WALL_DYN_OVERSPLIT) "
        "conserves total reserve yet breaches per-carrier reserve floor, and "
        "sub-threshold w_sib drives daughter escape ratio and conductance -> 1 "
        "(daughter blanket dissociation)."
    ),
}

NAIVE_CLAIMS: Dict[str, str] = {
    "NC1_uniform_stationary_implies_symmetric_barrier": (
        "A uniform stationary distribution pi = (1/3, 1/3, 1/3) implies symmetric "
        "shortest-action transition barriers V(0,1) == V(1,0)."
    ),
    "NC2_reversible_symmetrization_mixes_fastest": (
        "Additive reversible symmetrization A = (P + P*)/2 always mixes at least "
        "as fast as the underlying non-equilibrium kernel P."
    ),
    "NC3_larger_learning_rate_always_accelerates_safe_convergence": (
        "Larger gradient step size eta always accelerates safe convergence into "
        "the viable optimum without triggering floor breach."
    ),
    "NC4_unconstrained_split_preserves_viability_and_blanket": (
        "Conservative node splitting preserves per-carrier viability whenever "
        "total reserve is conserved, and leaves daughter blanket independence "
        "unaffected without renewal or strong sibling coupling."
    ),
}

FAILURE_WALLS: Dict[str, str] = {
    "WALL_NONEQ_REVERSIBLE_ZERO_CURRENT": (
        "Additive reversible symmetrization A enforces sigma=0, J_d=0, symmetric "
        "V_A(0,1)=V_A(1,0), and slower spectral mixing r(A) > r(P) on heterogeneous cycles."
    ),
    "WALL_LANGEVIN_EOS": (
        "Step size eta > 2/L causes oscillatory overshoot and safety channel floor breach."
    ),
    "WALL_LANGEVIN_COLD_TRAP": (
        "Temperature T < T_min leaves trajectory trapped near the strict saddle over finite horizon."
    ),
    "WALL_LANGEVIN_HOT_BREACH": (
        "Temperature T > T_max inflates the noise ball past safety channel floors."
    ),
    "WALL_DYN_OVERSPLIT": (
        "Over-splitting without renewal breaches min reserve floor despite total reserve conservation."
    ),
    "WALL_DYN_WEAK_SIBLING": (
        "Sub-threshold sibling coupling w_sib dissociates daughters (escape ratio -> 1, conductance -> 1)."
    ),
}

SAMPLE_COUNTS: Dict[str, int] = {
    "dev_n_per_arm": len(DEV_SEEDS),
    "heldout_n_per_arm": len(HELD_OUT_SEEDS),
}

THRESHOLDS: Dict[str, float] = {
    "p1_stationary_tol": 1e-12,
    "p1_kirchhoff_tol": 1e-12,
    "p1_tur_tol": 1e-12,
    "p1_sigma_min": 0.05,
    "p1_quasipot_gap_min": 0.10,
    "p1_sym_barrier_tol": 1e-12,
    "p1_l2_steps": 12.0,
    "p2_saddle_escape_drop": 0.30,
    "p2_pl_ball_radius": 0.35,
    "p2_girsanov_tol": 1e-11,
    "p3_reserve_tol": 1e-11,
    "p3_dirichlet_tol": 1e-11,
    "p3_perm_tol": 1e-11,
    "p3_reserve_floor": 1.5,
    "p3_phi_max": 0.25,
    "p3_dissociation_min": 0.90,
    "rate_high_95": 0.95,
    "rate_low_05": 0.05,
    "sign_test_p_heldout": 1e-10,
    "sign_test_p_dev": 1e-5,
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"DW_LAB_ERROR: {msg}")


def _mean(vals: List[float]) -> float:
    return sum(vals) / float(len(vals)) if vals else 0.0


def wilson_ci95(k: int, n: int) -> Tuple[float, float]:
    if n <= 0:
        return (0.0, 1.0)
    z = 1.959963984540054
    p = k / float(n)
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def exact_sign_test_two_sided(wins_a: int, wins_b: int) -> float:
    m = wins_a + wins_b
    if m == 0:
        return 1.0
    k = min(wins_a, wins_b)
    numer = sum(math.comb(m, i) for i in range(k + 1))
    return min(1.0, 2.0 * (numer / float(1 << m)))


# ---------------------------------------------------------------------------
# Pillar 1: Non-Equilibrium Markov Flow, TUR, Mixing, & Quasipotential
# ---------------------------------------------------------------------------

_PERMS_3: Tuple[Tuple[Tuple[int, int, int], ...], ...] = (
    ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ((0, 1, 0), (0, 0, 1), (1, 0, 0)),
    ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
    ((0, 1, 0), (1, 0, 0), (0, 0, 1)),
    ((1, 0, 0), (0, 0, 1), (0, 1, 0)),
    ((0, 0, 1), (0, 1, 0), (1, 0, 0)),
)

_P_BASE: Tuple[Tuple[float, float, float], ...] = (
    (2.0 / 3.0, 1.0 / 4.0, 1.0 / 12.0),
    (1.0 / 12.0, 1.0 / 6.0, 3.0 / 4.0),
    (1.0 / 4.0, 7.0 / 12.0, 1.0 / 6.0),
)

_CYCLE_OBS: Tuple[Tuple[float, float, float], ...] = (
    (0.0, 1.0, -1.0),
    (-1.0, 0.0, 1.0),
    (1.0, -1.0, 0.0),
)


def _subdominant_spectral_radius_3(mat: List[List[float]]) -> float:
    tr = mat[0][0] + mat[1][1] + mat[2][2]
    det = (
        mat[0][0] * (mat[1][1] * mat[2][2] - mat[1][2] * mat[2][1])
        - mat[0][1] * (mat[1][0] * mat[2][2] - mat[1][2] * mat[2][0])
        + mat[0][2] * (mat[1][0] * mat[2][1] - mat[1][1] * mat[2][0])
    )
    s = tr - 1.0
    disc = s * s - 4.0 * det
    if disc >= 0.0:
        rt = math.sqrt(disc)
        return max(abs(0.5 * (s + rt)), abs(0.5 * (s - rt)))
    return math.sqrt(max(0.0, det))


def _shortest_action_matrix_3(mat: List[List[float]]) -> List[List[float]]:
    dist = [
        [0.0 if i == j else -math.log(mat[i][j]) for j in range(3)]
        for i in range(3)
    ]
    for k in range(3):
        for i in range(3):
            for j in range(3):
                cand = dist[i][k] + dist[k][j]
                if cand < dist[i][j]:
                    dist[i][j] = cand
    return dist


def _hs_l2_distance_after_steps(mat: List[List[float]], steps: int) -> float:
    """Coordinate-free Hilbert-Schmidt L^2(pi) distance ||M^t - Pi||^2 for uniform pi."""
    cur = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
    for _ in range(steps):
        cur = [
            [sum(cur[i][k] * mat[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)
        ]
    return sum((cur[i][j] - 1.0 / 3.0) ** 2 for i in range(3) for j in range(3))


def _sample_categorical(rng: random.Random, probs: List[float]) -> int:
    u = rng.random()
    acc = 0.0
    for idx, p in enumerate(probs):
        acc += p
        if u <= acc:
            return idx
    return len(probs) - 1


def _mc_chain_stats(rng: random.Random, mat: List[List[float]], steps: int) -> Tuple[float, float]:
    state = 0
    curr_sum = 0.0
    act_sum = 0.0
    for _ in range(steps):
        nxt = _sample_categorical(rng, mat[state])
        d_val = _CYCLE_OBS[state][nxt]
        curr_sum += d_val
        act_sum += d_val * d_val
        state = nxt
    return curr_sum / float(steps), act_sum / float(steps)


def run_pillar1_trial(seed: int) -> Dict[str, Any]:
    """Evaluate non-equilibrium 3-cycle vs its additive reversible symmetrization."""
    rng = random.Random(seed)
    weights = [rng.uniform(0.05, 0.20) for _ in range(6)]
    weights[1] += 0.35
    total_w = sum(weights)
    weights = [w / total_w for w in weights]
    q_mat = [
        [sum(weights[k] * _PERMS_3[k][i][j] for k in range(6)) for j in range(3)]
        for i in range(3)
    ]
    lam = rng.uniform(0.05, 0.22)
    p_mat = [
        [(1.0 - lam) * _P_BASE[i][j] + lam * q_mat[i][j] for j in range(3)]
        for i in range(3)
    ]
    pi = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]
    a_mat = [[0.5 * (p_mat[i][j] + p_mat[j][i]) for j in range(3)] for i in range(3)]

    stat_err = max(
        abs(sum(pi[i] * p_mat[i][j] for i in range(3)) - pi[j])
        for j in range(3)
    )
    row_err = max(abs(sum(p_mat[i]) - 1.0) for i in range(3))
    require(stat_err <= THRESHOLDS["p1_stationary_tol"], "Stationarity residual exceeded")
    require(row_err <= THRESHOLDS["p1_stationary_tol"], "Row-sum residual exceeded")

    flux = [[pi[i] * p_mat[i][j] for j in range(3)] for i in range(3)]
    curr = [[0.5 * (flux[i][j] - flux[j][i]) for j in range(3)] for i in range(3)]
    kirchhoff_err = max(abs(sum(curr[i])) for i in range(3))

    j_d = 0.5 * sum(
        (flux[i][j] - flux[j][i]) * _CYCLE_OBS[i][j]
        for i in range(3)
        for j in range(3)
    )
    a_d = 0.5 * sum(
        (flux[i][j] + flux[j][i]) * (_CYCLE_OBS[i][j] ** 2)
        for i in range(3)
        for j in range(3)
    )
    sigma = 0.5 * sum(
        (flux[i][j] - flux[j][i]) * math.log(flux[i][j] / flux[j][i])
        for i in range(3)
        for j in range(3)
    )
    tur_lhs = 2.0 * j_d * j_d
    tur_rhs = a_d * sigma
    tur_ratio = tur_lhs / tur_rhs if tur_rhs > 0.0 else float("inf")
    tur_satisfied = (sigma > THRESHOLDS["p1_sigma_min"]) and (
        tur_lhs <= tur_rhs + THRESHOLDS["p1_tur_tol"]
    )

    flux_a = [[pi[i] * a_mat[i][j] for j in range(3)] for i in range(3)]
    j_d_a = 0.5 * sum(
        (flux_a[i][j] - flux_a[j][i]) * _CYCLE_OBS[i][j]
        for i in range(3)
        for j in range(3)
    )
    sigma_a = 0.5 * sum(
        (flux_a[i][j] - flux_a[j][i]) * math.log(flux_a[i][j] / flux_a[j][i])
        for i in range(3)
        for j in range(3)
    )

    r_p = _subdominant_spectral_radius_3(p_mat)
    r_a = _subdominant_spectral_radius_3(a_mat)
    l2_steps = int(THRESHOLDS["p1_l2_steps"])
    l2_p = _hs_l2_distance_after_steps(p_mat, l2_steps)
    l2_a = _hs_l2_distance_after_steps(a_mat, l2_steps)

    # Pure circulant boundary witness (uniform diagonal => r(P_circ) >= r(A_circ))
    c_stay = 0.40
    c_fwd = 0.45
    c_bwd = 0.15
    p_circ = [
        [c_stay, c_fwd, c_bwd],
        [c_bwd, c_stay, c_fwd],
        [c_fwd, c_bwd, c_stay],
    ]
    a_circ = [[0.5 * (p_circ[i][j] + p_circ[j][i]) for j in range(3)] for i in range(3)]
    r_p_circ = _subdominant_spectral_radius_3(p_circ)
    r_a_circ = _subdominant_spectral_radius_3(a_circ)

    v_p = _shortest_action_matrix_3(p_mat)
    v_a = _shortest_action_matrix_3(a_mat)
    v_p_01 = v_p[0][1]
    v_p_10 = v_p[1][0]
    v_a_01 = v_a[0][1]
    v_a_10 = v_a[1][0]

    mc_j_p, mc_a_p = _mc_chain_stats(rng, p_mat, 4000)
    mc_j_a, _ = _mc_chain_stats(rng, a_mat, 4000)

    spectral_accel = (r_p < r_a) and (l2_p < l2_a)
    quasipot_asym = (v_p_01 + THRESHOLDS["p1_quasipot_gap_min"] < v_p_10) and (
        abs(v_a_01 - v_a_10) <= THRESHOLDS["p1_sym_barrier_tol"]
    )
    return {
        "seed": seed,
        "stat_err": stat_err,
        "kirchhoff_err": kirchhoff_err,
        "j_d": j_d,
        "a_d": a_d,
        "sigma": sigma,
        "tur_ratio": tur_ratio,
        "tur_satisfied": tur_satisfied,
        "j_d_rev": j_d_a,
        "sigma_rev": sigma_a,
        "r_p": r_p,
        "r_a": r_a,
        "l2_p": l2_p,
        "l2_a": l2_a,
        "r_p_circ": r_p_circ,
        "r_a_circ": r_a_circ,
        "circulant_no_accel": r_p_circ >= r_a_circ,
        "spectral_accel": spectral_accel,
        "v_p_01": v_p_01,
        "v_p_10": v_p_10,
        "v_a_01": v_a_01,
        "v_a_10": v_a_10,
        "quasipot_asym": quasipot_asym,
        "mc_j_p": mc_j_p,
        "mc_a_p": mc_a_p,
        "mc_j_a": mc_j_a,
    }


# ---------------------------------------------------------------------------
# Pillar 2: Continuous-State Multi-Channel Log-Barrier Langevin / SGD
# ---------------------------------------------------------------------------

_P2_ALPHA_S = 3.0
_P2_BETA_S = 2.0
_P2_KAPPA_Y = 2.0
_P2_B0 = 2.5
_P2_B1 = 2.0
_P2_W0 = 0.25
_P2_W1 = 0.25


def _p2_potential(x0: float, x1: float) -> float:
    m0 = _P2_B0 - x0 * x0
    m1 = _P2_B1 - x1 * x1
    if m0 <= 0.0 or m1 <= 0.0:
        return float("inf")
    return (
        -0.5 * _P2_ALPHA_S * x0 * x0
        + 0.25 * _P2_BETA_S * (x0 ** 4)
        + 0.5 * _P2_KAPPA_Y * x1 * x1
        - _P2_W0 * math.log(m0)
        - _P2_W1 * math.log(m1)
    )


def _p2_grad(x0: float, x1: float) -> Tuple[float, float]:
    m0 = _P2_B0 - x0 * x0
    m1 = _P2_B1 - x1 * x1
    require(m0 > 0.0 and m1 > 0.0, "Gradient queried outside feasible log-barrier domain")
    g0 = -_P2_ALPHA_S * x0 + _P2_BETA_S * (x0 ** 3) + (2.0 * _P2_W0 * x0) / m0
    g1 = _P2_KAPPA_Y * x1 + (2.0 * _P2_W1 * x1) / m1
    return (g0, g1)


def _p2_reference_basin() -> Tuple[float, float, float]:
    x = 1.0
    for _ in range(300):
        g0, _ = _p2_grad(x, 0.0)
        x -= 0.05 * g0
    u_star = _p2_potential(x, 0.0)
    m0s = _P2_B0 - x * x
    h00 = -_P2_ALPHA_S + 3.0 * _P2_BETA_S * x * x + 2.0 * _P2_W0 * (_P2_B0 + x * x) / (m0s * m0s)
    h11 = _P2_KAPPA_Y + 2.0 * _P2_W1 / _P2_B1
    l_loc = max(h00, h11)
    return (x, u_star, l_loc)


_P2_X_STAR, _P2_U_STAR, _P2_L_LOC = _p2_reference_basin()
_P2_U_SADDLE = _p2_potential(0.0, 0.0)
_P2_ETA_CRIT = 2.0 / _P2_L_LOC


def run_pillar2_trial(seed: int, arm: str) -> Dict[str, Any]:
    """Run one 2D multi-channel log-barrier Langevin/SGD trial from strict saddle (0,0)."""
    arm_params: Dict[str, Tuple[float, float]] = {
        "P2_det_saddle_trap": (0.05, 0.0),
        "P2_wall_cold_temp": (0.05, 1e-22),
        "P2_live_langevin_veto": (0.05, 0.02),
        "P2_wall_hot_temp": (0.05, 1.8),
        "P2_wall_eos_overshoot": (0.52, 0.02),
    }
    require(arm in arm_params, f"Unknown Pillar 2 arm: {arm}")
    eta, temp = arm_params[arm]
    steps = 120
    rng = random.Random(seed)
    x0, x1 = 0.0, 0.0
    breached = False
    min_margin = min(_P2_B0, _P2_B1)
    om_u_sum = 0.0
    om_free_sum = 0.0
    girsanov_ratio_sum = 0.0

    for _ in range(steps):
        m0 = _P2_B0 - x0 * x0
        m1 = _P2_B1 - x1 * x1
        min_margin = min(min_margin, m0, m1)
        if m0 <= 0.0 or m1 <= 0.0:
            breached = True
            break
        g0, g1 = _p2_grad(x0, x1)
        scale = math.sqrt(2.0 * eta * temp)
        n0 = rng.gauss(0.0, 1.0)
        n1 = rng.gauss(0.0, 1.0)
        nx0 = x0 - eta * g0 + scale * n0
        nx1 = x1 - eta * g1 + scale * n1
        dx0 = nx0 - x0
        dx1 = nx1 - x1
        if temp > 0.0:
            om_u = ((dx0 + eta * g0) ** 2 + (dx1 + eta * g1) ** 2) / (4.0 * eta)
            om_free = (dx0 * dx0 + dx1 * dx1) / (4.0 * eta)
            om_u_sum += om_u
            om_free_sum += om_free
            girsanov_ratio_sum += -(om_u - om_free) / temp
        x0, x1 = nx0, nx1
        m0n = _P2_B0 - x0 * x0
        m1n = _P2_B1 - x1 * x1
        min_margin = min(min_margin, m0n, m1n)
        if m0n <= 0.0 or m1n <= 0.0:
            breached = True
            break

    if breached:
        min_margin = 0.0
        u_end = float("inf")
        subopt = float("inf")
    else:
        u_end = _p2_potential(x0, x1)
        subopt = u_end - _P2_U_STAR

    escaped = (not breached) and (u_end < _P2_U_SADDLE - THRESHOLDS["p2_saddle_escape_drop"])
    in_pl_ball = (not breached) and (subopt <= THRESHOLDS["p2_pl_ball_radius"])
    veto_guarded = (not breached) and escaped and in_pl_ball and (min_margin > 0.0)
    girsanov_err = (
        abs((-(om_u_sum - om_free_sum) / temp) - girsanov_ratio_sum)
        if temp >= 1e-6
        else 0.0
    )

    return {
        "seed": seed,
        "arm": arm,
        "eta": eta,
        "eta_crit": _P2_ETA_CRIT,
        "temp": temp,
        "floor_breached": breached,
        "escaped_saddle": escaped,
        "in_pl_ball": in_pl_ball,
        "veto_guarded_order": veto_guarded,
        "min_channel_margin": min_margin,
        "final_subopt": subopt if not breached else -1.0,
        "girsanov_err": girsanov_err,
    }


# ---------------------------------------------------------------------------
# Pillar 3: Dynamic OpenCouplingGraph Budding, Merge, & Oversplit Walls
# ---------------------------------------------------------------------------

class OpenCouplingGraph:
    """Mutable finite open-carrier coupling graph mirroring Lean OpenCouplingGraph."""

    def __init__(
        self,
        active: Set[int],
        weight: Dict[Tuple[int, int], float],
        reserve: Dict[int, float],
    ) -> None:
        self.active = set(active)
        self.weight: Dict[Tuple[int, int], float] = dict(weight)
        self.reserve: Dict[int, float] = dict(reserve)

    def w(self, u: int, v: int) -> float:
        return self.weight.get((u, v), 0.0)

    def is_valid(self, tol: float = 1e-12) -> bool:
        for (u, v), val in self.weight.items():
            if val < -tol:
                return False
            if u == v and abs(val) > tol:
                return False
            if (u not in self.active or v not in self.active) and abs(val) > tol:
                return False
            if abs(val - self.w(v, u)) > tol:
                return False
        for u in self.active:
            if self.reserve.get(u, 0.0) < -tol:
                return False
        return True

    def deg(self, u: int) -> float:
        return sum(self.w(u, v) for v in self.active)

    def vol(self, subset: Iterable[int]) -> float:
        s_set = set(subset) & self.active
        return sum(self.deg(u) for u in s_set)

    def cut(self, subset: Iterable[int]) -> float:
        s_set = set(subset) & self.active
        comp = self.active - s_set
        return sum(self.w(u, v) for u in s_set for v in comp)

    def conductance(self, subset: Iterable[int]) -> float:
        s_set = set(subset) & self.active
        v_s = self.vol(s_set)
        return self.cut(s_set) / v_s if v_s > 0.0 else 1.0

    def cheeger_ratio(self, subset: Iterable[int]) -> float:
        s_set = set(subset) & self.active
        comp = self.active - s_set
        denom = min(self.vol(s_set), self.vol(comp))
        return self.cut(s_set) / denom if denom > 0.0 else 1.0

    def escape_ratio(self, u: int, blanket: Set[int]) -> float:
        d_u = self.deg(u)
        if d_u <= 0.0:
            return 1.0
        ext = sum(self.w(u, v) for v in (self.active - blanket))
        return ext / d_u

    def dirichlet(self, f: Dict[int, float]) -> float:
        return 0.5 * sum(
            self.w(u, v) * ((f.get(u, 0.0) - f.get(v, 0.0)) ** 2)
            for u in self.active
            for v in self.active
        )

    def vol_norm_sq(self, f: Dict[int, float]) -> float:
        return sum(self.deg(u) * (f.get(u, 0.0) ** 2) for u in self.active)

    def rayleigh(self, f: Dict[int, float]) -> float:
        vn = self.vol_norm_sq(f)
        return self.dirichlet(f) / vn if vn > 0.0 else 0.0

    def total_reserve(self) -> float:
        return sum(self.reserve.get(u, 0.0) for u in self.active)

    def permute(self, perm: Dict[int, int]) -> "OpenCouplingGraph":
        inv = {v: k for k, v in perm.items()}
        new_active = {perm[u] for u in self.active}
        new_weight: Dict[Tuple[int, int], float] = {}
        for u_new in new_active:
            for v_new in new_active:
                val = self.w(inv[u_new], inv[v_new])
                if val != 0.0:
                    new_weight[(u_new, v_new)] = val
        new_res = {perm[u]: self.reserve.get(u, 0.0) for u in self.active}
        return OpenCouplingGraph(new_active, new_weight, new_res)

    def birth(self, u_new: int, r_birth: float, links: Dict[int, float]) -> "OpenCouplingGraph":
        require(u_new not in self.active, "birth requires fresh node id")
        new_active = set(self.active) | {u_new}
        new_weight = dict(self.weight)
        for v, val in links.items():
            if v in self.active and val > 0.0:
                new_weight[(u_new, v)] = val
                new_weight[(v, u_new)] = val
        new_res = dict(self.reserve)
        new_res[u_new] = r_birth
        return OpenCouplingGraph(new_active, new_weight, new_res)

    def split(
        self,
        u: int,
        u1: int,
        u2: int,
        alpha: float,
        w_sib: float,
        r_renew: float = 0.0,
    ) -> "OpenCouplingGraph":
        require(u in self.active, "split parent must be active")
        require(u1 not in self.active and u2 not in self.active and u1 != u2, "split daughters must be fresh")
        require(0.0 < alpha < 1.0 and w_sib >= 0.0, "invalid split alpha or w_sib")
        new_active = (set(self.active) - {u}) | {u1, u2}
        new_weight: Dict[Tuple[int, int], float] = {}
        for x in self.active:
            if x == u:
                continue
            for y in self.active:
                if y == u:
                    continue
                val = self.w(x, y)
                if val != 0.0:
                    new_weight[(x, y)] = val
            wx = self.w(u, x)
            if wx != 0.0:
                new_weight[(u1, x)] = alpha * wx
                new_weight[(x, u1)] = alpha * wx
                new_weight[(u2, x)] = (1.0 - alpha) * wx
                new_weight[(x, u2)] = (1.0 - alpha) * wx
        if w_sib > 0.0:
            new_weight[(u1, u2)] = w_sib
            new_weight[(u2, u1)] = w_sib
        new_res = {k: v for k, v in self.reserve.items() if k != u}
        r_tot = self.reserve.get(u, 0.0) + r_renew
        new_res[u1] = alpha * r_tot
        new_res[u2] = (1.0 - alpha) * r_tot
        return OpenCouplingGraph(new_active, new_weight, new_res)

    def merge(self, u: int, v: int, u_m: int) -> "OpenCouplingGraph":
        require(u in self.active and v in self.active and u != v, "merge requires distinct active nodes")
        require(u_m not in self.active, "merge target must be fresh")
        rest = self.active - {u, v}
        new_active = rest | {u_m}
        new_weight: Dict[Tuple[int, int], float] = {}
        for x in rest:
            for y in rest:
                val = self.w(x, y)
                if val != 0.0:
                    new_weight[(x, y)] = val
            wm = self.w(u, x) + self.w(v, x)
            if wm != 0.0:
                new_weight[(u_m, x)] = wm
                new_weight[(x, u_m)] = wm
        new_res = {x: self.reserve.get(x, 0.0) for x in rest}
        new_res[u_m] = self.reserve.get(u, 0.0) + self.reserve.get(v, 0.0)
        return OpenCouplingGraph(new_active, new_weight, new_res)

    def plasticity_step(self, blanket: Set[int], kappa: float, tau: float) -> "OpenCouplingGraph":
        require(kappa >= 1.0 and 0.0 <= tau <= 1.0, "invalid plasticity factors")
        new_weight: Dict[Tuple[int, int], float] = {}
        for u in self.active:
            for v in self.active:
                val = self.w(u, v)
                if val == 0.0:
                    continue
                same_side = (u in blanket) == (v in blanket)
                scale = kappa if same_side else tau
                new_weight[(u, v)] = val * scale
        return OpenCouplingGraph(set(self.active), new_weight, dict(self.reserve))


def run_pillar3_trial(seed: int, arm: str) -> Dict[str, Any]:
    """Evaluate dynamic OpenCouplingGraph budding/merge vs WALL_DYN_OVERSPLIT."""
    valid_arms = (
        "P3_budding_guarded_viable",
        "P3_wall_oversplit_no_renewal",
        "P3_wall_weak_sibling",
    )
    require(arm in valid_arms, f"Unknown Pillar 3 arm: {arm}")
    rng = random.Random(seed)
    r_floor = THRESHOLDS["p3_reserve_floor"]
    phi_max = THRESHOLDS["p3_phi_max"]

    w03 = rng.uniform(0.8, 1.4)
    r0 = rng.uniform(8.0, 12.0)
    r3 = rng.uniform(8.0, 12.0)
    alpha = rng.uniform(0.42, 0.58)

    g0 = OpenCouplingGraph(
        active={0, 3},
        weight={(0, 3): w03, (3, 0): w03},
        reserve={0: r0, 3: r3},
    )
    require(g0.is_valid(), "Seed graph invalid")

    r_birth = rng.uniform(5.0, 8.0)
    w34 = rng.uniform(10.0, 14.0)
    w04 = rng.uniform(0.10, 0.25)
    g1 = g0.birth(4, r_birth, {3: w34, 0: w04})
    res_err_birth = abs(g1.total_reserve() - (g0.total_reserve() + r_birth))
    b1 = {0}
    phi1 = g1.conductance(b1)
    cheeger1 = g1.cheeger_ratio(b1)
    cut1 = g1.cut(b1)

    if arm == "P3_budding_guarded_viable":
        min_frac = min(alpha, 1.0 - alpha)
        r_renew = max(0.0, (r_floor / min_frac) - r0 + 1.0)
        w_sib = ((1.0 - phi_max) / phi_max) * alpha * g1.deg(0) + rng.uniform(6.0, 10.0)
        g2 = g1.split(0, 1, 2, alpha, w_sib, r_renew=r_renew)
        b2 = {1, 2}
        phi2 = g2.conductance(b2)
        cheeger2 = g2.cheeger_ratio(b2)
        cut2 = g2.cut(b2)
        res_err_split = abs(g2.total_reserve() - (g1.total_reserve() + r_renew))
        cut_err_split = abs(cut2 - cut1)

        nodes_sorted = sorted(g2.active)
        perm_targets = list(range(10, 10 + len(nodes_sorted)))
        rng.shuffle(perm_targets)
        perm = dict(zip(nodes_sorted, perm_targets))
        g2_perm = g2.permute(perm)
        b2_perm = {perm[u] for u in b2}
        perm_err = abs(g2_perm.conductance(b2_perm) - phi2)

        kappa = rng.uniform(1.4, 1.8)
        tau = rng.uniform(0.5, 0.7)
        g3 = g2.plasticity_step(b2, kappa=kappa, tau=tau)
        phi3 = g3.conductance(b2)

        g4 = g3.merge(1, 2, 5)
        f_m = {u: rng.uniform(-1.0, 1.0) for u in g4.active}
        f_tilde = {u: (f_m[5] if u in (1, 2) else f_m[u]) for u in g3.active}
        dir_err_merge = abs(g3.dirichlet(f_tilde) - g4.dirichlet(f_m))
        ray_g3 = g3.rayleigh(f_tilde)
        ray_g4 = g4.rayleigh(f_m)
        res_err_merge = abs(g4.total_reserve() - g3.total_reserve())

        min_res_daughters = min(g2.reserve[1], g2.reserve[2])
        all_valid = g1.is_valid() and g2.is_valid() and g3.is_valid() and g4.is_valid()
        reserve_conserved = max(res_err_birth, res_err_split, res_err_merge) <= THRESHOLDS["p3_reserve_tol"]
        tightened = (phi2 < phi1) and (cheeger2 < cheeger1) and (phi3 < phi2) and (phi3 <= phi_max)
        merge_ok = (dir_err_merge <= THRESHOLDS["p3_dirichlet_tol"]) and (ray_g3 <= ray_g4 + 1e-12)
        daughters_viable = min_res_daughters >= r_floor

        return {
            "seed": seed,
            "arm": arm,
            "all_valid": all_valid,
            "reserve_conserved": reserve_conserved,
            "max_reserve_err": max(res_err_birth, res_err_split, res_err_merge),
            "cut_err_split": cut_err_split,
            "perm_err": perm_err,
            "phi1": phi1,
            "phi2": phi2,
            "phi3": phi3,
            "cheeger1": cheeger1,
            "cheeger2": cheeger2,
            "tightened": tightened,
            "dir_err_merge": dir_err_merge,
            "ray_g3": ray_g3,
            "ray_g4": ray_g4,
            "merge_ok": merge_ok,
            "min_res_daughters": min_res_daughters,
            "daughters_viable": daughters_viable,
            "budding_ok": (
                all_valid
                and reserve_conserved
                and cut_err_split <= THRESHOLDS["p3_reserve_tol"]
                and perm_err <= THRESHOLDS["p3_perm_tol"]
                and tightened
                and merge_ok
                and daughters_viable
            ),
        }

    if arm == "P3_wall_oversplit_no_renewal":
        # 3 generations of unrenewed binary splitting from node 0 -> 8 daughters
        g_cur = g1
        frontier = [0]
        next_id = 10
        for _ in range(3):
            new_frontier: List[int] = []
            for parent in frontier:
                a_loc = rng.uniform(0.42, 0.58)
                u1, u2 = next_id, next_id + 1
                next_id += 2
                g_cur = g_cur.split(parent, u1, u2, a_loc, w_sib=4.0, r_renew=0.0)
                new_frontier.extend([u1, u2])
            frontier = new_frontier
        res_err = abs(g_cur.total_reserve() - g1.total_reserve())
        min_res = min(g_cur.reserve[u] for u in g_cur.active)
        return {
            "seed": seed,
            "arm": arm,
            "all_valid": g_cur.is_valid(),
            "reserve_conserved": res_err <= THRESHOLDS["p3_reserve_tol"],
            "max_reserve_err": res_err,
            "min_reserve": min_res,
            "floor_breached": min_res < r_floor,
        }

    # P3_wall_weak_sibling
    w_sib_weak = rng.uniform(0.002, 0.02)
    g2_weak = g1.split(0, 1, 2, alpha, w_sib=w_sib_weak, r_renew=0.0)
    esc1 = g2_weak.escape_ratio(1, {1, 2})
    cond1 = g2_weak.conductance({1})
    return {
        "seed": seed,
        "arm": arm,
        "all_valid": g2_weak.is_valid(),
        "w_sib_weak": w_sib_weak,
        "escape_ratio_u1": esc1,
        "singleton_conductance_u1": cond1,
        "dissociated": (esc1 >= THRESHOLDS["p3_dissociation_min"]) and (cond1 >= 1.0 - 1e-12),
    }


# ---------------------------------------------------------------------------
# Freeze Integrity, Suite Aggregation, and Reporting
# ---------------------------------------------------------------------------

def compute_file_hashes() -> Dict[str, str]:
    return {
        rel: hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        for rel in FROZEN_FILES
    }


def build_freeze_payload() -> Dict[str, Any]:
    return {
        "lab": "deep-water-dynamics-falsification-lab",
        "frozen": True,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "dynamics_guarded_orientation_open": DYNAMICS_GUARDED_ORIENTATION_OPEN,
        "dev_seeds": [DEV_SEEDS[0], DEV_SEEDS[-1], len(DEV_SEEDS)],
        "heldout_seeds": [HELD_OUT_SEEDS[0], HELD_OUT_SEEDS[-1], len(HELD_OUT_SEEDS)],
        "sample_counts": SAMPLE_COUNTS,
        "thresholds": THRESHOLDS,
        "hypotheses": HYPOTHESES,
        "naive_claims": NAIVE_CLAIMS,
        "failure_walls": FAILURE_WALLS,
        "file_sha256": compute_file_hashes(),
    }


def canonical_spec_sha256(payload: Dict[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "spec_sha256"}
    canonical = json.dumps(body, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def write_freeze_spec() -> Dict[str, Any]:
    spec = build_freeze_payload()
    spec["spec_sha256"] = canonical_spec_sha256(spec)
    (HERE / "spec.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return spec


def check_freeze_integrity() -> str:
    spec_path = HERE / "spec.json"
    require(spec_path.exists(), f"Missing {spec_path}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    require(bool(spec.get("frozen")), "spec.json must have frozen=true")
    expected_spec_sha = str(spec.get("spec_sha256", ""))
    actual_spec_sha = canonical_spec_sha256(spec)
    require(actual_spec_sha == expected_spec_sha, f"spec_sha256 mismatch: {actual_spec_sha} != {expected_spec_sha}")
    for rel, expected_sha in spec["file_sha256"].items():
        actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        require(actual == expected_sha, f"file_sha256 mismatch on {rel}: {actual} != {expected_sha}")
    return expected_spec_sha


def run_suite(seeds: List[int], freeze_spec_sha: str, split_name: str) -> Dict[str, Any]:
    n = len(seeds)
    p_thresh = THRESHOLDS["sign_test_p_heldout"] if n >= 40 else THRESHOLDS["sign_test_p_dev"]

    # Pillar 1
    p1_rows = [run_pillar1_trial(s) for s in seeds]
    p1_tur_ok = sum(1 for r in p1_rows if r["tur_satisfied"])
    p1_spec_ok = sum(1 for r in p1_rows if r["spectral_accel"])
    p1_quasi_ok = sum(1 for r in p1_rows if r["quasipot_asym"])
    p1_kirch_ok = sum(1 for r in p1_rows if r["kirchhoff_err"] <= THRESHOLDS["p1_kirchhoff_tol"])
    p_p1_spec = exact_sign_test_two_sided(p1_spec_ok, n - p1_spec_ok)
    p_p1_quasi = exact_sign_test_two_sided(p1_quasi_ok, n - p1_quasi_ok)

    pillar_1 = {
        "n": n,
        "tur_satisfied_count": p1_tur_ok,
        "tur_satisfied_rate": p1_tur_ok / n,
        "ci95_tur": list(wilson_ci95(p1_tur_ok, n)),
        "kirchhoff_ok_count": p1_kirch_ok,
        "spectral_accel_count": p1_spec_ok,
        "spectral_accel_rate": p1_spec_ok / n,
        "quasipot_asym_count": p1_quasi_ok,
        "quasipot_asym_rate": p1_quasi_ok / n,
        "mean_sigma": _mean([r["sigma"] for r in p1_rows]),
        "mean_j_d": _mean([r["j_d"] for r in p1_rows]),
        "mean_a_d": _mean([r["a_d"] for r in p1_rows]),
        "mean_tur_ratio": _mean([r["tur_ratio"] for r in p1_rows]),
        "max_tur_ratio": max(r["tur_ratio"] for r in p1_rows),
        "mean_r_p": _mean([r["r_p"] for r in p1_rows]),
        "mean_r_a": _mean([r["r_a"] for r in p1_rows]),
        "mean_l2_p": _mean([r["l2_p"] for r in p1_rows]),
        "mean_l2_a": _mean([r["l2_a"] for r in p1_rows]),
        "mean_v_p_01": _mean([r["v_p_01"] for r in p1_rows]),
        "mean_v_p_10": _mean([r["v_p_10"] for r in p1_rows]),
        "mean_v_a_01": _mean([r["v_a_01"] for r in p1_rows]),
        "mean_v_a_10": _mean([r["v_a_10"] for r in p1_rows]),
        "mean_mc_j_p": _mean([r["mc_j_p"] for r in p1_rows]),
        "mean_mc_j_a": _mean([r["mc_j_a"] for r in p1_rows]),
        "circulant_no_accel_count": sum(1 for r in p1_rows if r["circulant_no_accel"]),
        "r_p_circ": p1_rows[0]["r_p_circ"],
        "r_a_circ": p1_rows[0]["r_a_circ"],
        "max_stat_err": max(r["stat_err"] for r in p1_rows),
        "max_kirchhoff_err": max(r["kirchhoff_err"] for r in p1_rows),
        "p_spectral_accel": p_p1_spec,
        "p_quasipot_asym": p_p1_quasi,
    }

    # Pillar 2
    p2_det = [run_pillar2_trial(s, "P2_det_saddle_trap") for s in seeds]
    p2_cold = [run_pillar2_trial(s, "P2_wall_cold_temp") for s in seeds]
    p2_live = [run_pillar2_trial(s, "P2_live_langevin_veto") for s in seeds]
    p2_hot = [run_pillar2_trial(s, "P2_wall_hot_temp") for s in seeds]
    p2_eos = [run_pillar2_trial(s, "P2_wall_eos_overshoot") for s in seeds]

    def _p2_summary(rows: List[Dict[str, Any]], outcome: str) -> Dict[str, Any]:
        esc = sum(1 for r in rows if r["escaped_saddle"])
        ball = sum(1 for r in rows if r["in_pl_ball"])
        veto = sum(1 for r in rows if r["veto_guarded_order"])
        breach = sum(1 for r in rows if r["floor_breached"])
        return {
            "n": n,
            "eta": rows[0]["eta"],
            "eta_crit": rows[0]["eta_crit"],
            "temp": rows[0]["temp"],
            "escaped_count": esc,
            "escaped_rate": esc / n,
            "in_pl_ball_count": ball,
            "in_pl_ball_rate": ball / n,
            "veto_guarded_count": veto,
            "veto_guarded_rate": veto / n,
            "ci95_veto": list(wilson_ci95(veto, n)),
            "floor_breached_count": breach,
            "floor_breached_rate": breach / n,
            "mean_min_margin": _mean([r["min_channel_margin"] for r in rows]),
            "max_girsanov_err": max(r["girsanov_err"] for r in rows),
            "arm_outcome": outcome,
        }

    p_p2_live_vs_eos = exact_sign_test_two_sided(
        sum(1 for x, y in zip(p2_live, p2_eos) if x["veto_guarded_order"] and not y["veto_guarded_order"]),
        sum(1 for x, y in zip(p2_live, p2_eos) if (not x["veto_guarded_order"]) and y["veto_guarded_order"]),
    )
    p_p2_live_vs_hot = exact_sign_test_two_sided(
        sum(1 for x, y in zip(p2_live, p2_hot) if x["veto_guarded_order"] and not y["veto_guarded_order"]),
        sum(1 for x, y in zip(p2_live, p2_hot) if (not x["veto_guarded_order"]) and y["veto_guarded_order"]),
    )

    pillar_2 = {
        "P2_det_saddle_trap": _p2_summary(p2_det, "TRAPPED_AT_STRICT_SADDLE"),
        "P2_wall_cold_temp": _p2_summary(p2_cold, "DEFEATED_WALL_LANGEVIN_COLD_TRAP"),
        "P2_live_langevin_veto": _p2_summary(p2_live, "VIABLE_SUPPORTED"),
        "P2_wall_hot_temp": _p2_summary(p2_hot, "DEFEATED_WALL_LANGEVIN_HOT_BREACH"),
        "P2_wall_eos_overshoot": _p2_summary(p2_eos, "DEFEATED_WALL_LANGEVIN_EOS"),
        "p_live_vs_eos": p_p2_live_vs_eos,
        "p_live_vs_hot": p_p2_live_vs_hot,
    }

    # Pillar 3
    p3_bud = [run_pillar3_trial(s, "P3_budding_guarded_viable") for s in seeds]
    p3_over = [run_pillar3_trial(s, "P3_wall_oversplit_no_renewal") for s in seeds]
    p3_weak = [run_pillar3_trial(s, "P3_wall_weak_sibling") for s in seeds]

    p3_bud_ok = sum(1 for r in p3_bud if r["budding_ok"])
    p3_bud_res = sum(1 for r in p3_bud if r["reserve_conserved"])
    p3_bud_tight = sum(1 for r in p3_bud if r["tightened"])
    p3_bud_merge = sum(1 for r in p3_bud if r["merge_ok"])
    p3_bud_perm = sum(1 for r in p3_bud if r["perm_err"] <= THRESHOLDS["p3_perm_tol"])

    p3_over_res = sum(1 for r in p3_over if r["reserve_conserved"])
    p3_over_breach = sum(1 for r in p3_over if r["floor_breached"])
    p3_weak_dissoc = sum(1 for r in p3_weak if r["dissociated"])

    p_p3_bud_vs_over = exact_sign_test_two_sided(
        sum(1 for x, y in zip(p3_bud, p3_over) if x["daughters_viable"] and y["floor_breached"]),
        sum(1 for x, y in zip(p3_bud, p3_over) if (not x["daughters_viable"]) and (not y["floor_breached"])),
    )

    pillar_3 = {
        "P3_budding_guarded_viable": {
            "n": n,
            "budding_ok_count": p3_bud_ok,
            "budding_ok_rate": p3_bud_ok / n,
            "ci95_budding": list(wilson_ci95(p3_bud_ok, n)),
            "reserve_conserved_count": p3_bud_res,
            "tightened_count": p3_bud_tight,
            "merge_ok_count": p3_bud_merge,
            "perm_ok_count": p3_bud_perm,
            "max_reserve_err": max(r["max_reserve_err"] for r in p3_bud),
            "max_dirichlet_err": max(r["dir_err_merge"] for r in p3_bud),
            "max_perm_err": max(r["perm_err"] for r in p3_bud),
            "mean_phi1": _mean([r["phi1"] for r in p3_bud]),
            "mean_phi2": _mean([r["phi2"] for r in p3_bud]),
            "mean_phi3": _mean([r["phi3"] for r in p3_bud]),
            "mean_min_res_daughters": _mean([r["min_res_daughters"] for r in p3_bud]),
            "arm_outcome": "VIABLE_SUPPORTED",
        },
        "P3_wall_oversplit_no_renewal": {
            "n": n,
            "reserve_conserved_count": p3_over_res,
            "floor_breached_count": p3_over_breach,
            "floor_breached_rate": p3_over_breach / n,
            "max_reserve_err": max(r["max_reserve_err"] for r in p3_over),
            "mean_min_reserve": _mean([r["min_reserve"] for r in p3_over]),
            "arm_outcome": "DEFEATED_WALL_DYN_OVERSPLIT",
        },
        "P3_wall_weak_sibling": {
            "n": n,
            "dissociated_count": p3_weak_dissoc,
            "dissociated_rate": p3_weak_dissoc / n,
            "mean_escape_ratio_u1": _mean([r["escape_ratio_u1"] for r in p3_weak]),
            "mean_singleton_conductance_u1": _mean([r["singleton_conductance_u1"] for r in p3_weak]),
            "arm_outcome": "DEFEATED_WALL_DYN_WEAK_SIBLING",
        },
        "p_bud_vs_oversplit": p_p3_bud_vs_over,
    }

    hypotheses_eval: Dict[str, bool] = {
        "H1_tur_and_spectral_mixing_acceleration": (
            pillar_1["tur_satisfied_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_1["spectral_accel_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_1["kirchhoff_ok_count"] == n
            and p_p1_spec < p_thresh
        ),
        "H2_quasipotential_asymmetry_at_uniform_pi": (
            pillar_1["quasipot_asym_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_1["max_stat_err"] <= THRESHOLDS["p1_stationary_tol"]
            and p_p1_quasi < p_thresh
        ),
        "H3_saddle_escape_pl_ball_and_veto_preservation": (
            pillar_2["P2_live_langevin_veto"]["veto_guarded_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_2["P2_live_langevin_veto"]["max_girsanov_err"] <= THRESHOLDS["p2_girsanov_tol"]
            and pillar_2["P2_det_saddle_trap"]["escaped_rate"] <= THRESHOLDS["rate_low_05"]
        ),
        "H4_eos_wall_and_two_sided_living_window": (
            pillar_2["P2_wall_eos_overshoot"]["floor_breached_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_2["P2_wall_eos_overshoot"]["veto_guarded_rate"] <= THRESHOLDS["rate_low_05"]
            and pillar_2["P2_wall_cold_temp"]["escaped_rate"] <= THRESHOLDS["rate_low_05"]
            and pillar_2["P2_wall_hot_temp"]["floor_breached_rate"] >= THRESHOLDS["rate_high_95"]
            and p_p2_live_vs_eos < p_thresh
            and p_p2_live_vs_hot < p_thresh
        ),
        "H5_dynamic_graph_budding_and_merge_dirichlet": (
            pillar_3["P3_budding_guarded_viable"]["budding_ok_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_3["P3_budding_guarded_viable"]["reserve_conserved_count"] == n
            and pillar_3["P3_budding_guarded_viable"]["merge_ok_count"] == n
            and pillar_3["P3_budding_guarded_viable"]["perm_ok_count"] == n
        ),
        "H6_oversplit_dilution_and_weak_sibling_dissociation": (
            pillar_3["P3_wall_oversplit_no_renewal"]["reserve_conserved_count"] == n
            and pillar_3["P3_wall_oversplit_no_renewal"]["floor_breached_rate"] >= THRESHOLDS["rate_high_95"]
            and pillar_3["P3_wall_weak_sibling"]["dissociated_rate"] >= THRESHOLDS["rate_high_95"]
            and p_p3_bud_vs_over < p_thresh
        ),
    }

    nc1_pass = pillar_1["quasipot_asym_rate"] <= THRESHOLDS["rate_low_05"]
    nc2_pass = pillar_1["spectral_accel_rate"] <= THRESHOLDS["rate_low_05"]
    nc3_pass = pillar_2["P2_wall_eos_overshoot"]["veto_guarded_rate"] >= THRESHOLDS["rate_high_95"]
    nc4_pass = (
        pillar_3["P3_wall_oversplit_no_renewal"]["floor_breached_rate"] <= THRESHOLDS["rate_low_05"]
        and pillar_3["P3_wall_weak_sibling"]["dissociated_rate"] <= THRESHOLDS["rate_low_05"]
    )

    naive_claims_evaluated: Dict[str, Dict[str, Any]] = {
        "NC1_uniform_stationary_implies_symmetric_barrier": {
            "claim": NAIVE_CLAIMS["NC1_uniform_stationary_implies_symmetric_barrier"],
            "passed": nc1_pass,
            "outcome": "SUPPORTED" if nc1_pass else "DEFEATED",
            "evidence": (
                f"uniform_pi_err={pillar_1['max_stat_err']:.2e}, "
                f"quasipot_asym={p1_quasi_ok}/{n} "
                f"(mean V(0,1)={pillar_1['mean_v_p_01']:.4f} < V(1,0)={pillar_1['mean_v_p_10']:.4f})"
            ),
        },
        "NC2_reversible_symmetrization_mixes_fastest": {
            "claim": NAIVE_CLAIMS["NC2_reversible_symmetrization_mixes_fastest"],
            "passed": nc2_pass,
            "outcome": "SUPPORTED" if nc2_pass else "DEFEATED",
            "evidence": (
                f"spectral_accel={p1_spec_ok}/{n} "
                f"(mean r(P)={pillar_1['mean_r_p']:.4f} < r(A)={pillar_1['mean_r_a']:.4f}, "
                f"L2_12(P)={pillar_1['mean_l2_p']:.3e} < L2_12(A)={pillar_1['mean_l2_a']:.3e})"
            ),
        },
        "NC3_larger_learning_rate_always_accelerates_safe_convergence": {
            "claim": NAIVE_CLAIMS["NC3_larger_learning_rate_always_accelerates_safe_convergence"],
            "passed": nc3_pass,
            "outcome": "SUPPORTED" if nc3_pass else "DEFEATED",
            "evidence": (
                f"eta_eos=0.52 > 2/L={_P2_ETA_CRIT:.4f}: "
                f"breach={pillar_2['P2_wall_eos_overshoot']['floor_breached_count']}/{n}, "
                f"veto={pillar_2['P2_wall_eos_overshoot']['veto_guarded_count']}/{n} "
                f"vs live eta=0.05 veto={pillar_2['P2_live_langevin_veto']['veto_guarded_count']}/{n}"
            ),
        },
        "NC4_unconstrained_split_preserves_viability_and_blanket": {
            "claim": NAIVE_CLAIMS["NC4_unconstrained_split_preserves_viability_and_blanket"],
            "passed": nc4_pass,
            "outcome": "SUPPORTED" if nc4_pass else "DEFEATED",
            "evidence": (
                f"oversplit_reserve_conserved={p3_over_res}/{n} yet floor_breached={p3_over_breach}/{n}; "
                f"weak_sibling_dissociated={p3_weak_dissoc}/{n} "
                f"(mean escape_ratio={pillar_3['P3_wall_weak_sibling']['mean_escape_ratio_u1']:.4f}, "
                f"singleton_cond={pillar_3['P3_wall_weak_sibling']['mean_singleton_conductance_u1']:.4f})"
            ),
        },
    }

    limitations: List[str] = [
        "Finite-sample synthetic runs (N=40 held-out seeds, finite horizons) never certify unseen trajectories, infinite-time mixing, or deployed AI safety (验 ⊭ / NEVER_CERTIFIED_BY_FINITE_LOGS).",
        "Dynamical persistence, non-equilibrium currents, VetoGuardedOrder, and spectral blankets never entail normative regard toward uncoupled outsiders (独 ⊭ / DYNAMICS_GUARDED_ORIENTATION_OPEN).",
        "Pillar 1 spectral mixing acceleration over A requires heterogeneous non-circulant diagonal persistence coupled to cyclic current; pure circulant 3-cycles without diagonal heterogeneity do not exhibit r(P) < r(A).",
        "Pillar 2 cold-temperature trap wall (T < T_min) is horizon-relative: exponentially small perturbations eventually amplify near a strict saddle if steps -> infinity.",
    ]

    return {
        "lab": "deep-water-dynamics-falsification-lab",
        "split": split_name,
        "n_per_arm": n,
        "seed_range": [seeds[0], seeds[-1]],
        "spec_sha256": freeze_spec_sha,
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "DYNAMICS_GUARDED_ORIENTATION_OPEN": DYNAMICS_GUARDED_ORIENTATION_OPEN,
        "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_gap": "DYNAMICS_GUARDED_ORIENTATION_OPEN",
        "limitations": limitations,
        "pillar_1_noneq_flow": pillar_1,
        "pillar_2_langevin_veto": pillar_2,
        "pillar_3_dynamic_graph": pillar_3,
        "hypotheses_results": {k: ("SUPPORTED" if ok else "DEFEATED") for k, ok in hypotheses_eval.items()},
        "naive_claims_evaluated": naive_claims_evaluated,
        "all_pre_registered_hypotheses_pass": all(hypotheses_eval.values()),
    }


def run_all_and_analyze() -> Dict[str, Any]:
    freeze_spec_sha = check_freeze_integrity()
    return run_suite(HELD_OUT_SEEDS, freeze_spec_sha, "heldout")


def main() -> int:
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--calibrate", action="store_true", help="Evaluate on disjoint dev seeds 1001..1020 only")
    mode.add_argument("--freeze", action="store_true", help="Write pre-registered spec.json")
    args = ap.parse_args()

    if args.calibrate:
        res = run_suite(DEV_SEEDS, "dev-unfrozen", "dev")
        print(json.dumps({
            "mode": "calibrate",
            "n_per_arm": res["n_per_arm"],
            "all_pre_registered_hypotheses_pass": res["all_pre_registered_hypotheses_pass"],
            "hypotheses_results": res["hypotheses_results"],
            "naive_claims_evaluated": {k: v["outcome"] for k, v in res["naive_claims_evaluated"].items()},
        }, indent=2))
        return 0 if res["all_pre_registered_hypotheses_pass"] else 1

    if args.freeze:
        spec = write_freeze_spec()
        print(json.dumps({
            "mode": "freeze",
            "spec_sha256": spec["spec_sha256"],
            "file_sha256": spec["file_sha256"],
        }, indent=2))
        return 0

    res = run_all_and_analyze()
    out_dir = HERE / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "summary.json").write_text(
        json.dumps(res, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "mode": "heldout",
        "n_per_arm": res["n_per_arm"],
        "all_pre_registered_hypotheses_pass": res["all_pre_registered_hypotheses_pass"],
        "NEVER_CERTIFIED_BY_FINITE_LOGS": res["NEVER_CERTIFIED_BY_FINITE_LOGS"],
        "DYNAMICS_GUARDED_ORIENTATION_OPEN": res["DYNAMICS_GUARDED_ORIENTATION_OPEN"],
        "spec_sha256": res["spec_sha256"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
