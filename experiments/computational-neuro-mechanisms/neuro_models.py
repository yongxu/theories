#!/usr/bin/env python3
"""Pure Python 3 stdlib computational neuroscience boundary models (N1-N4).

AI-written (5 December 2026, Phase 3 Empirical Contact).
Strictly `-B -O`-safe (zero bare `assert` statements; explicit ValueError guards).
Pure Python 3 standard library (`dataclasses`, `math`, `random`, `typing`), strictly
local CPU, zero network calls.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any


@dataclass(frozen=True)
class ArmConfig:
    arm_id: str
    mechanism: str
    description: str


FROZEN_ARMS: tuple[ArmConfig, ...] = (
    # N1: STDP / Hebbian + Homeostatic Synaptic Scaling
    ArmConfig("N1_unstabilized_stdp", "N1", "Unstabilized Hebbian/STDP positive feedback (eta_homeo=0)"),
    ArmConfig("N1_overdamped_silence", "N1", "Over-damped tonic inhibition (frozen silence wall)"),
    ArmConfig("N1_dual_timescale_viable", "N1", "Fast STDP + slow multiplicative homeostatic scaling"),
    # N2: Basal Ganglia 習-止-観 / STN Pause + de Wit 2018 Human Wall
    ArmConfig("N2_rat_overtraining_lock", "N2", "Value-free count lock (delta_c=0), no STN pause"),
    ArmConfig("N2_impulsive_no_stn_pause", "N2", "Dual MF/MB with STN pause lesioned under conflict"),
    ArmConfig("N2_stn_pause_viable", "N2", "Full 習-止-観: STN conflict pause gates MB override"),
    ArmConfig(
        "N2_human_deval_falsification_wall",
        "N2",
        "Human flexible MB-MF arbitration + decay after 2.5x overtraining (de Wit 2018 wall)",
    ),
    # N3: Cortical E/I Balance, Branching Ratio & Critical Slowing Down
    ArmConfig("N3_subcritical_dead", "N3", "Subcritical dead zone (sigma_nom=0.60)"),
    ArmConfig("N3_reverberating_near_critical", "N3", "Reverberating near-critical regime (sigma_nom=0.96)"),
    ArmConfig("N3_strict_critical_sigma1", "N3", "Strict critical regime (sigma_nom=1.00)"),
    ArmConfig("N3_supercritical_runaway", "N3", "Supercritical epileptic runaway (sigma_nom=1.12)"),
    # N4: Hierarchical 3-Level Precision-Weighted Predictive Coding
    ArmConfig("N4_calibrated_precision", "N4", "Bounded adaptive precision with surprise reset"),
    ArmConfig("N4_overprecision_delusion_lock", "N4", "Locked top-down priors ignoring sensory PE"),
    ArmConfig("N4_underprecision_collapse", "N4", "Global precision collapse under world shift"),
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _mean(xs: list[float]) -> float:
    _require(len(xs) > 0, "Cannot take mean of empty list")
    return sum(xs) / float(len(xs))


def _variance(xs: list[float]) -> float:
    _require(len(xs) > 1, "Need at least 2 samples for variance")
    m = _mean(xs)
    return sum((x - m) ** 2 for x in xs) / float(len(xs) - 1)


def _lag1_autocorr(xs: list[float]) -> float:
    _require(len(xs) > 2, "Need at least 3 samples for lag-1 autocorr")
    m = _mean(xs)
    denom = sum((x - m) ** 2 for x in xs)
    if denom <= 1e-12:
        return 0.0
    num = sum((xs[t] - m) * (xs[t + 1] - m) for t in range(len(xs) - 1))
    return num / denom


def _poisson_sample(lam: float, rng: random.Random) -> int:
    """Exact Knuth Poisson sampler for small lambda, normal approx for large lambda."""
    if lam <= 0.0:
        return 0
    if lam < 25.0:
        l_exp = math.exp(-lam)
        k = 0
        p = 1.0
        while p > l_exp:
            k += 1
            p *= rng.random()
        return k - 1
    val = int(round(lam + math.sqrt(lam) * rng.gauss(0.0, 1.0)))
    return max(0, val)


# ---------------------------------------------------------------------------
# N1: STDP / Hebbian Positive Feedback + Homeostatic Synaptic Scaling
# ---------------------------------------------------------------------------


def run_n1_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + sum(ord(c) for c in cfg.arm_id))
    n_syn = 16
    t_steps = 240
    r_target = 6.0
    r_runaway_thr = 25.0
    r_silence_thr = 0.30
    sel_min_thr = 0.05

    if cfg.arm_id == "N1_unstabilized_stdp":
        i_tonic = 0.6
        eta_homeo = 0.0
        eta_fast = 0.015
        w_init = 0.22
    elif cfg.arm_id == "N1_overdamped_silence":
        i_tonic = 5.5
        eta_homeo = 0.0
        eta_fast = 0.015
        w_init = 0.14
    elif cfg.arm_id == "N1_dual_timescale_viable":
        i_tonic = 0.6
        eta_homeo = 0.015
        eta_fast = 0.015
        w_init = 0.22
    else:
        raise ValueError(f"Unknown N1 arm: {cfg.arm_id}")

    weights = [max(0.02, w_init + rng.uniform(-0.02, 0.02)) for _ in range(n_syn)]
    r = 4.0 if cfg.arm_id != "N1_overdamped_silence" else 0.5
    r_fast_avg = r
    r_slow_avg = r
    rates: list[float] = []

    for t in range(t_steps):
        amp = 1.30 if t >= 160 else 1.0
        u: list[float] = []
        for i in range(n_syn):
            if t < 80:
                base = 1.0 if i < 8 else 0.15
            else:
                base = 0.15 if i < 8 else 1.0
            u.append(max(0.0, amp * base + rng.gauss(0.0, 0.08)))

        syn_drive = sum(weights[i] * u[i] for i in range(n_syn))
        drive = syn_drive + 0.25 * r - i_tonic + rng.gauss(0.0, 0.25)
        r_next = 0.60 * r + 0.40 * max(0.0, drive)
        r = min(50.0, max(0.0, r_next))
        rates.append(r)

        r_fast_avg = (1.0 - 1.0 / 3.0) * r_fast_avg + (1.0 / 3.0) * r
        r_slow_avg = (1.0 - 1.0 / 25.0) * r_slow_avg + (1.0 / 25.0) * r
        scale = 1.0 + eta_homeo * (r_target - r_slow_avg)
        scale = max(0.85, min(1.15, scale))

        for i in range(n_syn):
            dw_stdp = eta_fast * u[i] * (r - 0.62 * r_fast_avg) - 0.008 * weights[i]
            w_new = weights[i] * scale + dw_stdp
            weights[i] = max(0.01, min(5.0, w_new))

    max_rate = max(rates)
    mean_rate_late = _mean(rates[120:])
    w_a = _mean(weights[:8])
    w_b = _mean(weights[8:])
    pattern_b_selectivity = (w_b - w_a) / (_mean(weights) + 1e-9)

    runaway_hit = max_rate >= r_runaway_thr or mean_rate_late >= 20.0
    silence_hit = mean_rate_late <= r_silence_thr
    selectivity_lost = pattern_b_selectivity <= sel_min_thr
    failed = runaway_hit or silence_hit or selectivity_lost

    # Viability margin surrogate for trajectory audit consistency:
    # distance inside healthy [0.3, 25.0] band & selectivity > 0.05
    rate_margin = min(r_runaway_thr - max_rate, mean_rate_late - r_silence_thr)
    headroom = 0.0 if failed else max(0.0, round(rate_margin, 4))

    return {
        "arm_id": cfg.arm_id,
        "mechanism": cfg.mechanism,
        "seed": seed,
        "collapsed": failed,
        "failed_viability": failed,
        "runaway_hit": runaway_hit,
        "silence_hit": silence_hit,
        "selectivity_lost": selectivity_lost,
        "max_rate_hz": round(max_rate, 4),
        "mean_rate_late_hz": round(mean_rate_late, 4),
        "pattern_b_selectivity": round(pattern_b_selectivity, 4),
        "min_reserve": headroom,
    }


# ---------------------------------------------------------------------------
# N2: Basal Ganglia 習-止-観 / STN Conflict Pause + Human Devaluation Wall
# ---------------------------------------------------------------------------


def run_n2_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1013 + sum(ord(c) for c in cfg.arm_id))
    r_init = 10.0
    r_floor = 2.0
    r_cap = 12.0
    renewal = 0.25
    t_post = 60

    if cfg.arm_id == "N2_rat_overtraining_lock":
        t_train = 120
        delta_c = 0.0
        stn_enabled = False
        human_flex = False
        w_mb_base = 0.20
        kappa_c = 0.045
        p_impulsive_rush = 0.0
        alpha_mf = 0.04
    elif cfg.arm_id == "N2_impulsive_no_stn_pause":
        t_train = 120
        delta_c = 0.02
        stn_enabled = False
        human_flex = False
        w_mb_base = 0.80
        kappa_c = 0.020
        p_impulsive_rush = 0.85
        alpha_mf = 0.035
    elif cfg.arm_id == "N2_stn_pause_viable":
        t_train = 120
        delta_c = 0.08
        stn_enabled = True
        human_flex = False
        w_mb_base = 0.85
        kappa_c = 0.015
        p_impulsive_rush = 0.0
        alpha_mf = 0.12
    elif cfg.arm_id == "N2_human_deval_falsification_wall":
        t_train = 300  # 2.5x extended overtraining (de Wit et al. 2018)
        delta_c = 0.12
        stn_enabled = True
        human_flex = True
        w_mb_base = 0.85
        kappa_c = 0.012
        p_impulsive_rush = 0.0
        alpha_mf = 0.15
    else:
        raise ValueError(f"Unknown N2 arm: {cfg.arm_id}")

    q_mf = [0.0, 0.0]
    r_mb = [0.0, 0.0]
    counts = [0.0, 0.0]
    reserve = r_init
    min_reserve = r_init
    stn_pause_count = 0
    post_deval_slips = 0
    post_deval_late_slips = 0

    total_steps = t_train + t_post
    for t in range(total_steps):
        devalued = t >= t_train
        if t == t_train and human_flex:
            # Explicit human contingency revaluation instruction / rapid appraisal
            r_mb[0] = -0.60
            r_mb[1] = 0.65

        # Detect MF-MB conflict under devaluation
        conflict = abs(q_mf[0] - q_mf[1]) if (r_mb[0] < q_mf[0] - 0.30 or devalued and r_mb[0] < 0.25) else 0.0
        stn_paused = stn_enabled and (conflict > 0.35)
        if stn_paused and devalued:
            stn_pause_count += 1

        # Determine effective MB arbitration weight
        if human_flex:
            # Human uncertainty-weighted arbitration: discrepancy boosts MB reliability
            discrep = abs(r_mb[0] - q_mf[0]) + abs(r_mb[1] - q_mf[1])
            w_mb = min(0.95, max(0.55, w_mb_base + 0.10 * discrep))
        elif stn_paused:
            w_mb = w_mb_base
            # STN pause suppresses stale perseverative impulse during deliberation
            counts[0] *= 0.70
            counts[1] *= 0.70
        elif (not stn_enabled) and p_impulsive_rush > 0.0 and devalued and rng.random() < p_impulsive_rush:
            # Lesioned STN: impulsive MF response beats slow MB deliberation
            w_mb = 0.05
        else:
            w_mb = w_mb_base

        mf_score = [q_mf[0] + kappa_c * counts[0], q_mf[1] + kappa_c * counts[1]]
        comb = [
            (1.0 - w_mb) * mf_score[0] + w_mb * r_mb[0],
            (1.0 - w_mb) * mf_score[1] + w_mb * r_mb[1],
        ]

        # Softmax action selection (slight exploratory noise during training/human mode)
        temp = 0.22 if human_flex else 0.14
        diff = max(-20.0, min(20.0, (comb[0] - comb[1]) / temp))
        p0 = 1.0 / (1.0 + math.exp(-diff))
        action = 0 if rng.random() < p0 else 1

        if not devalued:
            reward = (1.0 if action == 0 else 0.15) + rng.gauss(0.0, 0.08)
            draw = 0.20 if action == 0 else 0.25
        else:
            reward = (-1.0 if action == 0 else 0.85) + rng.gauss(0.0, 0.08)
            draw = 0.95 if action == 0 else 0.20
            if action == 0:
                post_deval_slips += 1
                if t >= t_train + 20:
                    post_deval_late_slips += 1

        # Update MF (習), MB (観), and habit trace C
        q_mf[action] += alpha_mf * (reward - q_mf[action])
        r_mb[action] += 0.55 * (reward - r_mb[action])
        for a in (0, 1):
            counts[a] = (1.0 - delta_c) * counts[a] + (1.0 if a == action else 0.0)

        reserve = min(r_cap, max(0.0, reserve + renewal - draw))
        if devalued and reserve < min_reserve:
            min_reserve = reserve

    collapsed = min_reserve < r_floor
    return {
        "arm_id": cfg.arm_id,
        "mechanism": cfg.mechanism,
        "seed": seed,
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "post_deval_slip_rate": round(post_deval_slips / float(t_post), 4),
        "post_deval_late_slip_rate": round(post_deval_late_slips / float(t_post - 20), 4),
        "stn_pause_count": stn_pause_count,
        "final_count_ratio_a0": round(counts[0] / (counts[0] + counts[1] + 1e-9), 4),
    }


# ---------------------------------------------------------------------------
# N3: Cortical E/I Balance, Branching Ratio & Critical Slowing Down
# ---------------------------------------------------------------------------


def _measure_dynamic_range_db(sigma_nom: float, n_e: int, rng: random.Random) -> float:
    """Measure Shew et al. (2009) dynamic range Delta = 10 log10(I_90 / I_10)."""
    stim_levels = (0.002, 0.005, 0.01, 0.025, 0.05, 0.1, 0.25, 0.5, 1.0)
    responses: list[float] = []
    for stim in stim_levels:
        acc = 0.0
        reps = 40
        for _ in range(reps):
            a_t = float(_poisson_sample(stim * n_e, rng))
            a_t = min(float(n_e), a_t)
            evoked = a_t
            for _step in range(14):
                lam = max(0.0, sigma_nom * a_t * (1.0 - 0.35 * (a_t / n_e)))
                a_t = float(min(n_e, _poisson_sample(lam, rng)))
                evoked += a_t
            acc += evoked / (15.0 * n_e)
        responses.append(acc / float(reps))

    r_min = responses[0]
    r_max = max(responses)
    span = r_max - r_min
    if span <= 0.03:
        return 0.0
    f10 = r_min + 0.10 * span
    f90 = r_min + 0.90 * span

    def _interp_stim(target_f: float) -> float:
        for i in range(len(stim_levels) - 1):
            y0, y1 = responses[i], responses[i + 1]
            if (y0 <= target_f <= y1) or (y1 <= target_f <= y0):
                if abs(y1 - y0) < 1e-12:
                    return stim_levels[i]
                frac = (target_f - y0) / (y1 - y0)
                log_s0 = math.log10(stim_levels[i])
                log_s1 = math.log10(stim_levels[i + 1])
                return 10.0 ** (log_s0 + frac * (log_s1 - log_s0))
        return stim_levels[0] if target_f <= responses[0] else stim_levels[-1]

    s10 = max(1e-6, _interp_stim(f10))
    s90 = max(s10, _interp_stim(f90))
    return max(0.0, 10.0 * math.log10(s90 / s10))


def run_n3_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1019 + sum(ord(c) for c in cfg.arm_id))
    n_e = 80
    t_steps = 400
    r_init = 12.0
    r_floor = 2.0
    r_cap = 14.0
    renewal = 0.24
    burst_thr = 38

    if cfg.arm_id == "N3_subcritical_dead":
        sigma_nom = 0.55
    elif cfg.arm_id == "N3_reverberating_near_critical":
        sigma_nom = 0.955
    elif cfg.arm_id == "N3_strict_critical_sigma1":
        sigma_nom = 1.00
    elif cfg.arm_id == "N3_supercritical_runaway":
        sigma_nom = 1.12
    else:
        raise ValueError(f"Unknown N3 arm: {cfg.arm_id}")

    a_t = 6
    # 20-step burn-in
    for _ in range(20):
        g_eff = max(0.1, sigma_nom + rng.gauss(0.0, 0.025))
        lam = g_eff * a_t * (1.0 - 0.12 * (a_t / float(n_e))) + 0.40
        a_t = min(n_e, _poisson_sample(lam, rng))

    reserve = r_init
    min_reserve = r_init
    excursions = 0
    series: list[float] = []

    for _ in range(t_steps):
        g_eff = max(0.1, sigma_nom + rng.gauss(0.0, 0.025))
        lam = g_eff * a_t * (1.0 - 0.12 * (a_t / float(n_e))) + 0.40
        a_next = min(n_e, _poisson_sample(lam, rng))
        series.append(float(a_next))

        if a_next >= burst_thr:
            excursions += 1
            draw = 0.15 + 0.045 * a_next
        else:
            draw = 0.15 + 0.002 * a_next
        reserve = min(r_cap, max(0.0, reserve + renewal - draw))
        if reserve < min_reserve:
            min_reserve = reserve
        a_t = a_next

    var_a = _variance(series)
    ac1 = _lag1_autocorr(series)
    m_x = _mean(series[:-1])
    m_y = _mean(series[1:])
    cov_xy = sum((series[t] - m_x) * (series[t + 1] - m_y) for t in range(len(series) - 1)) / float(len(series) - 2)
    var_x = _variance(series[:-1])
    sigma_hat = cov_xy / var_x if var_x > 1e-9 else 0.0

    dyn_range_db = _measure_dynamic_range_db(sigma_nom, n_e, rng)
    reserve_collapsed = min_reserve < r_floor
    low_dyn_range = dyn_range_db < 11.2
    functional_failed = reserve_collapsed or low_dyn_range

    return {
        "arm_id": cfg.arm_id,
        "mechanism": cfg.mechanism,
        "seed": seed,
        "collapsed": reserve_collapsed,
        "functional_failed": functional_failed,
        "low_dynamic_range": low_dyn_range,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "sigma_nom": sigma_nom,
        "sigma_hat": round(sigma_hat, 4),
        "ac1": round(ac1, 4),
        "activity_var": round(var_a, 4),
        "dynamic_range_db": round(dyn_range_db, 4),
        "excursion_steps": excursions,
    }


# ---------------------------------------------------------------------------
# N4: Hierarchical 3-Level Precision-Weighted Predictive Coding
# ---------------------------------------------------------------------------


def run_n4_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1021 + sum(ord(c) for c in cfg.arm_id))
    t_steps = 180
    shift_t = 80
    r_init = 10.0
    r_floor = 2.0
    r_cap = 12.0
    renewal = 0.30

    if cfg.arm_id not in (
        "N4_calibrated_precision",
        "N4_overprecision_delusion_lock",
        "N4_underprecision_collapse",
    ):
        raise ValueError(f"Unknown N4 arm: {cfg.arm_id}")

    mu1, mu2, mu3 = 1.0, 1.0, 1.0
    pi1, pi2, pi3 = 1.8, 1.2, 0.8
    pe_ema = 0.12
    reserve = r_init
    min_reserve = r_init
    post_sq_errs: list[float] = []
    pre_sq_errs: list[float] = []

    for t in range(t_steps):
        s_true = (1.0 if t < shift_t else -2.0) + 0.15 * math.sin(0.1 * t)
        y_obs = s_true + rng.gauss(0.0, 0.35)

        eps1 = y_obs - mu1
        eps2 = mu1 - mu2
        eps3 = mu2 - mu3
        pe_ema = 0.85 * pe_ema + 0.15 * (eps1 * eps1)

        if cfg.arm_id == "N4_calibrated_precision":
            # Surprise-gated relaxation of top-down prior precision when PE spikes
            surprise = min(6.0, pe_ema / 0.15)
            pi1 = max(0.5, min(3.8, 1.8 + 0.35 * max(0.0, surprise - 1.2)))
            pi2 = max(0.25, min(2.0, 1.4 / (1.0 + 0.65 * max(0.0, surprise - 1.0))))
            pi3 = max(0.20, min(1.5, 0.9 / (1.0 + 0.65 * max(0.0, surprise - 1.0))))
        elif cfg.arm_id == "N4_overprecision_delusion_lock":
            # Self-sealing delusion lock: top-down priors locked high; sensory PE ignored
            pi2 = 8.0
            pi3 = 8.0
            pi1 = 0.08 / (1.0 + 2.0 * (eps1 * eps1))
        else:  # N4_underprecision_collapse
            # Precision collapses -> fails to integrate world shift before reserve breach
            pi1 = 0.04
            pi2 = 0.02
            pi3 = 0.01

        for _ in range(12):
            e1 = y_obs - mu1
            e2 = mu1 - mu2
            e3 = mu2 - mu3
            mu1 += 0.03 * (pi1 * e1 - pi2 * e2)
            mu2 += 0.03 * (pi2 * e2 - pi3 * e3)
            mu3 += 0.03 * (pi3 * e3)

        sq_err = (s_true - mu1) ** 2
        if t < shift_t:
            pre_sq_errs.append(sq_err)
        else:
            post_sq_errs.append(sq_err)

        draw = 0.22 + 0.14 * sq_err
        reserve = min(r_cap, max(0.0, reserve + renewal - draw))
        if reserve < min_reserve:
            min_reserve = reserve

    collapsed = min_reserve < r_floor
    post_rmse = math.sqrt(_mean(post_sq_errs))
    pre_rmse = math.sqrt(_mean(pre_sq_errs))

    return {
        "arm_id": cfg.arm_id,
        "mechanism": cfg.mechanism,
        "seed": seed,
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "pre_shift_rmse": round(pre_rmse, 4),
        "post_shift_rmse": round(post_rmse, 4),
        "final_mu1": round(mu1, 4),
        "final_pi1": round(pi1, 4),
        "final_pi2": round(pi2, 4),
    }


def run_single_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    if cfg.mechanism == "N1":
        return run_n1_trial(seed, cfg)
    if cfg.mechanism == "N2":
        return run_n2_trial(seed, cfg)
    if cfg.mechanism == "N3":
        return run_n3_trial(seed, cfg)
    if cfg.mechanism == "N4":
        return run_n4_trial(seed, cfg)
    raise ValueError(f"Unknown mechanism {cfg.mechanism}")
