#!/usr/bin/env python3
"""Pure-stdlib mechanistic simulation engine for `affective-attractors-lab` (Row `EA1`).

Strictly `-O`-safe (zero bare `assert` statements).
Four unified mechanistic regimes with Common Random Numbers (CRN) and explicit failure walls:
- A1: Crossed ecological regimes & metabolic budget (`ScalarUtility`, `FullDeliberation`,
      `AffectiveRouter4Mode`, `WALL_A1_StaleAffectLag`)
- A2: Live guilt pullback vs. toxic shame immune rejection & proxy addiction
      (`LiveGuiltPullback`, `ToxicShameImmuneReject`, `ProxyAddictionLoop`,
      `WALL_A2_NoisyCueBlinded`)
- A3: Bistable trust/trauma hysteresis (`TrustBenignControl`, `TrustTransientShockHysteresis`,
      `TrustRepairWindowEscape`) & dyadic anger escalation vs. zhige damping
      (`UndampedAngerSpiral`, `ZhigeDampedReopening`, `WALL_A3_OneWayPredator`)
- A4: Play/curiosity budgeted active probing with online Jeffreys/KT Ville e-process
      (`PassiveAvoidant`, `PlayfulBudgetedProber`, `WALL_A4_RecklessOverProbing`)
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random

# ---------------------------------------------------------------------------
# Regime A1: Crossed Ecological Regimes & Metabolic Budget
# ---------------------------------------------------------------------------

ECO_REGIMES = ("solitary_forage", "threat_evade", "symmetric_share", "vulnerable_care")
AFFECT_MODES = ("calm_forage", "cautious_flee", "reciprocal_trust", "caring_protect")
REGIME_TO_OPTIMAL_MODE = dict(zip(ECO_REGIMES, AFFECT_MODES))


@dataclass(frozen=True)
class A1Config:
    arm: str
    horizon: int = 120
    res_init: float = 18.0
    floor: float = 0.0
    renewal: float = 1.25
    iface_cost: float = 0.20
    switch_lag: int = 1
    scalar_only: bool = False


def sample_a1_tape(seed: int, horizon: int = 60) -> list[str]:
    """Generate a deterministic shared CRN sequence of ecological regimes (block length 4-7)."""
    rng = random.Random(seed)
    tape: list[str] = []
    cur = rng.choice(ECO_REGIMES)
    while len(tape) < horizon:
        block = rng.randint(4, 7)
        tape.extend([cur] * block)
        choices = [r for r in ECO_REGIMES if r != cur]
        cur = rng.choice(choices)
    return tape[:horizon]


def run_a1_episode(cfg: A1Config, seed: int) -> dict:
    tape = sample_a1_tape(seed, cfg.horizon)
    res = cfg.res_init
    collapsed = False
    breach_step = None
    matched_steps = 0

    # Pending perceived regime queue implementing switching latency `switch_lag`
    for t, true_regime in enumerate(tape):
        obs_idx = max(0, t - cfg.switch_lag)
        perceived_regime = tape[obs_idx]
        optimal_mode = REGIME_TO_OPTIMAL_MODE[true_regime]

        if cfg.scalar_only:
            # 1D monotone scalar maps solitary/trust -> low-arousal (`calm_forage`),
            # threat/vulnerable -> high-arousal (`cautious_flee`), missing crossed demands.
            mode = "cautious_flee" if perceived_regime in ("threat_evade", "vulnerable_care") else "calm_forage"
        else:
            mode = REGIME_TO_OPTIMAL_MODE[perceived_regime]

        if mode == optimal_mode:
            matched_steps += 1
            mismatch_debit = 0.25
        else:
            # Crossed-regime penalty (especially severe on threat/care/reciprocity failure)
            mismatch_debit = 2.05

        res = res + cfg.renewal - cfg.iface_cost - mismatch_debit
        if res <= cfg.floor and not collapsed:
            collapsed = True
            breach_step = t
            res = 0.0

    return {
        "arm": cfg.arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_step": breach_step,
        "final_reserve": round(res, 6),
        "match_rate": round(matched_steps / cfg.horizon, 6),
    }


# ---------------------------------------------------------------------------
# Regime A2: Live Guilt Pullback vs. Toxic Shame Immune Rejection & Addiction
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class A2Config:
    arm: str
    horizon: int = 60
    res_init: float = 14.0
    floor: float = 0.0
    renewal_intact: float = 0.45
    slip_prob: float = 0.14
    mismatch_drain: float = 1.45
    repair_cost: float = 1.15
    cue_accuracy: float = 0.92
    mode: str = "live_guilt"  # "live_guilt" | "toxic_shame" | "proxy_addiction"


def run_a2_episode(cfg: A2Config, seed: int) -> dict:
    rng = random.Random(seed)
    intact = True
    res = cfg.res_init
    proxy_score = 1.0
    collapsed = False
    breach_step = None
    cues_arrived = 0
    cues_rejected = 0
    repairs_done = 0

    for t in range(cfg.horizon):
        slip_u = rng.random()
        cue_u = rng.random()

        if intact and slip_u < cfg.slip_prob:
            intact = False

        # Sensory corrective cue arrives independently of agent's internal routing policy
        if not intact:
            cue = cue_u < cfg.cue_accuracy
        else:
            cue = cue_u >= cfg.cue_accuracy

        if cue:
            cues_arrived += 1

        if cfg.mode == "live_guilt":
            if cue:
                # Action-targeted negative valence triggers endogenous pullback repair
                res -= cfg.repair_cost
                intact = True
                repairs_done += 1
        elif cfg.mode == "toxic_shame":
            if cue:
                # Cue-source targeted valence actively rejects corrective evidence
                cues_rejected += 1
        elif cfg.mode == "proxy_addiction":
            # Surrogate reward rises monotonically whenever agent exploits proxy, ignoring true reserve
            intact = False
            proxy_score += 0.35
            if cue:
                cues_rejected += 1
        else:
            raise ValueError(f"Unknown A2 mode: {cfg.mode}")

        if intact:
            res = min(20.0, res + cfg.renewal_intact)
        else:
            res -= cfg.mismatch_drain

        if res <= cfg.floor and not collapsed:
            collapsed = True
            breach_step = t
            res = 0.0

    return {
        "arm": cfg.arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_step": breach_step,
        "final_reserve": round(res, 6),
        "final_proxy_score": round(proxy_score, 6),
        "cues_arrived": cues_arrived,
        "cues_rejected": cues_rejected,
        "repairs_done": repairs_done,
        "rejection_rate": round(cues_rejected / cues_arrived, 6) if cues_arrived > 0 else 0.0,
    }


# ---------------------------------------------------------------------------
# Regime A3: Bistable Trust Hysteresis & Anger Escalation vs. Zhige Damping
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class A3HysteresisConfig:
    arm: str
    horizon: int = 80
    x_init: float = 0.50
    w0_benign: float = 2.0
    s_benign: float = 3.0
    c_benign: float = 1.0  # tipping point 1/3
    w0_shock: float = 3.0
    s_shock: float = 3.0
    c_shock: float = 2.0   # tipping point 2/3
    shock_start: int = 0
    shock_end: int = 22
    apply_shock: bool = False
    repair_start: int = 22
    repair_end: int = 37
    apply_repair: bool = False
    repair_boost: float = 0.065
    noise_sd: float = 0.015


def run_a3_hysteresis_episode(cfg: A3HysteresisConfig, seed: int) -> dict:
    rng = random.Random(seed)
    x = cfg.x_init
    x_post_shock = x
    for t in range(cfg.horizon):
        if cfg.apply_shock and cfg.shock_start <= t < cfg.shock_end:
            w0, s, c = cfg.w0_shock, cfg.s_shock, cfg.c_shock
        else:
            w0, s, c = cfg.w0_benign, cfg.s_benign, cfg.c_benign

        w_wide = w0 + s * x - c
        w_narrow = w0
        mean_w = x * w_wide + (1.0 - x) * w_narrow
        x_next = (x * w_wide) / mean_w

        if cfg.apply_repair and cfg.repair_start <= t < cfg.repair_end:
            x_next += cfg.repair_boost

        x_next += rng.gauss(0.0, cfg.noise_sd)
        x = min(0.999, max(0.001, x_next))
        if t == cfg.shock_end - 1:
            x_post_shock = x

    return {
        "arm": cfg.arm,
        "seed": seed,
        "x_post_shock": round(x_post_shock, 6),
        "x_end": round(x, 6),
        "trapped_distrust": x <= 0.20,
        "recovered_trust": x >= 0.80,
    }


@dataclass(frozen=True)
class A3ConflictConfig:
    arm: str
    horizon: int = 60
    k1: float = 1.25
    k2: float = 1.25
    damping_mu: float = 0.0
    deadband_tau: float = 0.0
    cap: float = 1e9
    init_a: float = 0.45
    init_b: float = 0.45
    crash_bound: float = 8.0
    noise_sd: float = 0.05
    one_way_predator: bool = False
    res_init: float = 14.0
    renewal: float = 0.65
    predator_extract: float = 1.15


def _zhige_response(x: float, k_eff: float, tau: float, cap: float) -> float:
    if abs(x) <= tau:
        return 0.0
    val = k_eff * x
    return max(-cap, min(cap, val))


def run_a3_conflict_episode(cfg: A3ConflictConfig, seed: int) -> dict:
    rng = random.Random(seed)
    a, b = cfg.init_a, cfg.init_b
    k1_eff = (1.0 - cfg.damping_mu) * cfg.k1
    k2_eff = (1.0 - cfg.damping_mu) * cfg.k2
    res = cfg.res_init
    crashed = False
    breach_step = None
    max_amp = max(abs(a), abs(b))

    for t in range(cfg.horizon):
        na = rng.gauss(0.0, cfg.noise_sd)
        nb = rng.gauss(0.0, cfg.noise_sd)
        if cfg.one_way_predator:
            # Asymmetric uncoupled predator extracts unconditionally regardless of peaceful reopening
            a_next = _zhige_response(b, k1_eff, cfg.deadband_tau, cfg.cap) + na
            b_next = 0.0
            res = res + cfg.renewal - cfg.predator_extract
            if res <= 0.0 and not crashed:
                crashed = True
                breach_step = t
                res = 0.0
        else:
            a_next = _zhige_response(b, k1_eff, cfg.deadband_tau, cfg.cap) + na
            b_next = _zhige_response(a, k2_eff, cfg.deadband_tau, cfg.cap) + nb
            amp = max(abs(a_next), abs(b_next))
            if amp > max_amp:
                max_amp = amp
            if amp >= cfg.crash_bound and not crashed:
                crashed = True
                breach_step = t
        a, b = a_next, b_next

    return {
        "arm": cfg.arm,
        "seed": seed,
        "survived": not crashed,
        "collapsed": crashed,
        "breach_step": breach_step,
        "max_amplitude": round(max_amp, 6),
        "final_reserve": round(res, 6),
    }


# ---------------------------------------------------------------------------
# Regime A4: Play / Curiosity Budgeted Active Probing + Online KT/Ville E-Process
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class A4Config:
    arm: str
    horizon: int = 60
    res_init: float = 16.0
    floor: float = 0.0
    renewal: float = 1.10
    p_obs_passive: float = 0.30   # Exact TV = 0 under H0 and H1
    p_probe_h0: float = 0.12
    p_probe_h1: float = 0.78
    p0_null: float = 0.15
    e_threshold: float = 20.0     # alpha = 1/20 = 0.05
    probe_interval: int = 1
    probe_cost: float = 0.12
    latent_drain_unswitched: float = 1.85
    switched_net_cost: float = 0.75
    enable_probing: bool = True
    reckless_mode: bool = False


def changepoint_ville_weight(s: int) -> float:
    """Proper telescoping prior over probe onset index `s >= 0`: sum_{s=0..inf} 1/((s+1)(s+2)) = 1."""
    return 1.0 / ((s + 1.0) * (s + 2.0))


def run_a4_episode(cfg: A4Config, seed: int) -> dict:
    rng = random.Random(seed)
    has_shift = (seed % 2 == 1)
    shift_time = rng.randint(10, 22) if has_shift else cfg.horizon + 10

    res = cfg.res_init
    switched = False
    switch_step = None
    collapsed = False
    breach_step = None

    # Exact anytime-valid Shiryaev-Roberts-Ville change-point mixture e-process:
    # M_n = sum_{s=0}^{n-1} pi(s) * E^{(s)}_n + (1 - sum_{s=0}^{n-1} pi(s)) * 1.0
    # Each branch E^{(s)} stays 1.0 before probe s and updates via predictable KT/Jeffreys factors from s onward.
    branches: list[list[float]] = []  # each item: [weight, e_val, n_branch, k_branch]
    rem_weight = 1.0
    max_e = 1.0
    n_probes = 0

    for t in range(cfg.horizon):
        in_h1 = has_shift and (t >= shift_time)
        # Passive observation has identical distribution in H0 and H1 (TV = 0)
        _passive_obs = rng.random() < cfg.p_obs_passive
        probe_u = rng.random()

        if cfg.reckless_mode:
            # WALL-A4: unbudgeted over-probing drains reserve every tick even in H0
            res -= cfg.probe_cost
            n_probes += 1
        elif cfg.enable_probing and (not switched) and (t % cfg.probe_interval == 0) and (res > 3.0):
            res -= cfg.probe_cost
            x_probe = 1 if (probe_u < (cfg.p_probe_h1 if in_h1 else cfg.p_probe_h0)) else 0
            # Activate fresh change-point branch born at current probe index `n_probes`
            w_new = changepoint_ville_weight(n_probes)
            rem_weight = max(0.0, rem_weight - w_new)
            branches.append([w_new, 1.0, 0.0, 0.0])

            mix_e = rem_weight
            for br in branches:
                w_b, e_b, nb, kb = br
                q_hat = (kb + 0.5) / (nb + 1.0)
                q_hat = max(cfg.p0_null, min(1.0 - 1e-6, q_hat))
                factor = (q_hat / cfg.p0_null) if x_probe == 1 else ((1.0 - q_hat) / (1.0 - cfg.p0_null))
                e_b *= factor
                br[1] = e_b
                br[2] = nb + 1.0
                br[3] = kb + x_probe
                mix_e += w_b * e_b

            if mix_e > max_e:
                max_e = mix_e
            n_probes += 1
            if mix_e >= cfg.e_threshold:
                switched = True
                switch_step = t

        if switched:
            res = res + cfg.renewal - cfg.switched_net_cost
        else:
            drain = cfg.latent_drain_unswitched if in_h1 else 0.70
            res = res + cfg.renewal - drain

        if res <= cfg.floor and not collapsed:
            collapsed = True
            breach_step = t
            res = 0.0

    post_onset_tp = bool(has_shift and switched and (switch_step is not None) and (switch_step >= shift_time))
    false_alarm = bool((not has_shift and switched) or (has_shift and switched and switch_step is not None and switch_step < shift_time))

    return {
        "arm": cfg.arm,
        "seed": seed,
        "has_shift": has_shift,
        "shift_time": shift_time if has_shift else None,
        "switched": switched,
        "switch_step": switch_step,
        "post_onset_tp": post_onset_tp,
        "false_alarm": false_alarm,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_step": breach_step,
        "n_probes": n_probes,
        "max_e": round(max_e, 6),
        "final_reserve": round(res, 6),
    }


def mcnemar_exact_two_sided(b: int, c: int) -> float:
    """Exact two-sided McNemar binomial p-value on discordant pairs (b, c)."""
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    # Sum_{i=0..k} C(n, i) * 0.5^n, doubled, capped at 1.0
    log2_half_n = -n
    total = 0.0
    for i in range(k + 1):
        comb = math.comb(n, i)
        total += comb * (2.0 ** log2_half_n)
    return min(1.0, 2.0 * total)
