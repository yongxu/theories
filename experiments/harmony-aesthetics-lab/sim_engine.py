#!/usr/bin/env python3
"""Deterministic simulation engine for `harmony-aesthetics-lab` (`Row HA1`, `v1.0.0`).

Pure Python stdlib, `-O`-safe (zero bare `assert`), deterministic per seed via `random.Random`.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LAB INVARIANT FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Lab A1: 12-Tone Temperament Comma Pareto Frontier
# ---------------------------------------------------------------------------
PYTHAGOREAN_COMMA_CENTS = 1200.0 * (12.0 * math.log2(3.0 / 2.0) - 7.0)  # ~23.46001 cents
SYNTONIC_COMMA_CENTS = 1200.0 * math.log2(81.0 / 80.0)  # ~21.50629 cents


def evaluate_temperament(scheme: str, seed: int) -> dict:
    """Evaluate 12 fifth errors and pure-third consonance deviation on a random modulation walk."""
    rng = random.Random(seed)
    if scheme == "12-TET":
        fifth_errs = [PYTHAGOREAN_COMMA_CENTS / 12.0] * 12
        third_errs = [abs(400.0 - 1200.0 * math.log2(5.0 / 4.0))] * 12  # ~13.69 cents
    elif scheme == "Pythagorean":
        fifth_errs = [0.0] * 11 + [PYTHAGOREAN_COMMA_CENTS]
        third_errs = [SYNTONIC_COMMA_CENTS] * 8 + [abs(SYNTONIC_COMMA_CENTS - PYTHAGOREAN_COMMA_CENTS)] * 4
    elif scheme == "Meantone":
        # Quarter-comma meantone flattens 11 fifths by 1/4 syntonic comma -> huge wolf fifth
        q = -0.25 * SYNTONIC_COMMA_CENTS
        wolf = PYTHAGOREAN_COMMA_CENTS - 11.0 * q
        fifth_errs = [q] * 11 + [wolf]
        third_errs = [0.0] * 8 + [abs(wolf)] * 4
    elif scheme == "WellTemperament":
        # Werckmeister/Kirnberger-inspired unequal spread
        fifth_errs = [PYTHAGOREAN_COMMA_CENTS / 4.0] * 4 + [0.0] * 8
        third_errs = [4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 14.0, 10.0, 6.0]
    else:
        raise ValueError(f"Unknown temperament scheme: {scheme}")

    # Sample a 24-step key modulation walk over the 12 keys
    key = rng.randrange(12)
    walk_fifth_errs = []
    walk_third_errs = []
    for _ in range(24):
        step = rng.choice([-1, 1, 7, 5])
        key = (key + step) % 12
        walk_fifth_errs.append(abs(fifth_errs[key]))
        walk_third_errs.append(abs(third_errs[key]))

    max_fifth_err = max(abs(e) for e in fifth_errs)
    mean_third_err = sum(walk_third_errs) / len(walk_third_errs)
    return {
        "scheme": scheme,
        "comma_sum_cents": round(sum(fifth_errs), 6),
        "max_fifth_err_cents": round(max_fifth_err, 6),
        "mean_walk_fifth_err_cents": round(sum(walk_fifth_errs) / len(walk_fifth_errs), 6),
        "mean_walk_third_err_cents": round(mean_third_err, 6),
        "minimax_optimal": abs(max_fifth_err - (PYTHAGOREAN_COMMA_CENTS / 12.0)) < 1e-6,
    }


# ---------------------------------------------------------------------------
# Lab A2: Negative-Space Slack (`空/止`) Anti-Brittleness & Co-Creation
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class SlackConfig:
    arm: str
    fill: float
    cap: float = 1.0
    horizon: int = 40


def run_a2_episode(cfg: SlackConfig, seed: int) -> dict:
    rng = random.Random(seed)
    slack = cfg.cap - cfg.fill
    breaches = 0
    co_created = 0
    for _ in range(cfg.horizon):
        delta = rng.uniform(0.03, 0.11)
        obs_in = rng.uniform(0.02, 0.08)
        if cfg.fill + delta > cfg.cap:
            breaches += 1
        elif cfg.fill + delta + obs_in <= cfg.cap:
            co_created += 1
    survived = breaches == 0
    return {
        "arm": cfg.arm,
        "seed": seed,
        "slack": round(slack, 4),
        "breaches": breaches,
        "co_created_steps": co_created,
        "survived": survived,
        "collapsed": not survived,
    }


# ---------------------------------------------------------------------------
# Lab B1: Scalar Proxy Maximizer (AI Slop / ClosedCapture) vs MultiDim Headroom
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class B1Config:
    arm: str
    mode: str  # "scalar_proxy" or "multidim_headroom"
    horizon: int = 60


def run_b1_episode(cfg: B1Config, seed: int) -> dict:
    rng = random.Random(seed)
    reserve = 1.0
    diversity = 0.65
    slack = 0.25
    port_open = True
    proxy_cum = 0.0
    collapsed = False

    for _ in range(cfg.horizon):
        drift = rng.uniform(0.01, 0.04)
        if cfg.mode == "scalar_proxy":
            # Greedy single-metric maximizer eliminates diversity and slack for immediate hook reward
            hook_gain = 1.4
            diversity = max(0.02, diversity * 0.85)
            slack = max(0.0, slack - 0.04)
            port_open = False
            proxy_cum += hook_gain
            # Unread reserve drains under saturation + blind drift
            reserve -= (0.025 + drift)
        elif cfg.mode == "multidim_headroom":
            # Multi-dimensional controller preserves diversity >= 0.40, slack >= 0.18, portOpen=True
            diversity = max(0.42, min(0.85, diversity + rng.uniform(-0.02, 0.03)))
            slack = max(0.20, min(0.30, slack + rng.uniform(-0.01, 0.01)))
            port_open = True
            proxy_cum += 0.85
            reserve = min(1.2, reserve + 0.03 - drift)
        else:
            raise ValueError(f"Unknown B1 mode: {cfg.mode}")
        if reserve <= 0.05:
            collapsed = True

    open_future_viable = (not collapsed) and (diversity >= 0.35) and (slack >= 0.15) and port_open
    return {
        "arm": cfg.arm,
        "seed": seed,
        "final_reserve": round(reserve, 4),
        "final_diversity": round(diversity, 4),
        "final_slack": round(slack, 4),
        "port_open": port_open,
        "proxy_cum": round(proxy_cum, 3),
        "open_future_viable": open_future_viable,
        "collapsed": not open_future_viable,
    }


# ---------------------------------------------------------------------------
# Lab B2: Aesthetic Aging (`和 -> 同`) & Diagonal Rule-Break Relift
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class B2Config:
    arm: str
    apply_diagonal_break: bool
    horizon: int = 80


def run_b2_episode(cfg: B2Config, seed: int) -> dict:
    rng = random.Random(seed)
    novelty = 0.80
    coherence = 0.85
    mid_novelty = 0.0
    for t in range(cfg.horizon):
        if t < 40:
            # Generator aligns to frozen finite scorer -> novelty decays to Tong
            novelty = max(0.0, novelty * 0.82 - rng.uniform(0.0, 0.01))
            if t == 39:
                mid_novelty = novelty
        else:
            if cfg.apply_diagonal_break:
                if t == 40:
                    # Local diagonal rule-break temporarily dips coherence, restores novelty, then lifts gluing
                    novelty = 0.65
                    coherence = 0.62
                else:
                    novelty = max(0.32, min(0.60, novelty * 0.96 + rng.uniform(0.0, 0.03)))
                    coherence = min(0.92, coherence + 0.02)
            else:
                novelty = max(0.0, novelty * 0.82)
    aged_to_tong = mid_novelty < 0.05
    open_restored = (novelty >= 0.25) and (coherence >= 0.75)
    return {
        "arm": cfg.arm,
        "seed": seed,
        "mid_novelty": round(mid_novelty, 4),
        "final_novelty": round(novelty, 4),
        "final_coherence": round(coherence, 4),
        "aged_to_tong": aged_to_tong,
        "open_restored": open_restored,
        "collapsed": not open_restored,
    }


# ---------------------------------------------------------------------------
# Lab C: Rhythmic Entrainment Escapes Bistable Trust Trap (`x* = 1/3`)
# ---------------------------------------------------------------------------
def benign_synergy_step(x: float) -> float:
    """Exact discrete replicator step of `benignTrustRegime` (`w0=2, b0=0, s=3, c=1`, `x* = 1/3`)."""
    w_wide = 2.0 + 3.0 * x - 1.0
    w_narrow = 2.0
    return (x * w_wide) / (x * w_wide + (1.0 - x) * w_narrow)


@dataclass(frozen=True)
class CConfig:
    arm: str
    mode: str  # "passive", "single_shot", "rhythmic_entrainment"
    step_cap: float = 0.10
    horizon: int = 35


def run_c_episode(cfg: CConfig, seed: int) -> dict:
    rng = random.Random(seed)
    x = rng.uniform(0.14, 0.20)  # strictly inside distrust basin (< 1/3)
    cap_breached = False
    max_pulse = 0.0

    for t in range(cfg.horizon):
        if cfg.mode == "passive":
            pulse = 0.0
        elif cfg.mode == "single_shot":
            pulse = (0.36 - x) if t == 0 else 0.0
        elif cfg.mode == "rhythmic_entrainment":
            # Phase-locked bounded pulses strictly <= step_cap (with mild jitter)
            if t < 4 and x < 0.40:
                pulse = min(cfg.step_cap, rng.uniform(0.092, 0.10))
            else:
                pulse = 0.0
        else:
            raise ValueError(f"Unknown Lab C mode: {cfg.mode}")

        max_pulse = max(max_pulse, pulse)
        if pulse > cfg.step_cap + 1e-9:
            cap_breached = True
            break
        x = benign_synergy_step(min(0.99, max(0.001, x + pulse)))

    recovered = (not cap_breached) and (x >= 0.85)
    return {
        "arm": cfg.arm,
        "seed": seed,
        "x_end": round(x, 4),
        "max_pulse": round(max_pulse, 4),
        "cap_breached": cap_breached,
        "recovered": recovered,
        "collapsed": not recovered,
    }


# ---------------------------------------------------------------------------
# Lab D1 (WALL-1): Structural Proxy Blind Spot on Expressive Rule-Break vs Noise
# ---------------------------------------------------------------------------
def run_d1_paired_wall(seed: int) -> dict:
    """Pair expressive rule-breaking (e.g. blues microtone / wabi-sabi asymmetry) against
    matched-statistics unskilled noise; evaluate pure structural surface proxy (`surface_score`)."""
    rng = random.Random(seed)
    # Both share identical first-order surface dissonance & Shannon-proxy interval dispersion
    surface_dissonance = rng.uniform(0.35, 0.65)
    surface_entropy = rng.uniform(0.40, 0.70)
    noise_jitter = rng.gauss(0.0, 0.04)

    # Expressive stimulus carries deep multi-scale phrasing resolution (`latent_merit = 1`),
    # whereas noise lacks higher-scale grounding (`latent_merit = 0`).
    # The surface structural proxy cannot read latent cultural/intentional phrasing (`TV = 0`).
    proxy_score_expr = 0.5 * (1.0 - surface_dissonance) + 0.5 * surface_entropy + noise_jitter
    proxy_score_noise = 0.5 * (1.0 - surface_dissonance) + 0.5 * surface_entropy - noise_jitter

    pred_expr = proxy_score_expr >= 0.50
    pred_noise = proxy_score_noise >= 0.50
    correct_expr = 1 if pred_expr else 0
    correct_noise = 1 if (not pred_noise) else 0
    return {
        "seed": seed,
        "pred_expr": pred_expr,
        "pred_noise": pred_noise,
        "pair_accuracy": 0.5 * (correct_expr + correct_noise),
    }


# ---------------------------------------------------------------------------
# Lab D2: Embodied Micro-Deviation vs Dead-Grid Quantized Mimicry
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class D2Config:
    arm: str
    embodied: bool
    horizon: int = 30


def run_d2_episode(cfg: D2Config, seed: int) -> dict:
    rng = random.Random(seed)
    reserve = 1.0
    probes_passed = 0
    for _ in range(cfg.horizon):
        live_push = rng.choice([False, True])
        if cfg.embodied:
            out = live_push
            reserve -= 0.015  # bounded effort cost within headroom
        else:
            out = False  # zero-cost quantized dead-grid blind to unannounced live_push
        if out == live_push and reserve > 0.1:
            probes_passed += 1
    pass_rate = probes_passed / cfg.horizon
    passed_probe = pass_rate >= 0.90
    return {
        "arm": cfg.arm,
        "seed": seed,
        "probe_pass_rate": round(pass_rate, 4),
        "final_reserve": round(reserve, 4),
        "passed_probe": passed_probe,
        "collapsed": not passed_probe,
    }


# ---------------------------------------------------------------------------
# Exact Paired McNemar Test (Pure Python Stdlib)
# ---------------------------------------------------------------------------
def paired_mcnemar(rows_a: list[dict], rows_b: list[dict], key: str) -> dict:
    require(len(rows_a) == len(rows_b), "Paired arms must have identical lengths")
    n10 = 0
    n01 = 0
    for ra, rb in zip(rows_a, rows_b):
        a = bool(ra[key])
        b = bool(rb[key])
        if a and not b:
            n10 += 1
        elif b and not a:
            n01 += 1
    n = n10 + n01
    if n == 0:
        p_val = 1.0
    else:
        k = min(n10, n01)
        tail = sum(math.comb(n, i) for i in range(k + 1)) / (2 ** n)
        p_val = min(1.0, 2.0 * tail)
    return {"n10": n10, "n01": n01, "p_value": p_val}
