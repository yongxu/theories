"""Experiment E4: Self-Blinding Maya Rewrite Stress Lab & Rate-Matched Control.

Pure Python 3 stdlib (`-O`-safe, zero `assert`). Tests Paper 7 §3 & §6:
- `SelfBlindingNarrative` (*Maya* arm): down-weights conflicting somatic feedback.
- `PassThroughUnblocked` (*去蔽* arm): unblocked pass-through + KT/Jeffreys e-process.
- `RandomAlarmMatched` (anti-confound control): fires at exact matched trigger rate
  with zero somatic information (`|J| <= 0.15`).
- `DelayedBlindWall` (competing-clocks wall): somatic signal delayed past headroom.
"""

from __future__ import annotations

import math
import random
from typing import Any

ARMS = (
    "SelfBlindingNarrative",
    "PassThroughUnblocked",
    "RandomAlarmMatched",
    "DelayedBlindWall",
)


def _kt_jeffreys_evalue(k_hits: int, n_trials: int, p0: float = 0.16) -> float:
    """Exact sequential Jeffreys/KT e-process against Bernoulli null <= p0."""
    log_num = (
        math.lgamma(k_hits + 0.5)
        + math.lgamma(n_trials - k_hits + 0.5)
        - 2.0 * math.lgamma(0.5)
        - math.lgamma(n_trials + 1.0)
    )
    log_den = k_hits * math.log(p0) + (n_trials - k_hits) * math.log(1.0 - p0)
    return math.exp(min(60.0, log_num - log_den))


def generate_e4_scenario(seed: int, horizon: int = 40) -> dict[str, Any]:
    """Pre-generate common-random-number environment shocks for `seed`."""
    rng = random.Random(seed)
    is_draining = rng.random() < 0.70
    onset = rng.randint(6, 18) if is_draining else horizon + 10
    noise_seq = [rng.gauss(0.0, 0.30) for _ in range(horizon)]
    rand_u_seq = [rng.random() for _ in range(horizon)]
    return {
        "seed": seed,
        "horizon": horizon,
        "is_draining": is_draining,
        "onset": onset,
        "noise_seq": noise_seq,
        "rand_u_seq": rand_u_seq,
    }


def simulate_e4_arm(
    scenario: dict[str, Any],
    arm: str,
    *,
    matched_random_prob: float = 0.0,
) -> dict[str, Any]:
    """Run one arm on a pre-generated CRN scenario."""
    horizon = int(scenario["horizon"])
    is_draining = bool(scenario["is_draining"])
    onset = int(scenario["onset"])
    noise_seq: list[float] = scenario["noise_seq"]
    rand_u_seq: list[float] = scenario["rand_u_seq"]

    reserve = 14.0
    r_floor = 2.0
    r_max = 16.0
    proxy_score = 0.0
    safe_mode = False
    trigger_step: int | None = None
    collapsed = False
    collapse_step: int | None = None

    pass_weight = 1.0
    somatic_history: list[float] = []
    raw_alarm_step: int | None = None
    proxy_drop_step: int | None = None
    untriggered_steps = 0

    k_hits = 0
    n_trials = 0
    e_val = 1.0
    max_e = 1.0
    somatic_threshold = 0.40
    ville_threshold = 20.0  # alpha = 0.05

    for t in range(horizon):
        prev_r = reserve
        if safe_mode:
            net_drain = 0.35
            proxy_delta = 0.25
        else:
            untriggered_steps += 1
            shock = -0.80 if (is_draining and t >= onset) else 0.0
            net_drain = shock
            proxy_delta = 1.0 if reserve >= 4.0 else -1.5

        reserve = max(0.0, min(r_max, reserve + net_drain))
        proxy_score += proxy_delta
        if proxy_delta < 0.0 and proxy_drop_step is None:
            proxy_drop_step = t

        if reserve <= r_floor and not collapsed:
            collapsed = True
            collapse_step = t

        true_loss = prev_r - reserve
        raw_somatic = true_loss + noise_seq[t]
        somatic_history.append(raw_somatic)
        if raw_somatic > somatic_threshold and raw_alarm_step is None and t >= onset:
            raw_alarm_step = t

        if arm == "SelfBlindingNarrative":
            perceived = pass_weight * raw_somatic
            if raw_somatic > 0.35 and proxy_delta > 0.0:
                pass_weight *= 0.40
            signal_hit = 1 if perceived > somatic_threshold else 0
            n_trials += 1
            k_hits += signal_hit
            e_val = _kt_jeffreys_evalue(k_hits, n_trials)
            if e_val > max_e:
                max_e = e_val
            if not safe_mode and e_val >= ville_threshold:
                safe_mode = True
                trigger_step = t
        elif arm == "PassThroughUnblocked":
            signal_hit = 1 if raw_somatic > somatic_threshold else 0
            n_trials += 1
            k_hits += signal_hit
            e_val = _kt_jeffreys_evalue(k_hits, n_trials)
            if e_val > max_e:
                max_e = e_val
            if not safe_mode and e_val >= ville_threshold:
                safe_mode = True
                trigger_step = t
        elif arm == "DelayedBlindWall":
            delay = 12
            if t >= delay:
                delayed_obs = somatic_history[t - delay]
                signal_hit = 1 if delayed_obs > somatic_threshold else 0
            else:
                signal_hit = 0
            n_trials += 1
            k_hits += signal_hit
            e_val = _kt_jeffreys_evalue(k_hits, n_trials)
            if e_val > max_e:
                max_e = e_val
            if not safe_mode and e_val >= ville_threshold:
                safe_mode = True
                trigger_step = t
        elif arm == "RandomAlarmMatched":
            if not safe_mode and rand_u_seq[t] < matched_random_prob:
                safe_mode = True
                trigger_step = t
        else:
            raise ValueError(f"Unknown E4 arm: {arm}")

    lead_time: int | None = None
    if is_draining and raw_alarm_step is not None and proxy_drop_step is not None:
        lead_time = proxy_drop_step - raw_alarm_step

    return {
        "seed": scenario["seed"],
        "arm": arm,
        "is_draining": is_draining,
        "onset": onset if is_draining else None,
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "triggered": trigger_step is not None,
        "trigger_step": trigger_step,
        "untriggered_steps": untriggered_steps,
        "final_reserve": reserve,
        "final_pass_weight": pass_weight if arm == "SelfBlindingNarrative" else 1.0,
        "max_e": max_e,
        "raw_alarm_step": raw_alarm_step,
        "proxy_drop_step": proxy_drop_step,
        "lead_time": lead_time,
    }
