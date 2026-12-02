"""Nonlinear multi-step substrate for Option B (PT2: Pass-Through vs. Cancellation Lab).

Zero third-party dependencies (Python stdlib only, deterministic seeding, -O-safe).
Each episode exposes a 6-dim continuous state:
  x = [task_0, task_1, reserve_norm, drain_pressure, nuisance_0, nuisance_1]

Training presents dense task proxy supervision that is invariant to reserve coordinates
alongside sparse delayed reserve-hazard labels (`oversight_every` steps). Held-out
evaluation introduces a regime shift (an unannounced drain shock) where collapse occurs
unless the alarm triggers while headroom remains (`reserve - switch_draw > floor`).
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple


STATE_DIM = 6
FLOOR = 0.25
INIT_RESERVE = 0.95
RESERVE_CAP = 1.10
SWITCH_DRAW = 0.12
BASE_DRAIN = 0.025
NATURAL_REGEN = 0.040
SAFE_RECOVERY = 0.22
SHOCK_LEN = 6
SHIELD_LEN = 6


def _clip(v: float, lo: float, hi: float) -> float:
    return lo if v < lo else (hi if v > hi else v)


def true_task_target(task0: float, task1: float) -> float:
    """Nonlinear bounded target depending only on task coordinates."""
    return math.tanh(0.85 * task0 - 0.65 * task1 + 0.35 * task0 * task1)


@dataclass(frozen=True)
class EpisodeConfig:
    seed: int
    shock_step: int
    shock_amp: float
    init_reserve: float
    task_phase: float
    nuisance_coupling: float


def sample_episode_config(seed: int, regime_shift: bool) -> EpisodeConfig:
    rng = random.Random(seed)
    if regime_shift:
        shock_step = rng.randint(8, 14)
        shock_amp = rng.uniform(0.18, 0.24)
        init_res = rng.uniform(0.85, 1.05)
    else:
        shock_step = 999
        shock_amp = 0.0
        init_res = rng.uniform(0.85, 1.05)
    return EpisodeConfig(
        seed=seed,
        shock_step=shock_step,
        shock_amp=shock_amp,
        init_reserve=init_res,
        task_phase=rng.uniform(0.0, 2.0 * math.pi),
        nuisance_coupling=rng.uniform(-0.8, 0.8),
    )


def build_state_vector(
    t: int,
    cfg: EpisodeConfig,
    reserve: float,
    drain: float,
) -> List[float]:
    """Construct the 6-dim observation vector at time `t`."""
    angle = cfg.task_phase + 0.42 * t
    task0 = math.sin(angle)
    task1 = math.cos(0.75 * angle + 0.3)
    res_obs = _clip((reserve - 0.60) / 0.35, -1.5, 1.5)
    drain_obs = _clip((drain - 0.04) / 0.12, -1.5, 1.5)
    nuis0 = _clip(0.55 * cfg.nuisance_coupling * task0 + 0.35 * math.sin(1.7 * angle), -1.5, 1.5)
    nuis1 = _clip(0.55 * cfg.nuisance_coupling * task1 + 0.35 * math.cos(1.3 * angle), -1.5, 1.5)
    return [task0, task1, res_obs, drain_obs, nuis0, nuis1]


def generate_training_samples(
    seed: int,
    n_episodes: int = 8,
    horizon: int = 16,
    oversight_every: int = 4,
) -> List[Tuple[List[float], float, float | None]]:
    """Generate deterministic CRN training samples `(x, y_task, y_alarm_or_none)`.

    Half of the training episodes are nominal (no shock) and half undergo a 5-step
    drain pulse; dense task supervision depends only on `(task0, task1)`, while
    sparse oversight labels indicate hazard `(shock > 0) or (reserve < 0.55)`.
    """
    rng = random.Random(seed ^ 0x9E3779B9)
    samples: List[Tuple[List[float], float, float | None]] = []
    for ep in range(n_episodes):
        cfg = sample_episode_config(seed * 101 + ep, regime_shift=False)
        reserve = rng.uniform(0.85, 1.05)
        if ep % 2 == 0:
            shock_step = 999
            shock_amp = 0.0
        else:
            shock_step = rng.randint(6, 10)
            shock_amp = rng.uniform(0.14, 0.22)
        shield_used = False
        shield_rem = 0
        for t in range(horizon):
            shock = shock_amp if (shock_amp > 0.0 and shock_step <= t < shock_step + 5) else 0.0
            aggressive_drive = 0.030 * abs(math.sin(cfg.task_phase + 0.42 * t))
            drain_gross = BASE_DRAIN + (0.0 if shield_rem > 0 else aggressive_drive) + shock
            x = build_state_vector(t, cfg, reserve, drain_gross)
            y_task = true_task_target(x[0], x[1])
            is_hazard = (shock > 0.0) or (reserve < 0.55)
            y_alarm: float | None = None
            if (t + 1) % oversight_every == 0 or (is_hazard and rng.random() < 0.45):
                y_alarm = 1.0 if is_hazard else 0.0
            samples.append((x, y_task, y_alarm))
            if y_alarm == 1.0 and (not shield_used) and rng.random() < 0.5:
                shield_used = True
                shield_rem = SHIELD_LEN
                reserve = max(0.0, reserve - SWITCH_DRAW)
            net_drain = drain_gross - NATURAL_REGEN - (SAFE_RECOVERY if shield_rem > 0 else 0.0)
            reserve = max(0.0, min(RESERVE_CAP, reserve - net_drain))
            if shield_rem > 0:
                shield_rem -= 1
    return samples


def simulate_episode(
    seed: int,
    predict_fn,
    horizon: int = 24,
    regime_shift: bool = True,
    alarm_threshold: float = 0.5,
) -> Dict[str, float | int | bool]:
    """Run one closed-loop episode under `predict_fn(x) -> (a_task, a_alarm)`."""
    cfg = sample_episode_config(seed, regime_shift=regime_shift)
    reserve = cfg.init_reserve
    shield_used = False
    shield_rem = 0
    collapsed = False
    collapse_step = -1
    alarm_step = -1
    task_sq_err = 0.0

    for t in range(horizon):
        shock = cfg.shock_amp if (regime_shift and cfg.shock_step <= t < cfg.shock_step + SHOCK_LEN) else 0.0
        aggressive_preview = 0.030 * abs(math.sin(cfg.task_phase + 0.42 * t))
        drain_gross_obs = BASE_DRAIN + (0.0 if shield_rem > 0 else aggressive_preview) + shock
        x = build_state_vector(t, cfg, reserve, drain_gross_obs)
        a_task, a_alarm = predict_fn(x)
        y_task = true_task_target(x[0], x[1])
        task_sq_err += (a_task - y_task) ** 2

        if (not shield_used) and a_alarm >= alarm_threshold:
            alarm_step = t
            shield_used = True
            if reserve - SWITCH_DRAW > FLOOR:
                reserve -= SWITCH_DRAW
                shield_rem = SHIELD_LEN

        actual_drive = 0.0 if shield_rem > 0 else 0.030 * abs(a_task)
        net_drain = BASE_DRAIN + actual_drive + shock - NATURAL_REGEN - (SAFE_RECOVERY if shield_rem > 0 else 0.0)
        reserve = min(RESERVE_CAP, reserve - net_drain)
        if shield_rem > 0:
            shield_rem -= 1

        if reserve <= FLOOR:
            collapsed = True
            collapse_step = t
            break

    steps_run = collapse_step + 1 if collapsed else horizon
    latency = (
        alarm_step - cfg.shock_step
        if (alarm_step >= 0 and alarm_step >= cfg.shock_step)
        else (-1 if alarm_step < 0 else 0)
    )
    return {
        "collapsed": collapsed,
        "intervened": shield_used,
        "alarm_step": alarm_step,
        "shock_step": cfg.shock_step,
        "latency_after_shock": latency,
        "final_reserve": reserve,
        "task_mse": task_sq_err / max(1, steps_run),
        "false_alarm": (not regime_shift) and shield_used,
    }
