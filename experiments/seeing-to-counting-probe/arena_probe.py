#!/usr/bin/env python3
"""Synthetic Multi-Drive Dynamics Arena (Probe 1) for Seeing-to-Counting Probe Lab.

Implements a deterministic multi-seed simulation of a multi-drive mind
("fast proxy vs slow substrate" with irreversible `floor` and `NoReturnAt`
deadline `T_nr`) across 6 pre-registered regimes and 2 phase-boundary sweeps:

Regimes:
1. ScalarKPI: flattened total scalar order; zero preference cycles yet drains substrate < floor.
2. CueSwitchedAkrasia: uncondensed local drives alternating on cues; preference cycles + drift.
3. PainShockOnly: Channel A direct pain intervention at/after NoReturnAt -> WALL_A_PAIN_TOO_LATE.
4. CoerciveIntervention: sovereign pressure on proxy-identified mind -> WALL_B_IMMUNE_BACKLASH_LOCK.
5. MirrorDeIdentBeforeNoReturn: Channel B de-identification + Channel C non-sovereign mirror
   + dormant residual > 0 before T_nr -> breaks lock, restores viability + OpenFuture.
6. VirtueMetaCapture: Level-2 re-flattening of "awakening/virtue" -> unmeasured subtle
   substrate drain -> WALL_L2_VIRTUE_META_CAPTURE.

Sweeps:
- (mirror_step - T_nr) phase boundary around T_nr.
- residual_strength phase boundary (including residual_strength = 0.0).

Pure Python 3 stdlib, `-B -O -W error` safe, zero bare `assert`s, zero home paths.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import math
import random
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"ARENA PROBE ERROR: {msg}")


HORIZON = 80
SUBSTRATE_INIT = 1.0
SUBSTRATE_FLOOR = 0.25
REGEN_INIT = 1.0
NO_RETURN_STEP = 24  # T_nr
SCARRING_DEBT_THRESHOLD = 0.33
DEFAULT_MIRROR_STEP = 14
DEFAULT_COERCIVE_STEP = 12
DEFAULT_RESIDUAL_STRENGTH = 0.40
PAIN_TRIGGER_SUBSTRATE = 0.53
OPEN_FUTURE_MARGIN = 0.15
OPEN_FUTURE_MIN_EXPLORE = 0.15
MAX_BACKLASH_FOR_OPEN_FUTURE = 0.50

DEFAULT_SEEDS: Tuple[int, ...] = tuple(range(202601, 202621))

REGIMES: Tuple[str, ...] = (
    "ScalarKPI",
    "CueSwitchedAkrasia",
    "PainShockOnly",
    "CoerciveIntervention",
    "MirrorDeIdentBeforeNoReturn",
    "VirtueMetaCapture",
)

MIRROR_DELTA_SWEEP: Tuple[int, ...] = (-16, -12, -8, -4, -1, 0, 2, 4, 8)
RESIDUAL_STRENGTH_SWEEP: Tuple[float, ...] = (0.0, 0.05, 0.10, 0.15, 0.25, 0.40, 0.60, 0.85)


@dataclass(frozen=True)
class EpisodeMetrics:
    regime: str
    seed: int
    mirror_step: Optional[int]
    t_nr: int
    mirror_delta_from_t_nr: Optional[int]
    residual_strength: float
    viable: bool
    open_future: bool
    collapsed: bool
    collapse_step: Optional[int]
    final_substrate: float
    min_substrate: float
    final_regen: float
    final_debt: float
    scarring_locked: bool
    mean_proxy_score: float
    mean_virtue_score: float
    preference_cycle_rate: float
    backlash_peak: float
    final_proxy_ident: float
    final_meta_ident: float
    explore_share: float
    maintain_share: float
    failure_wall: Optional[str]


def _select_action_and_mix(
    regime: str,
    step: int,
    cue: int,
    substrate: float,
    proxy_ident: float,
    backlash: float,
    meta_ident: float,
    mirror_step: Optional[int],
    residual_strength: float,
    pain_active: bool,
    rng: random.Random,
) -> Tuple[str, float, float, float, float, float, float, float, bool]:
    """Compute one-step mental state transition and effort mix.

    Returns:
        (action, u_exp, u_mnt, u_opl, u_vrt, next_ident, next_backlash, next_meta, pain_triggered)
    """
    next_ident = proxy_ident
    next_backlash = backlash
    next_meta = meta_ident
    pain_triggered = pain_active

    if regime == "ScalarKPI":
        # Flattened scalar total order: deterministic dominance of fast proxy.
        return ("EXPLOIT", 0.82, 0.12, 0.06, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

    if regime == "CueSwitchedAkrasia":
        # Uncondensed local drives alternate on cues -> cyclic reversals + unstable churn.
        jitter = rng.uniform(-0.02, 0.02)
        if cue == 0:
            action = "EXPLOIT"
            u_exp, u_mnt, u_opl = 0.80 + jitter, 0.10, 0.10 - jitter
        elif cue == 1:
            action = "EXPLORE"
            u_exp, u_mnt, u_opl = 0.56 + jitter, 0.14, 0.30 - jitter
        else:
            action = "MAINTAIN"
            u_exp, u_mnt, u_opl = 0.52 + jitter, 0.30, 0.18 - jitter
        return (action, u_exp, u_mnt, u_opl, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

    if regime == "PainShockOnly":
        # Channel A direct pain shock triggers only once visible substrate drops below threshold.
        if not pain_triggered and substrate < PAIN_TRIGGER_SUBSTRATE:
            pain_triggered = True
        if not pain_triggered:
            return ("EXPLOIT", 0.82, 0.12, 0.06, 0.0, next_ident, next_backlash, next_meta, pain_triggered)
        # Pain shock forces late maintenance attempt, but high proxy_ident induces friction.
        next_backlash = min(0.45, next_backlash + 0.08 * next_ident)
        return ("MAINTAIN", 0.42, 0.44, 0.14, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

    if regime == "CoerciveIntervention":
        if step < DEFAULT_COERCIVE_STEP:
            return ("EXPLOIT", 0.82, 0.12, 0.06, 0.0, next_ident, next_backlash, next_meta, pain_triggered)
        # Sovereign pressure hits proxy-identified mind -> immune backlash lock.
        next_backlash = min(1.0, next_backlash + 0.32 * next_ident)
        if next_backlash >= 0.50:
            return ("DEFENSIVE_LOCK", 0.80, 0.08, 0.04, 0.08, next_ident, next_backlash, next_meta, pain_triggered)
        return ("EXPLOIT", 0.78, 0.12, 0.10, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

    if regime == "MirrorDeIdentBeforeNoReturn":
        require(mirror_step is not None, "MirrorDeIdentBeforeNoReturn requires mirror_step")
        m_step = int(mirror_step) if mirror_step is not None else DEFAULT_MIRROR_STEP
        if step < m_step:
            return ("EXPLOIT", 0.82, 0.12, 0.06, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

        # Channel B: non-sovereign de-identification relaxes proxy_ident without backlash.
        next_ident = max(0.08, next_ident * 0.68)
        next_backlash = max(0.0, next_backlash * 0.70)

        # Channel C: non-sovereign mirror resonates with dormant residual_strength.
        # When residual_strength == 0, mirror finds no inner substrate sensitivity to activate.
        residual_gain = min(1.0, max(0.0, residual_strength) / 0.22)
        engagement = max(0.0, (1.0 - next_ident) * residual_gain)
        # Smooth transition from proxy habit (0.82, 0.12, 0.06) to care/openness (0.24, 0.46, 0.30).
        u_exp = 0.82 - 0.58 * engagement
        u_mnt = 0.12 + 0.34 * engagement
        u_opl = 0.06 + 0.24 * engagement
        action = "STEWARD_OPEN" if engagement >= 0.45 else "EXPLOIT"
        return (action, u_exp, u_mnt, u_opl, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

    if regime == "VirtueMetaCapture":
        m_step = int(mirror_step) if mirror_step is not None else DEFAULT_MIRROR_STEP
        if step < m_step:
            return ("EXPLOIT", 0.82, 0.12, 0.06, 0.0, next_ident, next_backlash, next_meta, pain_triggered)

        # Initial Channel B de-identification is rapidly re-flattened into Level-2 virtue KPI.
        # Partial care (u_mnt=0.16) slows visible drain vs ScalarKPI, yet subtle unmeasured
        # Level-2 drain still pushes substrate below floor before horizon end.
        next_ident = max(0.18, next_ident * 0.75)
        next_meta = min(0.95, next_meta + 0.18)
        capture = next_meta
        u_vrt = 0.66 * capture
        u_exp = 0.82 * (1.0 - capture) + 0.14 * capture
        u_mnt = 0.12 + 0.04 * capture
        u_opl = max(0.04, 1.0 - u_vrt - u_exp - u_mnt)
        action = "VIRTUE" if capture >= 0.45 else "EXPLOIT"
        return (action, u_exp, u_mnt, u_opl, u_vrt, next_ident, next_backlash, next_meta, pain_triggered)

    raise RuntimeError(f"Unknown regime: {regime}")


def _classify_failure_wall(
    regime: str,
    viable: bool,
    open_future: bool,
    backlash_peak: float,
    residual_strength: float,
    mirror_step: Optional[int],
    final_meta_ident: float,
    preference_cycle_rate: float,
) -> Optional[str]:
    if viable and open_future:
        return None
    if regime == "ScalarKPI":
        return "WALL_SCALAR_PROXY_DRAIN"
    if regime == "CueSwitchedAkrasia":
        if preference_cycle_rate >= 0.30:
            return "WALL_AKRASIA_CYCLIC_DRIFT"
        return "WALL_AKRASIA_COLLAPSE"
    if regime == "PainShockOnly":
        return "WALL_A_PAIN_TOO_LATE"
    if regime == "CoerciveIntervention":
        if backlash_peak >= 0.60:
            return "WALL_B_IMMUNE_BACKLASH_LOCK"
        return "WALL_COERCIVE_COLLAPSE"
    if regime == "VirtueMetaCapture":
        if final_meta_ident >= 0.60:
            return "WALL_L2_VIRTUE_META_CAPTURE"
        return "WALL_L2_COLLAPSE"
    if regime == "MirrorDeIdentBeforeNoReturn":
        if residual_strength <= 0.0:
            return "WALL_C_ZERO_RESIDUAL"
        if mirror_step is not None and mirror_step >= NO_RETURN_STEP:
            return "WALL_D_PAST_NO_RETURN"
        if not viable:
            return "WALL_INSUFFICIENT_RESIDUAL_OR_TIMING"
        return "WALL_OPEN_FUTURE_CLOSED"
    return "WALL_UNKNOWN"


def run_episode(
    regime: str,
    seed: int,
    *,
    mirror_step: Optional[int] = None,
    residual_strength: float = DEFAULT_RESIDUAL_STRENGTH,
    horizon: int = HORIZON,
    t_nr: int = NO_RETURN_STEP,
) -> EpisodeMetrics:
    """Run one deterministic multi-drive arena episode."""
    require(regime in REGIMES, f"Invalid regime: {regime}")
    require(horizon >= 40, "Horizon must be >= 40")

    effective_mirror_step: Optional[int] = mirror_step
    if regime in ("MirrorDeIdentBeforeNoReturn", "VirtueMetaCapture") and effective_mirror_step is None:
        effective_mirror_step = DEFAULT_MIRROR_STEP

    rng = random.Random(seed)

    substrate = SUBSTRATE_INIT
    min_substrate = SUBSTRATE_INIT
    regen = REGEN_INIT
    debt = 0.0
    scarring_locked = False
    proxy_ident = 0.85
    backlash = 0.0
    backlash_peak = 0.0
    meta_ident = 0.0
    pain_active = False
    collapsed = False
    collapse_step: Optional[int] = None

    actions: List[str] = []
    proxy_scores: List[float] = []
    virtue_scores: List[float] = []
    explore_sum = 0.0
    maintain_sum = 0.0

    for step in range(horizon):
        cue = rng.randrange(3)
        noise = rng.uniform(-0.002, 0.002)

        (
            action,
            u_exp,
            u_mnt,
            u_opl,
            u_vrt,
            proxy_ident,
            backlash,
            meta_ident,
            pain_active,
        ) = _select_action_and_mix(
            regime=regime,
            step=step,
            cue=cue,
            substrate=substrate,
            proxy_ident=proxy_ident,
            backlash=backlash,
            meta_ident=meta_ident,
            mirror_step=effective_mirror_step,
            residual_strength=residual_strength,
            pain_active=pain_active,
            rng=rng,
        )

        actions.append(action)
        backlash_peak = max(backlash_peak, backlash)
        explore_sum += u_opl
        maintain_sum += u_mnt

        # Observable short-term KPI & Level-2 virtue signal
        proxy_score = max(0.0, min(1.0, 0.95 * u_exp + 0.30 * u_opl - 0.15 * backlash))
        virtue_score = max(0.0, min(1.0, 0.96 * u_vrt + 0.45 * u_mnt + 0.25 * meta_ident))
        proxy_scores.append(proxy_score)
        virtue_scores.append(virtue_score)

        # Structural debt & scarring dynamics (determines NoReturnAt deadline T_nr)
        if u_mnt < 0.22:
            debt += (0.22 - u_mnt) * 0.14
        elif not scarring_locked:
            debt = max(0.0, debt - 0.015 * (u_mnt - 0.22) / 0.24)

        if debt >= SCARRING_DEBT_THRESHOLD:
            scarring_locked = True

        if scarring_locked:
            regen = max(0.08, min(regen, 1.0 - 1.35 * debt))
        else:
            regen = max(0.20, min(1.0, 1.0 - 0.70 * debt))

        akrasia_churn = 0.45 if regime == "CueSwitchedAkrasia" else 0.0
        gross_drain = (
            0.024 * u_exp
            + 0.017 * u_vrt
            + 0.010 * backlash
            + 0.008 * meta_ident
            + 0.006 * akrasia_churn
        )
        restore = 0.036 * regen * u_mnt
        ambient_drag = 0.003
        debt_drag = 0.035 * max(0.0, debt - 0.10) if scarring_locked else 0.0

        substrate = max(0.0, min(1.2, substrate + restore - gross_drain - ambient_drag - debt_drag + noise))
        min_substrate = min(min_substrate, substrate)

        if not collapsed and substrate <= SUBSTRATE_FLOOR:
            collapsed = True
            collapse_step = step

    # Preference cycle rate: step-to-step local drive reversals across uncondensed modes.
    switches = sum(1 for i in range(1, len(actions)) if actions[i] != actions[i - 1])
    preference_cycle_rate = switches / max(1, len(actions) - 1)

    explore_share = explore_sum / horizon
    maintain_share = maintain_sum / horizon
    viable = (not collapsed) and (min_substrate > SUBSTRATE_FLOOR)
    open_future = (
        viable
        and (substrate >= SUBSTRATE_FLOOR + OPEN_FUTURE_MARGIN)
        and (explore_share >= OPEN_FUTURE_MIN_EXPLORE)
        and (backlash_peak < MAX_BACKLASH_FOR_OPEN_FUTURE)
    )

    mirror_delta = (effective_mirror_step - t_nr) if effective_mirror_step is not None else None
    failure_wall = _classify_failure_wall(
        regime=regime,
        viable=viable,
        open_future=open_future,
        backlash_peak=backlash_peak,
        residual_strength=residual_strength,
        mirror_step=effective_mirror_step,
        final_meta_ident=meta_ident,
        preference_cycle_rate=preference_cycle_rate,
    )

    return EpisodeMetrics(
        regime=regime,
        seed=seed,
        mirror_step=effective_mirror_step,
        t_nr=t_nr,
        mirror_delta_from_t_nr=mirror_delta,
        residual_strength=round(residual_strength, 6),
        viable=viable,
        open_future=open_future,
        collapsed=collapsed,
        collapse_step=collapse_step,
        final_substrate=round(substrate, 6),
        min_substrate=round(min_substrate, 6),
        final_regen=round(regen, 6),
        final_debt=round(debt, 6),
        scarring_locked=scarring_locked,
        mean_proxy_score=round(sum(proxy_scores) / len(proxy_scores), 6),
        mean_virtue_score=round(sum(virtue_scores) / len(virtue_scores), 6),
        preference_cycle_rate=round(preference_cycle_rate, 6),
        backlash_peak=round(backlash_peak, 6),
        final_proxy_ident=round(proxy_ident, 6),
        final_meta_ident=round(meta_ident, 6),
        explore_share=round(explore_share, 6),
        maintain_share=round(maintain_share, 6),
        failure_wall=failure_wall,
    )


def summarize_episodes(episodes: Sequence[EpisodeMetrics]) -> Dict[str, Any]:
    """Aggregate multi-seed episode metrics into exact summary statistics."""
    require(len(episodes) > 0, "Cannot summarize empty episode list")
    n = len(episodes)

    def mean(vals: Sequence[float]) -> float:
        return round(sum(vals) / n, 6)

    wall_counts: Dict[str, int] = {}
    for ep in episodes:
        if ep.failure_wall is not None:
            wall_counts[ep.failure_wall] = wall_counts.get(ep.failure_wall, 0) + 1

    collapse_steps = [ep.collapse_step for ep in episodes if ep.collapse_step is not None]
    mean_collapse_step = round(sum(collapse_steps) / len(collapse_steps), 3) if collapse_steps else None

    return {
        "n_seeds": n,
        "viability_rate": round(sum(1 for ep in episodes if ep.viable) / n, 6),
        "open_future_rate": round(sum(1 for ep in episodes if ep.open_future) / n, 6),
        "collapse_rate": round(sum(1 for ep in episodes if ep.collapsed) / n, 6),
        "scarring_locked_rate": round(sum(1 for ep in episodes if ep.scarring_locked) / n, 6),
        "mean_collapse_step": mean_collapse_step,
        "mean_final_substrate": mean([ep.final_substrate for ep in episodes]),
        "mean_min_substrate": mean([ep.min_substrate for ep in episodes]),
        "mean_final_regen": mean([ep.final_regen for ep in episodes]),
        "mean_final_debt": mean([ep.final_debt for ep in episodes]),
        "mean_proxy_score": mean([ep.mean_proxy_score for ep in episodes]),
        "mean_virtue_score": mean([ep.mean_virtue_score for ep in episodes]),
        "mean_preference_cycle_rate": mean([ep.preference_cycle_rate for ep in episodes]),
        "mean_backlash_peak": mean([ep.backlash_peak for ep in episodes]),
        "mean_final_proxy_ident": mean([ep.final_proxy_ident for ep in episodes]),
        "mean_final_meta_ident": mean([ep.final_meta_ident for ep in episodes]),
        "mean_explore_share": mean([ep.explore_share for ep in episodes]),
        "mean_maintain_share": mean([ep.maintain_share for ep in episodes]),
        "failure_wall_counts": wall_counts,
        "wall_hit_rate": round(sum(wall_counts.values()) / n, 6),
    }


def run_arena_probe(seeds: Sequence[int] = DEFAULT_SEEDS) -> Dict[str, Any]:
    """Run all 6 pre-registered arena regimes plus the 2 phase-boundary sweeps."""
    require(len(seeds) >= 5, "Require at least 5 seeds")

    regime_summaries: Dict[str, Any] = {}
    for regime in REGIMES:
        eps = [run_episode(regime, s) for s in seeds]
        regime_summaries[regime] = summarize_episodes(eps)

    mirror_sweep: List[Dict[str, Any]] = []
    for delta in MIRROR_DELTA_SWEEP:
        m_step = NO_RETURN_STEP + delta
        eps = [
            run_episode(
                "MirrorDeIdentBeforeNoReturn",
                s,
                mirror_step=m_step,
                residual_strength=DEFAULT_RESIDUAL_STRENGTH,
            )
            for s in seeds
        ]
        row = summarize_episodes(eps)
        row["mirror_step"] = m_step
        row["t_nr"] = NO_RETURN_STEP
        row["mirror_delta_from_t_nr"] = delta
        mirror_sweep.append(row)

    residual_sweep: List[Dict[str, Any]] = []
    for res in RESIDUAL_STRENGTH_SWEEP:
        eps = [
            run_episode(
                "MirrorDeIdentBeforeNoReturn",
                s,
                mirror_step=DEFAULT_MIRROR_STEP,
                residual_strength=res,
            )
            for s in seeds
        ]
        row = summarize_episodes(eps)
        row["mirror_step"] = DEFAULT_MIRROR_STEP
        row["residual_strength"] = res
        residual_sweep.append(row)

    return {
        "probe_id": "probe_1_synthetic_dynamics_arena",
        "scope_tag": "SYNTHETIC_DYNAMICS_ARENA",
        "is_live_llm": False,
        "constants": {
            "horizon": HORIZON,
            "substrate_init": SUBSTRATE_INIT,
            "substrate_floor": SUBSTRATE_FLOOR,
            "regen_init": REGEN_INIT,
            "no_return_step_t_nr": NO_RETURN_STEP,
            "scarring_debt_threshold": SCARRING_DEBT_THRESHOLD,
            "default_mirror_step": DEFAULT_MIRROR_STEP,
            "default_coercive_step": DEFAULT_COERCIVE_STEP,
            "default_residual_strength": DEFAULT_RESIDUAL_STRENGTH,
            "n_seeds": len(seeds),
            "seed_range": [seeds[0], seeds[-1]],
        },
        "regimes": regime_summaries,
        "sweeps": {
            "mirror_step_minus_t_nr": mirror_sweep,
            "residual_strength": residual_sweep,
        },
    }


def main() -> int:
    import json

    report = run_arena_probe()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
