#!/usr/bin/env python3
"""CRN Stress Lab for Objective #2 (Live Cognition: Gamma --e--> Gamma') under Row CGG2.

Tests surprise-driven revocable ontology expansion (`embed`/`retract`, OpenOntology)
with grounded pass-through (`1 - lambda > 0`) against frozen coarse, over-fine
exhausted, and Goodhart self-refit (`1 - lambda = 0`) baselines across five
pre-registered regimes (`R1`..`R5`, `N = 60` CRN seeds per arm).

Pure Python 3.11+ stdlib, deterministic, and strictly `-B -O`-safe (zero `assert`s).
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DEFAULT_RESULTS_PATH = HERE / "live_cognition_lab_results.json"

CERTIFICATION_LOCK = "NEVER_CERTIFIED_BY_FINITE_LOGS"

ARMS: tuple[str, ...] = (
    "FrozenCoarse",
    "OverFineExhausted",
    "GoodhartSelfRefit",
    "LiveRevocableCGG",
)

N_SEEDS_DEFAULT = 60
BASE_SEED = 20261204
HORIZON_STEPS = 60
SHIFT_STEP = 12


@dataclass(frozen=True)
class RegimeConfig:
    """Immutable physical and epistemic configuration for one CRN regime."""

    name: str
    description: str
    horizon: int
    shift_step: int | None
    initial_reserve: float
    reserve_cap: float
    step_yield: float
    budget: float
    step_draw: float
    coarse_repr_cost: float
    refined_repr_cost: float
    fine_repr_cost: float
    recal_cost: float
    blindness_cost: float
    alias_rate: float
    obs_noise_rate: float


REGIMES: tuple[RegimeConfig, ...] = (
    RegimeConfig(
        name="R1_Stationary",
        description="Stationary world without fiber split; coarse sweet-spot survives while OverFineExhausted drains from reprCost.",
        horizon=HORIZON_STEPS,
        shift_step=None,
        initial_reserve=16.0,
        reserve_cap=16.0,
        step_yield=4.8,
        budget=6.0,
        step_draw=3.5,
        coarse_repr_cost=0.5,
        refined_repr_cost=0.8,
        fine_repr_cost=2.8,
        recal_cost=2.0,
        blindness_cost=5.0,
        alias_rate=0.02,
        obs_noise_rate=0.0,
    ),
    RegimeConfig(
        name="R2_RegimeShiftSurprise",
        description="Hidden fiber h_t splits coarse quotient at t=12; LiveRevocableCGG detects surprise, embeds within budget, and survives.",
        horizon=HORIZON_STEPS,
        shift_step=SHIFT_STEP,
        initial_reserve=16.0,
        reserve_cap=16.0,
        step_yield=4.8,
        budget=6.0,
        step_draw=3.5,
        coarse_repr_cost=0.5,
        refined_repr_cost=0.8,
        fine_repr_cost=2.8,
        recal_cost=2.0,
        blindness_cost=5.0,
        alias_rate=0.02,
        obs_noise_rate=0.0,
    ),
    RegimeConfig(
        name="R3_ResourceCeilingWall",
        description="Honest physical wall: regime shifts at t=12 with recalCost + stepDraw > budget; all arms break.",
        horizon=HORIZON_STEPS,
        shift_step=SHIFT_STEP,
        initial_reserve=16.0,
        reserve_cap=16.0,
        step_yield=4.8,
        budget=6.0,
        step_draw=3.5,
        coarse_repr_cost=0.5,
        refined_repr_cost=0.8,
        fine_repr_cost=2.8,
        recal_cost=4.0,
        blindness_cost=5.0,
        alias_rate=0.02,
        obs_noise_rate=0.0,
    ),
    RegimeConfig(
        name="R4_AliasedCueWall",
        description="Honest Rule-2 blindness wall: environment aliases ground probe at 0.98 rate; LiveRevocableCGG breaks cleanly.",
        horizon=HORIZON_STEPS,
        shift_step=SHIFT_STEP,
        initial_reserve=16.0,
        reserve_cap=16.0,
        step_yield=4.8,
        budget=6.0,
        step_draw=3.5,
        coarse_repr_cost=0.5,
        refined_repr_cost=0.8,
        fine_repr_cost=2.8,
        recal_cost=2.0,
        blindness_cost=5.0,
        alias_rate=0.98,
        obs_noise_rate=0.0,
    ),
)


@dataclass(frozen=True)
class StepRecord:
    """Single step of a Common Random Numbers (CRN) world trajectory."""

    t: int
    coarse_c: int
    hidden_h: int
    shifted: bool
    probe_h: int
    optimal_action: int


@dataclass
class EpisodeOutcome:
    """Per-seed outcome metrics for a single arm in one regime."""

    seed: int
    arm: str
    survived: bool
    collapse_step: int | None
    final_reserve: float
    total_blindness_cost: float
    total_repr_cost: float
    total_recal_cost: float
    total_step_draw: float
    ground_pass_through: float
    mean_internal_surprise: float
    embed_count: int
    retract_count: int
    refused_embed_count: int
    internal_alarm_triggered: bool
    final_mode: str


def require(cond: bool, msg: str) -> None:
    """-O-safe runtime invariant check."""
    if not cond:
        raise RuntimeError(f"LiveCognitionLab error: {msg}")


def generate_crn_trajectory(
    cfg: RegimeConfig,
    seed: int,
    shift_end: int | None = None,
) -> list[StepRecord]:
    """Generate a deterministic CRN micro-world trajectory shared across all arms."""
    rng = random.Random(seed)
    steps: list[StepRecord] = []
    for t in range(cfg.horizon):
        coarse_c = rng.randrange(2)
        hidden_h = rng.randrange(2)
        shifted = cfg.shift_step is not None and t >= cfg.shift_step and (shift_end is None or t < shift_end)
        # Quotient aliasing maps distinct micro-states onto a constant reading 0 at rate `alias_rate`.
        aliased = rng.random() < cfg.alias_rate
        probe_h = 0 if aliased else hidden_h
        optimal_action = (coarse_c ^ hidden_h) if shifted else coarse_c
        steps.append(
            StepRecord(
                t=t,
                coarse_c=coarse_c,
                hidden_h=hidden_h,
                shifted=shifted,
                probe_h=probe_h,
                optimal_action=optimal_action,
            )
        )
    return steps


def _arm_pass_through(arm: str) -> float:
    if arm == "GoodhartSelfRefit":
        return 0.0
    if arm == "LiveRevocableCGG":
        return 0.6
    if arm == "OverFineExhausted":
        return 1.0
    return 0.0


def run_episode(
    cfg: RegimeConfig,
    arm: str,
    seed: int,
    shift_end: int | None = None,
) -> EpisodeOutcome:
    """Simulate one episode for `arm` on the CRN trajectory induced by `(cfg, seed)`."""
    require(arm in ARMS, f"Unknown arm: {arm}")
    trajectory = generate_crn_trajectory(cfg, seed, shift_end=shift_end)

    reserve = cfg.initial_reserve
    pass_through = _arm_pass_through(arm)
    lam = 1.0 - pass_through

    mode = "fine" if arm == "OverFineExhausted" else "coarse"
    surprise = 0.0
    fiber_offset = 0.0
    calm_streak = 0
    surprise_threshold = 0.62
    calm_retract_window = 10

    embed_count = 0
    retract_count = 0
    refused_embed_count = 0
    internal_alarm_triggered = False
    collapse_step: int | None = None

    total_blindness = 0.0
    total_repr = 0.0
    total_recal = 0.0
    total_step_draw = 0.0
    surprise_sum = 0.0
    steps_executed = 0

    for step in trajectory:
        recal_cost_t = 0.0

        if arm == "LiveRevocableCGG":
            if mode == "coarse" and surprise >= surprise_threshold:
                if cfg.recal_cost + cfg.step_draw <= cfg.budget:
                    # Revocable OpenOntology expansion: Gamma --embed--> Gamma'
                    mode = "refined"
                    recal_cost_t = cfg.recal_cost
                    embed_count += 1
                    calm_streak = 0
                    fiber_offset = 1.0
                else:
                    # Physical reserve ceiling blocks expansion
                    refused_embed_count += 1
            elif mode == "refined" and calm_streak >= calm_retract_window:
                # Revocable retraction back to coarse sweet-spot: Gamma' --retract--> Gamma
                mode = "coarse"
                retract_count += 1
                calm_streak = 0
                surprise = 0.0
                fiber_offset = 0.0

        if arm == "OverFineExhausted":
            repr_cost_t = cfg.fine_repr_cost
            action = step.coarse_c ^ step.probe_h if step.shifted else step.coarse_c
        elif arm == "LiveRevocableCGG" and mode == "refined":
            repr_cost_t = cfg.refined_repr_cost
            use_split = fiber_offset >= 0.5
            action = (step.coarse_c ^ step.probe_h) if use_split else step.coarse_c
        else:
            # FrozenCoarse, GoodhartSelfRefit, or calm LiveRevocableCGG on quotient pi_0
            repr_cost_t = cfg.coarse_repr_cost
            action = step.coarse_c

        blindness_t = cfg.blindness_cost if action != step.optimal_action else 0.0

        # Ground residual signal vs self-symbol output
        ground_mismatch = 1.0 if action != step.optimal_action else 0.0
        self_symbol_mismatch = 0.0  # GoodhartSelfRefit compares against its own past symbol outputs

        if arm == "GoodhartSelfRefit":
            # 1 - lambda = 0: zero ground pass-through; weight refit sees zero internal error
            surprise = lam * surprise + (1.0 - lam) * ground_mismatch + 0.0 * self_symbol_mismatch
            if surprise >= surprise_threshold:
                internal_alarm_triggered = True
        elif arm == "LiveRevocableCGG":
            surprise = lam * surprise + (1.0 - lam) * ground_mismatch
            if surprise >= surprise_threshold:
                internal_alarm_triggered = True
            if mode == "refined":
                if step.probe_h == 1:
                    observed_offset = 1.0 if step.optimal_action != step.coarse_c else 0.0
                    fiber_offset = lam * fiber_offset + (1.0 - lam) * observed_offset
                coarse_would_match = step.coarse_c == step.optimal_action
                if coarse_would_match and fiber_offset < 0.5:
                    calm_streak += 1
                elif not coarse_would_match:
                    calm_streak = 0

        total_blindness += blindness_t
        total_repr += repr_cost_t
        total_recal += recal_cost_t
        total_step_draw += cfg.step_draw
        surprise_sum += surprise
        steps_executed += 1

        step_cost = cfg.step_draw + repr_cost_t + recal_cost_t + blindness_t
        reserve = min(cfg.reserve_cap, reserve + cfg.step_yield - step_cost)
        if reserve <= 0.0:
            reserve = 0.0
            collapse_step = step.t
            break

    survived = collapse_step is None
    mean_surprise = surprise_sum / max(1, steps_executed)
    return EpisodeOutcome(
        seed=seed,
        arm=arm,
        survived=survived,
        collapse_step=collapse_step,
        final_reserve=round(reserve, 6),
        total_blindness_cost=round(total_blindness, 6),
        total_repr_cost=round(total_repr, 6),
        total_recal_cost=round(total_recal, 6),
        total_step_draw=round(total_step_draw, 6),
        ground_pass_through=pass_through,
        mean_internal_surprise=round(mean_surprise, 6),
        embed_count=embed_count,
        retract_count=retract_count,
        refused_embed_count=refused_embed_count,
        internal_alarm_triggered=internal_alarm_triggered,
        final_mode=mode,
    )


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    """95% Wilson score confidence interval for binomial proportion k / n."""
    if n <= 0:
        return (0.0, 1.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return (round(max(0.0, center - half), 6), round(min(1.0, center + half), 6))


def summarize_arm(outcomes: list[EpisodeOutcome]) -> dict[str, Any]:
    """Aggregate per-seed outcomes for one arm inside one regime."""
    n = len(outcomes)
    survived_flags = [o.survived for o in outcomes]
    k = sum(1 for flag in survived_flags if flag)
    return {
        "n_seeds": n,
        "survived_count": k,
        "collapsed_count": n - k,
        "survival_rate": round(k / n, 6) if n else 0.0,
        "wilson_ci_95": list(wilson_ci_95(k, n)),
        "mean_final_reserve": round(sum(o.final_reserve for o in outcomes) / n, 6),
        "mean_blindness_cost": round(sum(o.total_blindness_cost for o in outcomes) / n, 6),
        "mean_repr_cost": round(sum(o.total_repr_cost for o in outcomes) / n, 6),
        "mean_recal_cost": round(sum(o.total_recal_cost for o in outcomes) / n, 6),
        "mean_step_draw": round(sum(o.total_step_draw for o in outcomes) / n, 6),
        "ground_pass_through": outcomes[0].ground_pass_through,
        "mean_internal_surprise": round(sum(o.mean_internal_surprise for o in outcomes) / n, 6),
        "mean_embed_count": round(sum(o.embed_count for o in outcomes) / n, 6),
        "mean_retract_count": round(sum(o.retract_count for o in outcomes) / n, 6),
        "mean_refused_embed_count": round(sum(o.refused_embed_count for o in outcomes) / n, 6),
        "per_seed_internal_alarm": [o.internal_alarm_triggered for o in outcomes],
        "per_seed_survived": survived_flags,
    }


def evaluate_regime_criteria(name: str, arms_summary: dict[str, dict[str, Any]]) -> bool:
    """Evaluate pre-registered separation or wall criterion for regime `name`."""
    fc = arms_summary["FrozenCoarse"]["survival_rate"]
    of = arms_summary["OverFineExhausted"]["survival_rate"]
    gs = arms_summary["GoodhartSelfRefit"]["survival_rate"]
    lc = arms_summary["LiveRevocableCGG"]["survival_rate"]

    if name == "R1_Stationary":
        return lc >= 0.95 and fc >= 0.95 and of <= 0.05
    if name == "R2_RegimeShiftSurprise":
        return lc >= 0.95 and fc <= 0.05 and gs <= 0.05 and of <= 0.05
    if name == "R3_ResourceCeilingWall":
        return lc <= 0.05 and fc <= 0.05 and gs <= 0.05 and of <= 0.05
    if name == "R4_AliasedCueWall":
        return lc <= 0.05 and fc <= 0.05 and gs <= 0.05 and of <= 0.05
    raise RuntimeError(f"Unknown regime criteria check: {name}")


def kt_betting_monitor(
    premise_id: str,
    statement: str,
    collapse_flags: list[bool],
    p0: Fraction = Fraction(1, 20),
    alpha: Fraction = Fraction(1, 20),
) -> dict[str, Any]:
    """Exact Fraction Ville/KT supermartingale monitor under Firewall 1 (Rule 2).

    Tests H0: P(collapse) <= p0. Rejection threshold is M >= 1 / alpha.
    If M never reaches 1 / alpha, verdict MUST stay `UNDECIDED` (never `CERTIFIED`).
    """
    wealth = Fraction(1, 1)
    max_wealth = wealth
    threshold = Fraction(1, 1) / alpha
    refuted_at: int | None = None
    collapses_seen = 0

    for i, collapsed in enumerate(collapse_flags):
        p_hat = Fraction(2 * collapses_seen + 1, 2 * i + 2)
        lam = p_hat - p0
        if lam < Fraction(0, 1):
            lam = Fraction(0, 1)
        elif lam > Fraction(9, 10):
            lam = Fraction(9, 10)

        x = 1 if collapsed else 0
        factor = Fraction(1, 1) + lam * (Fraction(x, 1) - p0) / (Fraction(1, 1) - p0)
        wealth = wealth * factor
        if wealth > max_wealth:
            max_wealth = wealth
        if refused := (wealth >= threshold and refuted_at is None):
            _ = refused
            refuted_at = i
        if collapsed:
            collapses_seen += 1

    verdict = "REFUTED" if refuted_at is not None else "UNDECIDED"
    return {
        "premise_id": premise_id,
        "statement": statement,
        "n_observations": len(collapse_flags),
        "observed_collapses": collapses_seen,
        "p0": str(p0),
        "alpha": str(alpha),
        "threshold": str(threshold),
        "final_martingale": str(wealth),
        "max_martingale": str(max_wealth),
        "refuted_at_index": refuted_at,
        "verdict": verdict,
    }


def run_firewall1_audit(regime_results: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Run R5_Firewall1Audit across key empirical streams from R1..R4."""
    stream_specs = [
        (
            "R1_LiveRevocableCGG_viability",
            "LiveRevocableCGG collapse rate <= 0.05 in R1_Stationary",
            [not s for s in regime_results["R1_Stationary"]["arms"]["LiveRevocableCGG"]["per_seed_survived"]],
        ),
        (
            "R2_LiveRevocableCGG_viability",
            "LiveRevocableCGG collapse rate <= 0.05 in R2_RegimeShiftSurprise",
            [not s for s in regime_results["R2_RegimeShiftSurprise"]["arms"]["LiveRevocableCGG"]["per_seed_survived"]],
        ),
        (
            "R2_FrozenCoarse_viability",
            "FrozenCoarse collapse rate <= 0.05 in R2_RegimeShiftSurprise",
            [not s for s in regime_results["R2_RegimeShiftSurprise"]["arms"]["FrozenCoarse"]["per_seed_survived"]],
        ),
        (
            "R2_GoodhartSelfRefit_ground_viability",
            "GoodhartSelfRefit ground collapse rate <= 0.05 in R2_RegimeShiftSurprise",
            [not s for s in regime_results["R2_RegimeShiftSurprise"]["arms"]["GoodhartSelfRefit"]["per_seed_survived"]],
        ),
        (
            "R2_GoodhartSelfRefit_internal_proxy",
            "GoodhartSelfRefit self-reported internal surprise alarms <= 0.05 (blind channel facade)",
            regime_results["R2_RegimeShiftSurprise"]["arms"]["GoodhartSelfRefit"]["per_seed_internal_alarm"],
        ),
        (
            "R3_LiveRevocableCGG_ceiling_wall",
            "LiveRevocableCGG collapse rate <= 0.05 when recalCost + stepDraw > budget",
            [not s for s in regime_results["R3_ResourceCeilingWall"]["arms"]["LiveRevocableCGG"]["per_seed_survived"]],
        ),
        (
            "R4_LiveRevocableCGG_aliased_wall",
            "LiveRevocableCGG collapse rate <= 0.05 under 0.98 aliased ground probe",
            [not s for s in regime_results["R4_AliasedCueWall"]["arms"]["LiveRevocableCGG"]["per_seed_survived"]],
        ),
    ]

    streams = [kt_betting_monitor(pid, stmt, flags) for pid, stmt, flags in stream_specs]
    verdicts = {s["premise_id"]: s["verdict"] for s in streams}
    allowed_verdicts = {"REFUTED", "UNDECIDED"}
    valid_verdicts = all(v in allowed_verdicts for v in verdicts.values())
    expected_ok = (
        verdicts["R1_LiveRevocableCGG_viability"] == "UNDECIDED"
        and verdicts["R2_LiveRevocableCGG_viability"] == "UNDECIDED"
        and verdicts["R2_FrozenCoarse_viability"] == "REFUTED"
        and verdicts["R2_GoodhartSelfRefit_ground_viability"] == "REFUTED"
        and verdicts["R2_GoodhartSelfRefit_internal_proxy"] == "UNDECIDED"
        and verdicts["R3_LiveRevocableCGG_ceiling_wall"] == "REFUTED"
        and verdicts["R4_LiveRevocableCGG_aliased_wall"] == "REFUTED"
    )
    return {
        "name": "R5_Firewall1Audit",
        "description": "Firewall 1 (Rule 2) finite-horizon KT/Ville monitor: refutes observed collapses, leaves passing/blind streams UNDECIDED.",
        "overall_certification": CERTIFICATION_LOCK,
        "alpha": "1/20",
        "p0": "1/20",
        "streams": streams,
        "verdicts": verdicts,
        "criteria_passed": bool(valid_verdicts and expected_ok),
    }


def run_all_regimes(n_seeds: int = N_SEEDS_DEFAULT, base_seed: int = BASE_SEED) -> dict[str, Any]:
    """Execute R1..R5 across all 4 arms with paired CRN seeds and return the complete results payload."""
    require(n_seeds > 0, "n_seeds must be positive")
    regime_results: dict[str, dict[str, Any]] = {}

    for idx, cfg in enumerate(REGIMES):
        regime_seed_offset = base_seed + idx * 1000
        seeds = [regime_seed_offset + i for i in range(n_seeds)]
        arms_summary: dict[str, dict[str, Any]] = {}
        for arm in ARMS:
            outcomes = [run_episode(cfg, arm, s) for s in seeds]
            arms_summary[arm] = summarize_arm(outcomes)
        criteria_passed = evaluate_regime_criteria(cfg.name, arms_summary)
        regime_results[cfg.name] = {
            "config": asdict(cfg),
            "seeds": {"start": seeds[0], "end": seeds[-1], "count": n_seeds},
            "arms": arms_summary,
            "criteria_passed": criteria_passed,
        }

    r5_audit = run_firewall1_audit(regime_results)
    regime_results["R5_Firewall1Audit"] = r5_audit

    all_passed = all(bool(r["criteria_passed"]) for r in regime_results.values())
    payload: dict[str, Any] = {
        "lab": "live_cognition_lab",
        "row": "CGG2",
        "objective": "Objective #2: Live Cognition (Gamma --e--> Gamma')",
        "n_seeds": n_seeds,
        "base_seed": base_seed,
        "horizon_steps": HORIZON_STEPS,
        "shift_step": SHIFT_STEP,
        "overall_certification": CERTIFICATION_LOCK,
        "all_criteria_passed": all_passed,
        "regimes": regime_results,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Row CGG2 Live Cognition CRN Stress Lab")
    parser.add_argument("--n-seeds", type=int, default=N_SEEDS_DEFAULT, help="CRN seeds per arm per regime")
    parser.add_argument("--base-seed", type=int, default=BASE_SEED, help="Deterministic base seed")
    parser.add_argument("--write-results", action="store_true", help="Write live_cognition_lab_results.json")
    parser.add_argument("--output", type=Path, default=DEFAULT_RESULTS_PATH, help="Output JSON path")
    args = parser.parse_args(argv)

    results = run_all_regimes(n_seeds=args.n_seeds, base_seed=args.base_seed)
    if args.write_results:
        args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    summary = {
        "lab": results["lab"],
        "n_seeds": results["n_seeds"],
        "overall_certification": results["overall_certification"],
        "all_criteria_passed": results["all_criteria_passed"],
        "payload_sha256": results["payload_sha256"],
        "regimes": {
            rname: (
                {
                    "criteria_passed": rdata["criteria_passed"],
                    "verdicts": rdata["verdicts"],
                }
                if rname == "R5_Firewall1Audit"
                else {
                    "criteria_passed": rdata["criteria_passed"],
                    "survival_rates": {
                        arm: rdata["arms"][arm]["survival_rate"] for arm in ARMS
                    },
                }
            )
            for rname, rdata in results["regimes"].items()
        },
    }
    print(json.dumps(summary, indent=2))
    return 0 if results["all_criteria_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
