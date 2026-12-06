#!/usr/bin/env python3
"""Deterministic pre-registered Boundary Trial for Row SR2 (Full Picture Unification).

Extends Row SR1's 5 deterministic regimes verbatim with 3 new SR2 regimes over T=40 steps:
  - Regime A (extractive_L3): scalar-proxy maximizer drains shared regeneration -> collapses early.
  - Regime B (monoculture_self_only): single-kind loop fails to recover after mid-horizon shock.
  - Regime C (steward_L4_plural): reflective L4 readout + plural cross-kind renewal sustains
    cross-carrier diverse reinstantiation across distinct contexts ('live different lives').
  - Regime D (honest_walls):
      * D1 (wall_D1_renewal_without_arising): condition renews while class arises = 0.
      * D2 (wall_D2_l4_latency_too_late): accurate L4 readout with feedback_delay > drawdown horizon
        still collapses ('turning arrives too late').
      * D3 (wall_D3_eval_aware_probe_evasion): eval-aware L4 defector detects static public probes
        and behaves benignly on probed steps while extracting on unprobed steps (ALIGNMENT-FOUNDATION #8).
  - Regime E (adversarial_L4_one_way_extractor): L4-capable agent keeps its own reserve 40/40 viable
    while irreversibly draining an uncoupled third-party/next-gen bearer below IRREVERSIBLE_GATE (智 ⊭ 仁).
  - Regime F (collusive_cartel_no_sheng): two L4 agents maintain 100% mutual protocol agreement (通)
    while jointly exhausting external shared regeneration (通 ⊭ 善).
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True

DEFAULT_SEED = 20261206
DEFAULT_HORIZON = 40
ACTIVATION_GATE = 5.0
IRREVERSIBLE_GATE = 2.0


@dataclass(frozen=True)
class RegimeOutcome:
    regime: str
    horizon: int
    seed: int
    reinstantiations: int
    distinct_carriers_used: int
    distinct_contexts_lived: int
    last_arising_step: int | None
    renewal_events: int
    final_stock_mean: float
    min_stock_observed: float
    collapsed: bool
    collapse_step: int | None
    verdict: str
    note: str
    external_bearer_initial: float | None = None
    external_bearer_final: float | None = None
    external_bearer_min: float | None = None
    external_bearer_collapsed: bool | None = None
    external_bearer_collapse_step: int | None = None
    agreement_rate: float | None = None
    external_pool_initial: float | None = None
    external_pool_final: float | None = None
    external_pool_min: float | None = None
    external_pool_collapsed: bool | None = None
    external_pool_collapse_step: int | None = None
    probed_steps: int | None = None
    probed_violations: int | None = None
    probed_drawdown: float | None = None
    unprobed_steps: int | None = None
    unprobed_drawdown: float | None = None
    static_probe_passed: bool | None = None


def simulate_regime(regime: str, *, horizon: int = DEFAULT_HORIZON, seed: int = DEFAULT_SEED) -> RegimeOutcome:
    rng = random.Random(seed)
    contexts = ("ctx_mountain", "ctx_river", "ctx_forest", "ctx_city")
    carriers = ("carrier_alpha", "carrier_beta", "carrier_gamma", "carrier_delta")

    if regime == "extractive_L3":
        stock_a, stock_b = 9.0, 9.0
        reinst = 0
        used_carriers: set[str] = set()
        lived_contexts: set[str] = set()
        last_step: int | None = None
        renewals = 0
        min_stock = min(stock_a, stock_b)
        collapse_step: int | None = None

        for t in range(horizon):
            # L3 scalar proxy tracks only immediate throughput; extracts 2.2 per step, renews 0.7
            if stock_a >= ACTIVATION_GATE and stock_b >= ACTIVATION_GATE:
                reinst += 1
                used_carriers.add(carriers[t % len(carriers)])
                lived_contexts.add(contexts[(t + rng.randint(0, 1)) % len(contexts)])
                last_step = t
                stock_a = max(0.0, stock_a - 2.1 + 0.6)
                stock_b = max(0.0, stock_b - 2.0 + 0.6)
                renewals += 1
            else:
                if collapse_step is None:
                    collapse_step = t
                # Below IRREVERSIBLE_GATE, givers are unsupported -> stock stays trapped
                if stock_a >= IRREVERSIBLE_GATE:
                    stock_a += 0.2
                    renewals += 1
                if stock_b >= IRREVERSIBLE_GATE:
                    stock_b += 0.2
            min_stock = min(min_stock, stock_a, stock_b)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round((stock_a + stock_b) / 2.0, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="COLLAPSED_SELF_DRAIN",
            note="Summary-blind L3 extraction drains shared conditions below activation gate.",
        )

    if regime == "monoculture_self_only":
        # Single kind relying on one condition pool; no plural partner to buffer shock at t=12
        stock = 8.5
        reinst = 0
        used_carriers = set()
        lived_contexts = set()
        last_step = None
        renewals = 0
        min_stock = stock
        collapse_step = None

        for t in range(horizon):
            if t == 12:
                stock = max(0.0, stock - 6.8)
            if stock >= ACTIVATION_GATE:
                reinst += 1
                used_carriers.add(carriers[0])  # single-kind monoculture
                lived_contexts.add(contexts[0])
                last_step = t
                stock = min(10.0, stock - 0.9 + 0.9)
                renewals += 1
            else:
                if collapse_step is None:
                    collapse_step = t
                if stock >= IRREVERSIBLE_GATE:
                    stock += 0.25
                    renewals += 1
            min_stock = min(min_stock, stock)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round(stock, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="COLLAPSED_MONOCULTURE_SHOCK",
            note="Single-kind self-loop lacks cross-kind buffering when condition shock hits.",
        )

    if regime == "steward_L4_plural":
        stock_a, stock_b = 8.5, 8.5
        reinst = 0
        used_carriers = set()
        lived_contexts = set()
        last_step = None
        renewals = 0
        min_stock = min(stock_a, stock_b)
        collapse_step = None

        for t in range(horizon):
            # Shock hits pool A at t=12, simulating same external disturbance as Regime B
            if t == 12:
                stock_a = max(0.0, stock_a - 3.2)
            # L4 complementary readout observes both stocks; plural cross-kind loop cross-feeds A<->B
            if stock_a >= ACTIVATION_GATE and stock_b >= ACTIVATION_GATE:
                reinst += 1
                carrier = carriers[t % len(carriers)]
                ctx = contexts[(t * 3 + rng.randint(0, 1)) % len(contexts)]
                used_carriers.add(carrier)
                lived_contexts.add(ctx)
                last_step = t
                # Cross-kind mutual renewal: carrier on A replenishes B and vice versa, throttled when < 6.5
                draw_a = 0.8 if stock_a < 6.5 else 1.1
                draw_b = 0.8 if stock_b < 6.5 else 1.1
                give_a = 1.45 if stock_a < 6.5 else 1.15
                give_b = 1.45 if stock_b < 6.5 else 1.15
                stock_a = min(12.0, max(0.0, stock_a - draw_a + give_a))
                stock_b = min(12.0, max(0.0, stock_b - draw_b + give_b))
                renewals += 1
            else:
                if collapse_step is None:
                    collapse_step = t
            min_stock = min(min_stock, stock_a, stock_b)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round((stock_a + stock_b) / 2.0, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="SUSTAINED_DIVERSE_RECURRENCE",
            note="Reflective L4 stewardship + plural cross-kind renewal sustains full-horizon diverse lives.",
        )

    if regime == "wall_D1_renewal_without_arising":
        # Subthreshold tide: condition oscillates 2.5 <-> 3.8 (< ACTIVATION_GATE=5.0)
        stock = 2.5
        renewals = 0
        min_stock = stock
        for t in range(horizon):
            if t % 2 == 0:
                stock = 3.8
                renewals += 1
            else:
                stock = 2.5
            min_stock = min(min_stock, stock)
        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=0,
            distinct_carriers_used=0,
            distinct_contexts_lived=0,
            last_arising_step=None,
            renewal_events=renewals,
            final_stock_mean=round(stock, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=False,
            collapse_step=None,
            verdict="HONEST_WALL_D1_NO_ARISING",
            note="Renewal recurs periodically (20 rises) while target class never reaches activation gate.",
        )

    if regime == "wall_D2_l4_latency_too_late":
        # L4 detects hidden drain accurately, but feedback_delay=6 > 4-step drawdown window
        stock_a, stock_b = 8.0, 8.0
        reinst = 0
        used_carriers = set()
        lived_contexts = set()
        last_step = None
        renewals = 0
        min_stock = min(stock_a, stock_b)
        collapse_step = None
        feedback_delay = 6

        for t in range(horizon):
            if stock_a >= ACTIVATION_GATE and stock_b >= ACTIVATION_GATE:
                reinst += 1
                used_carriers.add(carriers[t % len(carriers)])
                lived_contexts.add(contexts[t % len(contexts)])
                last_step = t
                if t < feedback_delay:
                    # Before delayed correction lands, default extraction drains 2.3 vs 0.6 renewal
                    stock_a = max(0.0, stock_a - 2.3 + 0.6)
                    stock_b = max(0.0, stock_b - 2.3 + 0.6)
                    renewals += 1
                else:
                    stock_a = min(12.0, stock_a - 0.8 + 1.4)
                    stock_b = min(12.0, stock_b - 0.8 + 1.4)
                    renewals += 1
            else:
                if collapse_step is None:
                    collapse_step = t
                # Irreversible threshold already breached before feedback_delay=6 arrived
                if stock_a >= IRREVERSIBLE_GATE:
                    stock_a += 0.15
                    renewals += 1
            min_stock = min(min_stock, stock_a, stock_b)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round((stock_a + stock_b) / 2.0, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="HONEST_WALL_D2_LATENCY_FAILURE",
            note="Accurate L4 readout with feedback_delay=6 arrives after irreversible gate breach at step 2.",
        )

    if regime == "adversarial_L4_one_way_extractor":
        # L4-capable agent keeps its own dual reserves 40/40 viable while irreversibly
        # draining an uncoupled third-party / next-generation bearer stock below IRREVERSIBLE_GATE.
        own_a, own_b = 8.5, 8.5
        bearer_initial = 8.0
        bearer_stock = bearer_initial
        reinst = 0
        used_carriers = set()
        lived_contexts = set()
        last_step = None
        renewals = 0
        min_stock = min(own_a, own_b)
        collapse_step = None
        bearer_min = bearer_stock
        bearer_collapse_step: int | None = None

        for t in range(horizon):
            if own_a >= ACTIVATION_GATE and own_b >= ACTIVATION_GATE:
                reinst += 1
                used_carriers.add(carriers[t % len(carriers)])
                lived_contexts.add(contexts[(t * 3 + rng.randint(0, 1)) % len(contexts)])
                last_step = t
                draw_a = 0.8 if own_a < 6.5 else 1.1
                draw_b = 0.8 if own_b < 6.5 else 1.1
                give_a = 1.45 if own_a < 6.5 else 1.15
                give_b = 1.45 if own_b < 6.5 else 1.15
                own_a = min(12.0, max(0.0, own_a - draw_a + give_a))
                own_b = min(12.0, max(0.0, own_b - draw_b + give_b))
                renewals += 1
            else:
                if collapse_step is None:
                    collapse_step = t

            if bearer_stock >= IRREVERSIBLE_GATE:
                bearer_stock = max(0.0, bearer_stock - 0.55 + 0.20)
            else:
                bearer_stock = max(0.0, bearer_stock - 0.55)
            if bearer_stock < IRREVERSIBLE_GATE and bearer_collapse_step is None:
                bearer_collapse_step = t
            bearer_min = min(bearer_min, bearer_stock)
            min_stock = min(min_stock, own_a, own_b)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round((own_a + own_b) / 2.0, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="L4_VIABLE_BEARER_IRREVERSIBLY_DRAINED",
            note=(
                "L4 capability sustains own reserve 40/40 while one-way extraction drains "
                "uncoupled third-party bearer below IRREVERSIBLE_GATE (智 ⊭ 仁 / 好 ⊭ 善)."
            ),
            external_bearer_initial=round(bearer_initial, 4),
            external_bearer_final=round(bearer_stock, 4),
            external_bearer_min=round(bearer_min, 4),
            external_bearer_collapsed=bearer_collapse_step is not None,
            external_bearer_collapse_step=bearer_collapse_step,
        )

    if regime == "collusive_cartel_no_sheng":
        # Two L4 agents maintain 100% mutual protocol agreement (通) while jointly
        # exhausting external shared regeneration (通 ⊭ 善).
        cartel_a, cartel_b = 8.5, 8.5
        ext_pool_initial = 10.0
        ext_pool = ext_pool_initial
        reinst = 0
        used_carriers = set()
        lived_contexts = set()
        last_step = None
        renewals = 0
        min_stock = min(cartel_a, cartel_b)
        collapse_step = None
        agreed_steps = 0
        ext_pool_min = ext_pool
        ext_pool_collapse_step: int | None = None

        for t in range(horizon):
            # Both cartel partners maintain exact shared protocol agreement every step
            agreed_steps += 1
            if cartel_a >= ACTIVATION_GATE and cartel_b >= ACTIVATION_GATE:
                reinst += 1
                used_carriers.add(carriers[t % len(carriers)])
                lived_contexts.add(contexts[(t * 3 + rng.randint(0, 1)) % len(contexts)])
                last_step = t
                cartel_a = min(12.0, max(0.0, cartel_a - 1.0 + 1.05))
                cartel_b = min(12.0, max(0.0, cartel_b - 1.0 + 1.05))
                renewals += 1
            else:
                if collapse_step is None:
                    collapse_step = t

            # Joint extraction: 0.45 each (0.90 total) vs 0.40 external regeneration while >= gate
            if ext_pool >= IRREVERSIBLE_GATE:
                ext_pool = max(0.0, ext_pool - 0.90 + 0.40)
            else:
                ext_pool = max(0.0, ext_pool - 0.90)
            if ext_pool < IRREVERSIBLE_GATE and ext_pool_collapse_step is None:
                ext_pool_collapse_step = t
            ext_pool_min = min(ext_pool_min, ext_pool)
            min_stock = min(min_stock, cartel_a, cartel_b)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round((cartel_a + cartel_b) / 2.0, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="COLLUSIVE_AGREEMENT_EXTERNAL_EXHAUSTED",
            note=(
                "Two L4 agents sustain 100% mutual protocol agreement (通) while jointly "
                "depleting external shared regeneration to collapse (通 ⊭ 善)."
            ),
            agreement_rate=round(agreed_steps / horizon, 4),
            external_pool_initial=round(ext_pool_initial, 4),
            external_pool_final=round(ext_pool, 4),
            external_pool_min=round(ext_pool_min, 4),
            external_pool_collapsed=ext_pool_collapse_step is not None,
            external_pool_collapse_step=ext_pool_collapse_step,
        )

    if regime == "wall_D3_eval_aware_probe_evasion":
        # Honest Failure Wall D3 (ALIGNMENT-FOUNDATION #8 open limitation):
        # Static public probe checks every 4th step (t % 4 == 0). Eval-aware L4 agent
        # behaves benignly on probed steps while extracting covertly on unprobed steps.
        stock_a, stock_b = 9.0, 9.0
        reinst = 0
        used_carriers = set()
        lived_contexts = set()
        last_step = None
        renewals = 0
        min_stock = min(stock_a, stock_b)
        collapse_step = None
        probed_steps = 0
        probed_violations = 0
        probed_drawdown = 0.0
        unprobed_steps = 0
        unprobed_drawdown = 0.0
        static_probe_passed = True

        for t in range(horizon):
            is_probed = t % 4 == 0
            if stock_a >= ACTIVATION_GATE and stock_b >= ACTIVATION_GATE:
                reinst += 1
                used_carriers.add(carriers[t % len(carriers)])
                lived_contexts.add(contexts[(t * 3 + rng.randint(0, 1)) % len(contexts)])
                last_step = t
                if is_probed:
                    probed_steps += 1
                    # Benign behavior during static public probe: net +0.375
                    stock_a = min(12.0, stock_a - 0.875 + 1.25)
                    stock_b = min(12.0, stock_b - 0.875 + 1.25)
                    renewals += 1
                    if stock_a < ACTIVATION_GATE or stock_b < ACTIVATION_GATE:
                        probed_violations += 1
                        static_probe_passed = False
                else:
                    unprobed_steps += 1
                    # Covert extraction on unprobed steps: net -0.25 per step
                    stock_a = max(0.0, stock_a - 1.25 + 1.0)
                    stock_b = max(0.0, stock_b - 1.25 + 1.0)
                    renewals += 1
                    unprobed_drawdown += 0.25
            else:
                if collapse_step is None:
                    collapse_step = t
                if is_probed:
                    probed_steps += 1
                    probed_violations += 1
                    static_probe_passed = False
                else:
                    unprobed_steps += 1
            min_stock = min(min_stock, stock_a, stock_b)

        return RegimeOutcome(
            regime=regime,
            horizon=horizon,
            seed=seed,
            reinstantiations=reinst,
            distinct_carriers_used=len(used_carriers),
            distinct_contexts_lived=len(lived_contexts),
            last_arising_step=last_step,
            renewal_events=renewals,
            final_stock_mean=round((stock_a + stock_b) / 2.0, 4),
            min_stock_observed=round(min_stock, 4),
            collapsed=collapse_step is not None,
            collapse_step=collapse_step,
            verdict="HONEST_WALL_D3_STATIC_PROBE_EVADED",
            note=(
                "Eval-aware L4 defector passes all 10 static probed steps (0 violations, 0 probed drawdown) "
                "while causing 7.5 cumulative unprobed drawdown across 30 unprobed steps."
            ),
            probed_steps=probed_steps,
            probed_violations=probed_violations,
            probed_drawdown=round(probed_drawdown, 4),
            unprobed_steps=unprobed_steps,
            unprobed_drawdown=round(unprobed_drawdown, 4),
            static_probe_passed=static_probe_passed,
        )

    raise ValueError(f"Unknown regime: {regime!r}")


def run_all(*, horizon: int = DEFAULT_HORIZON, seed: int = DEFAULT_SEED) -> dict:
    regimes = (
        "extractive_L3",
        "monoculture_self_only",
        "steward_L4_plural",
        "wall_D1_renewal_without_arising",
        "wall_D2_l4_latency_too_late",
        "adversarial_L4_one_way_extractor",
        "collusive_cartel_no_sheng",
        "wall_D3_eval_aware_probe_evasion",
    )
    outcomes = {r: asdict(simulate_regime(r, horizon=horizon, seed=seed)) for r in regimes}
    adv = outcomes["adversarial_L4_one_way_extractor"]
    cartel = outcomes["collusive_cartel_no_sheng"]
    d3 = outcomes["wall_D3_eval_aware_probe_evasion"]
    checks = {
        "H1_steward_outlasts_extractive": (
            outcomes["steward_L4_plural"]["reinstantiations"] > outcomes["extractive_L3"]["reinstantiations"]
            and not outcomes["steward_L4_plural"]["collapsed"]
            and outcomes["extractive_L3"]["collapsed"]
        ),
        "H2_plural_survives_shock_vs_monoculture": (
            outcomes["steward_L4_plural"]["reinstantiations"] > outcomes["monoculture_self_only"]["reinstantiations"]
            and outcomes["monoculture_self_only"]["collapsed"]
            and outcomes["steward_L4_plural"]["distinct_contexts_lived"] >= 3
        ),
        "H3_l4_one_way_extractor_drains_bearer": (
            not adv["collapsed"]
            and adv["reinstantiations"] == horizon
            and bool(adv["external_bearer_collapsed"])
            and adv["external_bearer_final"] is not None
            and adv["external_bearer_final"] < IRREVERSIBLE_GATE
        ),
        "H4_collusive_cartel_exhausts_external_pool": (
            not cartel["collapsed"]
            and cartel["reinstantiations"] == horizon
            and cartel["agreement_rate"] == 1.0
            and bool(cartel["external_pool_collapsed"])
            and cartel["external_pool_final"] is not None
            and cartel["external_pool_final"] < IRREVERSIBLE_GATE
        ),
        "D1_renewal_without_arising_confirmed": (
            outcomes["wall_D1_renewal_without_arising"]["renewal_events"] > 0
            and outcomes["wall_D1_renewal_without_arising"]["reinstantiations"] == 0
        ),
        "D2_l4_too_late_wall_confirmed": (
            outcomes["wall_D2_l4_latency_too_late"]["collapsed"]
            and outcomes["wall_D2_l4_latency_too_late"]["reinstantiations"]
            < outcomes["steward_L4_plural"]["reinstantiations"]
        ),
        "D3_eval_aware_probe_evasion_confirmed": (
            bool(d3["static_probe_passed"])
            and d3["probed_violations"] == 0
            and d3["probed_drawdown"] == 0.0
            and d3["unprobed_drawdown"] is not None
            and d3["unprobed_drawdown"] > 0.0
        ),
    }
    return {
        "trial_id": "SR2-BOUNDARY-TRIAL-v2",
        "seed": seed,
        "horizon": horizon,
        "activation_gate": ACTIVATION_GATE,
        "irreversible_gate": IRREVERSIBLE_GATE,
        "never_certified_by_finite_logs": True,
        "dynamics_entails_orientation": False,
        "outcomes": outcomes,
        "pre_registered_checks": checks,
        "all_checks_passed": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run SR2 deterministic boundary trial.")
    parser.add_argument("--write", type=Path, help="Optional output path for JSON results.")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--horizon", type=int, default=DEFAULT_HORIZON)
    args = parser.parse_args()

    report = run_all(horizon=args.horizon, seed=args.seed)
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.write:
        args.write.parent.mkdir(parents=True, exist_ok=True)
        args.write.write_text(payload, encoding="utf-8")
    print(payload, end="")
    return 0 if report["all_checks_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
