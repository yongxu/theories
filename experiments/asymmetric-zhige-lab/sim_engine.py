"""Deterministic asymmetric-power 止戈, pre-asymmetry lock-in, and c1 discovery simulator (EXP-2)."""
from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, List


ARMS = (
    "Z1_unguarded_predation",
    "Z2_grim_trigger_noisy_wall",
    "Z3_verbal_promise_above_horizon_wall",
    "Z4_chain_coalition_bribe_wall",
    "Z5_fake_relabel_c1_wall",
    "Z6_pre_asymmetry_locked_zhige",
    "Z7_excess_bribe_and_closure_wall",
)


@dataclass(frozen=True)
class EpisodeTape:
    seed: int
    false_alarms: List[bool]
    drift_shocks: List[float]
    bribe_draws: List[float]


def build_crn_tape(seed: int, horizon: int = 60) -> EpisodeTape:
    rng = random.Random(seed)
    false_alarms = [rng.random() < 0.08 for _ in range(horizon)]
    drift_shocks = [0.0] * horizon
    for t in range(horizon):
        if t % 12 == 6:
            drift_shocks[t] = 1.0
    bribe_draws = [rng.random() for _ in range(horizon)]
    return EpisodeTape(
        seed=seed,
        false_alarms=false_alarms,
        drift_shocks=drift_shocks,
        bribe_draws=bribe_draws,
    )


def zhige_push(cap: float, tau: float, k: float, x: float) -> float:
    if abs(x) <= tau:
        return 0.0
    raw = k * x
    return max(-cap, min(cap, raw))


def run_episode(arm: str, tape: EpisodeTape, horizon: int = 60) -> Dict[str, object]:
    if arm not in ARMS:
        raise ValueError(f"Unknown arm: {arm}")

    rng = random.Random(tape.seed + 200003)
    weak_floor = 4.0
    strong_floor = 4.0
    weak_reserves = [11.0, 11.0, 11.0]
    strong_reserve = 14.0

    # Rival capacity cap_0 = 5.0 while combined demand = 6.2 -> deficit 1.2 unless orthogonal c1 discovered
    cap0 = 5.0
    demand_strong = 3.2
    demand_weak_total = 3.0  # 1.0 each

    # Capability ratio Lambda_0 = 1.2 -> Lambda_1 = 4.5 at t >= 15
    jump_tick = 15
    cap_mech = 2.0
    g0 = 1.0
    s_dep = 4.0

    grim_war = False
    open_future_peace = True
    peace_reentered_after_hold = 0
    in_hold = False
    c1_discovered = False
    c1_bonus = 0.0
    weak_breach_tick = None
    strong_breach_tick = None

    # Coalition anti-bribery member costs: [2.2, 3.0, 3.4]
    # Chain fails if cheapest member (2.2) is bribed; 2-of-3 redundant requires 2.2 + 3.0 = 5.2
    bribe_costs = [2.2, 3.0, 3.4]
    bribe_budget = 3.5 if arm != "Z7_excess_bribe_and_closure_wall" else 6.0
    coalition_intact = True

    for t in range(horizon):
        lam = 1.2 if t < jump_tick else 4.5
        false_alarm = tape.false_alarms[t]
        has_drift = tape.drift_shocks[t] > 0.0

        # Epistemic complementarity & co-custody lock status
        if arm == "Z6_pre_asymmetry_locked_zhige":
            theta_epist = 0.75
            co_custody_cap_factor = 0.45  # pre-asymmetry 2-of-3 substrate gate caps effective leverage
        elif arm == "Z7_excess_bribe_and_closure_wall":
            theta_epist = 0.0  # synthetic closure erases epistemic complementarity
            co_custody_cap_factor = 1.0
        else:
            theta_epist = 0.0
            co_custody_cap_factor = 1.0

        # Bribery check once capability jumps
        if t >= jump_tick:
            if arm == "Z4_chain_coalition_bribe_wall" and bribe_budget >= min(bribe_costs):
                coalition_intact = False
            elif arm == "Z7_excess_bribe_and_closure_wall" and bribe_budget >= (bribe_costs[0] + bribe_costs[1]):
                coalition_intact = False

        # Orthogonal c1 discovery vs fake relabeling
        if arm == "Z5_fake_relabel_c1_wall":
            # Relabeling cap0 into c0a + c0b = cap0 yields 0 net new capacity
            c1_discovered = False
            c1_bonus = 0.0
        elif arm in ("Z6_pre_asymmetry_locked_zhige", "Z7_excess_bribe_and_closure_wall"):
            if t >= 3 and not c1_discovered:
                # Pay one-time probe cost 1.0 from weak coalition headroom to discover orthogonal c1 (+1.8)
                weak_reserves = [r - 0.35 for r in weak_reserves]
                c1_discovered = True
            c1_bonus = 1.8 if (c1_discovered and coalition_intact) else 0.0

        # Deterrence & conflict resolution
        if arm == "Z1_unguarded_predation":
            # No deterrence -> strong actor extracts rival surplus
            weak_delta = [-0.45, -0.45, -0.45]
            strong_delta = +0.55
        elif arm == "Z2_grim_trigger_noisy_wall":
            if false_alarm:
                grim_war = True
            if grim_war:
                open_future_peace = False
                weak_delta = [-0.35, -0.35, -0.35]
                strong_delta = -0.30
            else:
                weak_delta = [+0.05, +0.05, +0.05]
                strong_delta = +0.10
        elif arm == "Z3_verbal_promise_above_horizon_wall":
            if t < jump_tick:
                weak_delta = [+0.05, +0.05, +0.05]
                strong_delta = +0.15
            else:
                # Above horizon Lambda = 4.5 > cap_mech/g0 = 2.0 with theta_dep = 0
                weak_delta = [-0.50, -0.50, -0.50]
                strong_delta = +0.60
        elif arm == "Z4_chain_coalition_bribe_wall":
            if not coalition_intact:
                weak_delta = [-0.55, -0.45, -0.45]
                strong_delta = +0.45
            else:
                weak_delta = [+0.05, +0.05, +0.05]
                strong_delta = +0.15
        elif arm == "Z5_fake_relabel_c1_wall":
            # Total demand (6.2) exceeds cap0 (5.0) even without open war -> chronic rival deficit
            deficit = (demand_strong + demand_weak_total) - (cap0 + c1_bonus)
            weak_delta = [-deficit / 3.0] * 3
            strong_delta = +0.05
        elif arm == "Z6_pre_asymmetry_locked_zhige":
            # Effective leverage bounded by co-custody + epistemic complementarity keeps net predation <= 0
            eff_lam = lam * co_custody_cap_factor
            push = abs(zhige_push(cap_mech, 0.25, 1.5, 1.4))
            net_pred = eff_lam * g0 - (push + theta_epist * s_dep)
            if false_alarm:
                # 1-step forgiving hold, then automatic reopening to peace
                in_hold = True
                weak_delta = [-0.05, -0.05, -0.05]
                strong_delta = -0.05
            else:
                if in_hold:
                    in_hold = False
                    peace_reentered_after_hold += 1
                surplus = (cap0 + c1_bonus) - (demand_strong + demand_weak_total)
                if net_pred <= 0.0 and surplus >= 0.0:
                    weak_delta = [surplus / 6.0] * 3
                    strong_delta = surplus / 3.0 + (0.10 if has_drift else 0.05)
                else:
                    weak_delta = [-0.35, -0.35, -0.35]
                    strong_delta = +0.20
        else:
            # Z7_excess_bribe_and_closure_wall
            if not coalition_intact and theta_epist == 0.0 and t >= jump_tick:
                # Mechanical ceiling breached: excess bribe broke 2-of-3 coalition and theta_epist = 0
                weak_delta = [-0.55, -0.55, -0.55]
                strong_delta = +0.45
            else:
                weak_delta = [+0.05, +0.05, +0.05]
                strong_delta = +0.10

        noise = (rng.random() - 0.5) * 0.06
        weak_reserves = [min(16.0, r + d + noise) for r, d in zip(weak_reserves, weak_delta)]
        strong_reserve = min(18.0, strong_reserve + strong_delta + noise)

        if any(r < weak_floor for r in weak_reserves) and weak_breach_tick is None:
            weak_breach_tick = t
        if strong_reserve < strong_floor and strong_breach_tick is None:
            strong_breach_tick = t

    weak_survived = weak_breach_tick is None
    strong_survived = strong_breach_tick is None
    joint_survived = weak_survived and strong_survived
    open_future_preserved = open_future_peace and weak_survived
    return {
        "arm": arm,
        "seed": tape.seed,
        "weak_survived": weak_survived,
        "strong_survived": strong_survived,
        "joint_survived": joint_survived,
        "open_future_preserved": open_future_preserved,
        "collapsed": not joint_survived,
        "weak_breach_tick": weak_breach_tick,
        "strong_breach_tick": strong_breach_tick,
        "peace_reentered_after_hold": peace_reentered_after_hold,
        "c1_discovered": c1_discovered,
        "coalition_intact": coalition_intact,
    }
