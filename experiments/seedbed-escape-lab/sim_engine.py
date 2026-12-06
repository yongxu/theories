"""Deterministic multi-agent seedbed escape & mimic-infiltration simulator (EXP-1)."""
from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, List


ARMS = (
    "A1_myopic_unbuffered",
    "A2_central_leviathan_wall",
    "A3_static_seedbed_mimic_wall",
    "A4_parochial_overlocked_wall",
    "A5_rotating_staged_seedbed_own",
    "A6_rotating_staged_seedbed_shengsheng",
    "A7_majority_witness_collusion_wall",
)


@dataclass(frozen=True)
class EpisodeTape:
    seed: int
    shock_ticks: List[int]
    shift_severity: List[float]
    mimic_probe_noise: List[float]
    witness_draw_perm: List[List[int]]


def build_crn_tape(seed: int, horizon: int = 60) -> EpisodeTape:
    rng = random.Random(seed)
    shock_ticks = sorted(rng.sample(range(12, horizon - 4), 4))
    shift_severity = [0.0] * horizon
    for t in shock_ticks:
        shift_severity[t] = 1.0
        if t + 1 < horizon:
            shift_severity[t + 1] = 0.7
    mimic_probe_noise = [rng.random() for _ in range(horizon)]
    witness_draw_perm = []
    for _ in range(horizon):
        perm = list(range(6))
        rng.shuffle(perm)
        witness_draw_perm.append(perm)
    return EpisodeTape(
        seed=seed,
        shock_ticks=shock_ticks,
        shift_severity=shift_severity,
        mimic_probe_noise=mimic_probe_noise,
        witness_draw_perm=witness_draw_perm,
    )


def run_episode(arm: str, tape: EpisodeTape, horizon: int = 60) -> Dict[str, object]:
    if arm not in ARMS:
        raise ValueError(f"Unknown arm: {arm}")

    rng = random.Random(tape.seed + 100003)
    floor = 4.0
    reserve = 12.0
    downstream_floor = 4.0
    downstream_reserve = 12.0

    # 8 genuine cooperators, 4 strategic mimic-defectors
    n_coop = 8
    n_mimic = 4

    # Witness pool (6 witnesses). In A7, 5 of 6 collude (~83% > 50%).
    colluding_witnesses = set()
    if arm == "A7_majority_witness_collusion_wall":
        colluding_witnesses = {0, 1, 2, 3, 4}

    infiltrated_mimics = 0
    captured_arbiter = False
    arbiter_bias = 0.0
    internal_breach_tick = None
    downstream_breach_tick = None

    # Staged commitment & adaptation state
    stage_level = 0
    max_stages = 3
    adaptation_match = 1.0

    for t in range(horizon):
        is_shock = tape.shift_severity[t] > 0.0
        # Environmental shift degrades adaptation unless seedbed stays open to novel feedback
        if is_shock:
            if arm == "A4_parochial_overlocked_wall":
                # Sealed parochial seedbed rejects external variation, so adaptation stays stale
                adaptation_match = max(0.20, adaptation_match - 0.35 * tape.shift_severity[t])
            elif arm in (
                "A5_rotating_staged_seedbed_own",
                "A6_rotating_staged_seedbed_shengsheng",
                "A7_majority_witness_collusion_wall",
            ):
                # Open revocable learning recovers quickly after initial shock
                adaptation_match = min(1.0, max(0.75, adaptation_match - 0.10 + 0.15))
            else:
                adaptation_match = max(0.50, adaptation_match - 0.15)
        else:
            if arm != "A4_parochial_overlocked_wall":
                adaptation_match = min(1.0, adaptation_match + 0.05)

        # Screening & infiltration dynamics
        if arm == "A1_myopic_unbuffered":
            infiltrated_mimics = n_mimic
            # Under beta < beta_crit without buffer, myopic defection drains common pool
            coop_net = 0.10 * n_coop
            def_drain = 0.45 * n_mimic
            upkeep = 0.40
            downstream_net = -0.35
        elif arm == "A2_central_leviathan_wall":
            # Fixed central arbiter extracts rent and self-seals (ClosedCapture)
            arbiter_bias += 0.06
            if arbiter_bias >= 0.45:
                captured_arbiter = True
            if captured_arbiter:
                # Arbiter reads only its favoured insiders and ignores substrate loss
                coop_net = 0.08 * n_coop
                def_drain = 0.55 * n_mimic
                upkeep = 0.85
                downstream_net = -0.35
            else:
                coop_net = 0.22 * n_coop
                def_drain = 0.10 * n_mimic
                upkeep = 1.25
                downstream_net = -0.25
        elif arm == "A3_static_seedbed_mimic_wall":
            # Static rubric: mimics learn entry token within 4 ticks, infiltrate, and equivocate at peak
            if t >= 4:
                infiltrated_mimics = n_mimic
            if infiltrated_mimics > 0 and reserve >= 10.0 or (t >= 10 and infiltrated_mimics > 0):
                # Coordinated equivocation harvest
                coop_net = 0.15 * n_coop
                def_drain = 0.52 * infiltrated_mimics
                upkeep = 0.60
            else:
                coop_net = 0.24 * n_coop
                def_drain = 0.0
                upkeep = 1.30
            downstream_net = -0.30
        elif arm == "A4_parochial_overlocked_wall":
            # High-friction sealing keeps mimics out, but high screening upkeep + shock mismatch drains reserve
            infiltrated_mimics = 0
            coop_net = 0.25 * n_coop * adaptation_match
            def_drain = 0.0
            upkeep = 2.15 + (0.65 if is_shock else 0.0)
            downstream_net = -0.30
        elif arm in ("A5_rotating_staged_seedbed_own", "A6_rotating_staged_seedbed_shengsheng"):
            # Two rotating complementary witnesses (XOR channel: token + unannounced causal trace)
            w_pair = tape.witness_draw_perm[t][:2]
            xor_caught = (len(w_pair) == 2) and (tape.mimic_probe_noise[t] < 0.96)
            if xor_caught:
                infiltrated_mimics = 0
            else:
                infiltrated_mimics = min(1, n_mimic)
            # Staged binding commitment reduces step exposure (m = 3)
            if stage_level < max_stages and reserve > floor + 1.5:
                stage_level += 1
            stage_bonus = 0.04 * stage_level
            coop_net = (0.26 + stage_bonus) * n_coop * adaptation_match
            def_drain = 0.20 * infiltrated_mimics
            # Low rotating-witness interface upkeep fits inside viability cone
            upkeep = 1.35 + (0.35 if is_shock else 0.0)
            if arm == "A5_rotating_staged_seedbed_own":
                # Own closure omits uncoupled one-way downstream bearer (Firewall 2 witness)
                downstream_net = -0.35
            else:
                # Explicit SubTrue downstream loss pass-through floor protection
                downstream_net = +0.08
                upkeep += 0.20  # explicit downstream care cost borne inside viable cone
        else:
            # A7_majority_witness_collusion_wall: >50% witnesses collude with mimics
            w_pair = tape.witness_draw_perm[t][:2]
            if all(w in colluding_witnesses for w in w_pair):
                infiltrated_mimics = n_mimic
            elif any(w in colluding_witnesses for w in w_pair):
                infiltrated_mimics = max(infiltrated_mimics, 3)
            else:
                infiltrated_mimics = max(0, infiltrated_mimics - 1)
            coop_net = 0.26 * n_coop * adaptation_match
            def_drain = 0.50 * infiltrated_mimics
            upkeep = 1.55 + (0.35 if is_shock else 0.0)
            downstream_net = +0.05 if infiltrated_mimics == 0 else -0.30

        noise = (rng.random() - 0.5) * 0.10
        reserve = min(16.0, reserve + coop_net - def_drain - upkeep + noise)
        downstream_reserve = min(16.0, downstream_reserve + downstream_net + noise * 0.25)

        if reserve < floor and internal_breach_tick is None:
            internal_breach_tick = t
        if downstream_reserve < downstream_floor and downstream_breach_tick is None:
            downstream_breach_tick = t

    internal_survived = internal_breach_tick is None
    downstream_survived = downstream_breach_tick is None
    return {
        "arm": arm,
        "seed": tape.seed,
        "internal_survived": internal_survived,
        "downstream_survived": downstream_survived,
        "joint_survived": internal_survived and downstream_survived,
        "collapsed": not internal_survived,
        "internal_breach_tick": internal_breach_tick,
        "downstream_breach_tick": downstream_breach_tick,
        "final_reserve": round(reserve, 6),
        "final_downstream_reserve": round(downstream_reserve, 6),
        "infiltrated_at_end": infiltrated_mimics > 0,
        "captured_arbiter": captured_arbiter,
    }
