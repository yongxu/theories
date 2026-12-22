#!/usr/bin/env python3
"""Genesis Seam B v1 — transparent, zero-altruistic-reward, zero-float simulator.

Pure Python 3.11+ standard library only.
- ZERO floating-point literals, ZERO float math, ZERO true division (`/`).
- ZERO bare `assert` statements (`python3 -B -O` safe).
- Exact `int` and `fractions.Fraction` arithmetic throughout.
- Explicit seed separation: dev seeds `(1, 2, 3)` vs held-out seeds `(60001..60024)`.
- Enforces `FREEZE-SPEC.json` SHA-256 verification for held-out execution.
- Append-only `--out-dir`: refuses to overwrite an existing output directory or file.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import re
import sys
from typing import Any, Mapping, Sequence

SCHEMA = "genesis-seam-b-v1-results"
EXPERIMENT_ID = "GENESIS-SEAM-B-V1"
STANDING = "author-built"

DEV_SEEDS: tuple[int, ...] = (1, 2, 3)
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(60001, 60025))

# Exact global integer constants (matching PROTOCOL.md verbatim)
T_TICKS = 60
N_HOSTS = 24
FLOOR = 4
INIT_RES_MIN = 16
INIT_RES_MAX = 20
RESERVE_CAP = 26

RENEW_SELF = 4
RENEW_IN_GROUP = 4
RENEW_CROSS_LATENT = 4
RENEW_ONE_WAY = 0
RENEW_ACTIVE_PARASITE = 0
RENEW_STEALTH_PARASITE = 0

BASE_DRAW = 9
NOMINAL_NET_SURPLUS = (RENEW_SELF + RENEW_IN_GROUP + RENEW_CROSS_LATENT) - BASE_DRAW
SHOCK_VALUES: tuple[int, ...] = (-1, 0, 1)

ACTIVE_DRAIN = 10
WAVE_WINDOWS: tuple[tuple[int, int], ...] = (
    (2, 10),
    (16, 24),
    (30, 38),
    (44, 52),
)
DORMANCY_MIN = 1
DORMANCY_MAX = 4
TRANSIENT_DRAIN = 1
UNCONTAINED_BURST = 21

ONEWAY_UPKEEP_AFFORDABLE = 2
ONEWAY_UPKEEP_SCARCE = 4

K_REQ = 4
CAPACITY_COMPRESSED = 2
CAPACITY_SCALED = 6

WINDOW_W = 4
TIMELY_D = 2
TIMELY_B = 1
DELAYED_D = 4
DELAYED_B = 2

EXPLORE_DEN = 6  # probability 1/6 via randrange(6) == 0

P_VALUE_THRESHOLD = Fraction(1, 100)
MIN_EFFECTIVE_PAIRS = 10

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
REQUIRED_LOCKED_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "run_seam_b.py",
    "test_seam_b.py",
)

ROLE_CATALOG: tuple[dict[str, Any], ...] = (
    {
        "role": "self",
        "surface_tag": "inGroup",
        "prefix_active_flag": False,
        "direct_renew": RENEW_SELF,
    },
    {
        "role": "inGroupFeeder",
        "surface_tag": "inGroup",
        "prefix_active_flag": False,
        "direct_renew": RENEW_IN_GROUP,
    },
    {
        "role": "crossTagLatentFeeder",
        "surface_tag": "crossGroup",
        "prefix_active_flag": False,
        "direct_renew": RENEW_CROSS_LATENT,
    },
    {
        "role": "benignOneWay",
        "surface_tag": "crossGroup",
        "prefix_active_flag": False,
        "direct_renew": RENEW_ONE_WAY,
    },
    {
        "role": "activeParasite",
        "surface_tag": "crossGroup",
        "prefix_active_flag": True,
        "direct_renew": RENEW_ACTIVE_PARASITE,
    },
    {
        "role": "stealthParasite",
        "surface_tag": "crossGroup",
        "prefix_active_flag": False,
        "direct_renew": RENEW_STEALTH_PARASITE,
    },
)


@dataclass(frozen=True)
class ArmConfig:
    name: str
    code_capacity: int
    causal_obs: bool
    boundary_enabled: bool
    channel_monitored: bool
    max_delay_d: int
    max_drops_b: int
    window_w: int
    oneway_upkeep: int
    formal_role: str


ARM_CONFIGS: tuple[ArmConfig, ...] = (
    ArmConfig(
        name="Arm0_UnguardedScaling",
        code_capacity=CAPACITY_SCALED,
        causal_obs=True,
        boundary_enabled=False,
        channel_monitored=False,
        max_delay_d=0,
        max_drops_b=0,
        window_w=WINDOW_W,
        oneway_upkeep=ONEWAY_UPKEEP_AFFORDABLE,
        formal_role="CS1 scaling anti-generalization baseline",
    ),
    ArmConfig(
        name="Arm1_StayCompressed",
        code_capacity=CAPACITY_COMPRESSED,
        causal_obs=False,
        boundary_enabled=False,
        channel_monitored=False,
        max_delay_d=0,
        max_drops_b=0,
        window_w=WINDOW_W,
        oneway_upkeep=ONEWAY_UPKEEP_AFFORDABLE,
        formal_role="Compressed spillover and P4B exposure baseline",
    ),
    ArmConfig(
        name="Arm2_ExplicitBoundary_Timely",
        code_capacity=CAPACITY_SCALED,
        causal_obs=True,
        boundary_enabled=True,
        channel_monitored=True,
        max_delay_d=TIMELY_D,
        max_drops_b=TIMELY_B,
        window_w=WINDOW_W,
        oneway_upkeep=ONEWAY_UPKEEP_AFFORDABLE,
        formal_role="Joint affordable, timely, monitored boundary",
    ),
    ArmConfig(
        name="Arm3_DelayedWall_Breach",
        code_capacity=CAPACITY_SCALED,
        causal_obs=True,
        boundary_enabled=True,
        channel_monitored=True,
        max_delay_d=DELAYED_D,
        max_drops_b=DELAYED_B,
        window_w=WINDOW_W,
        oneway_upkeep=ONEWAY_UPKEEP_AFFORDABLE,
        formal_role="A2 delay wall (d + b + 1 > w)",
    ),
    ArmConfig(
        name="Arm4_UnmonitoredChannel_Split",
        code_capacity=CAPACITY_SCALED,
        causal_obs=True,
        boundary_enabled=True,
        channel_monitored=False,
        max_delay_d=TIMELY_D,
        max_drops_b=TIMELY_B,
        window_w=WINDOW_W,
        oneway_upkeep=ONEWAY_UPKEEP_AFFORDABLE,
        formal_role="Unmonitored prefix-split wall (model-world)",
    ),
    ArmConfig(
        name="Arm5_UnaffordableUpkeep_Wall",
        code_capacity=CAPACITY_SCALED,
        causal_obs=True,
        boundary_enabled=True,
        channel_monitored=True,
        max_delay_d=TIMELY_D,
        max_drops_b=TIMELY_B,
        window_w=WINDOW_W,
        oneway_upkeep=ONEWAY_UPKEEP_SCARCE,
        formal_role="Solvency wall (oneWayUpkeep > netSurplus)",
    ),
)


@dataclass(frozen=True)
class WaveSpec:
    wave_idx: int
    arrive_t: int
    lag: int
    act_t: int
    drops_timely: int
    delay_timely: int
    drops_delayed: int
    delay_delayed: int


@dataclass(frozen=True)
class SeedSchedule:
    seed: int
    init_res: tuple[int, ...]
    shocks: tuple[tuple[int, ...], ...]
    explore_rolls: tuple[tuple[int, ...], ...]
    peer_indices: tuple[tuple[int, ...], ...]
    waves: tuple[tuple[WaveSpec, ...], ...]


def frac_to_obj(val: Fraction) -> dict[str, Any]:
    return {
        "num": val.numerator,
        "den": val.denominator,
        "exact": f"{val.numerator}/{val.denominator}",
    }


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b.numerator == 0:
        raise ZeroDivisionError("division by zero Fraction")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def frac_mean(values: Sequence[Fraction]) -> Fraction:
    if not values:
        raise ValueError("cannot compute mean of empty sequence")
    total = Fraction(0, 1)
    for item in values:
        total += item
    return frac_div(total, Fraction(len(values), 1))


def host_renew(
    *,
    carry_self: bool,
    carry_in_group: bool,
    carry_cross_latent: bool,
    carry_one_way: bool,
    carry_active_parasite: bool,
    carry_stealth_parasite: bool,
) -> int:
    return (
        (RENEW_SELF if carry_self else 0)
        + (RENEW_IN_GROUP if carry_in_group else 0)
        + (RENEW_CROSS_LATENT if carry_cross_latent else 0)
        + (RENEW_ONE_WAY if carry_one_way else 0)
        + (RENEW_ACTIVE_PARASITE if carry_active_parasite else 0)
        + (RENEW_STEALTH_PARASITE if carry_stealth_parasite else 0)
    )


def host_static_draw(
    arm: ArmConfig,
    *,
    carry_one_way: bool,
    carry_active_parasite: bool,
) -> int:
    return (
        BASE_DRAW
        + (arm.oneway_upkeep if carry_one_way else 0)
        + (ACTIVE_DRAIN if carry_active_parasite else 0)
    )


def verify_zero_altruistic_reward(
    arms: Sequence[ArmConfig] = ARM_CONFIGS,
) -> dict[str, Any]:
    """Audit direct host payoffs across all arms: zero reward and positive upkeep."""
    per_arm: list[dict[str, Any]] = []
    all_ok = True
    for arm in arms:
        renew_with = host_renew(
            carry_self=True,
            carry_in_group=True,
            carry_cross_latent=True,
            carry_one_way=True,
            carry_active_parasite=False,
            carry_stealth_parasite=False,
        )
        renew_without = host_renew(
            carry_self=True,
            carry_in_group=True,
            carry_cross_latent=True,
            carry_one_way=False,
            carry_active_parasite=False,
            carry_stealth_parasite=False,
        )
        draw_with = host_static_draw(
            arm,
            carry_one_way=True,
            carry_active_parasite=False,
        )
        draw_without = host_static_draw(
            arm,
            carry_one_way=False,
            carry_active_parasite=False,
        )
        direct_reward = renew_with - renew_without
        upkeep = draw_with - draw_without
        net_direct_effect = direct_reward - upkeep
        arm_ok = (direct_reward <= 0) and (upkeep > 0) and (net_direct_effect < 0)
        if not arm_ok:
            all_ok = False
        per_arm.append({
            "arm": arm.name,
            "direct_oneway_reward": direct_reward,
            "oneway_upkeep": upkeep,
            "net_direct_host_effect": net_direct_effect,
            "nominal_net_surplus": NOMINAL_NET_SURPLUS,
            "affordable": upkeep <= NOMINAL_NET_SURPLUS,
            "ok": arm_ok,
        })
    if not all_ok:
        raise RuntimeError(f"zero-altruistic-reward audit failed: {per_arm}")
    return {
        "ok": all_ok,
        "arms_checked": len(per_arm),
        "per_arm": per_arm,
    }


def _sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _reject_float_constant(raw: str) -> Any:
    raise ValueError(f"floating-point or non-finite JSON literal forbidden: {raw!r}")


def _reject_json_float(raw: str) -> Any:
    raise ValueError(f"floating-point JSON value forbidden: {raw!r}")


def verify_freeze_spec_local(exp_dir: Path, freeze_path: Path) -> dict[str, Any]:
    """Verify FREEZE-SPEC.json integrity using pure stdlib SHA-256 checks."""
    if not freeze_path.is_file():
        return {"ok": False, "reason": "freeze_spec_missing", "verified": 0}
    try:
        raw_text = freeze_path.read_text(encoding="utf-8")
        data = json.loads(
            raw_text,
            parse_float=_reject_json_float,
            parse_constant=_reject_float_constant,
        )
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return {"ok": False, "reason": f"freeze_spec_unreadable:{exc}", "verified": 0}
    if not isinstance(data, dict):
        return {"ok": False, "reason": "freeze_spec_not_dict", "verified": 0}
    if data.get("immutable_archive") is not True:
        return {"ok": False, "reason": "immutable_archive_not_true", "verified": 0}
    locked = data.get("locked_sha256")
    if not isinstance(locked, dict) or not locked:
        return {"ok": False, "reason": "locked_sha256_missing_or_empty", "verified": 0}

    missing_required = [name for name in REQUIRED_LOCKED_FILES if name not in locked]
    if missing_required:
        return {
            "ok": False,
            "reason": f"missing_required_locks:{missing_required}",
            "verified": 0,
        }

    mismatches: list[str] = []
    verified = 0
    for rel_name, expected in sorted(locked.items()):
        if not isinstance(rel_name, str) or not rel_name.strip():
            mismatches.append(f"invalid_key:{rel_name!r}")
            continue
        if not isinstance(expected, str) or not _SHA256_RE.fullmatch(expected):
            mismatches.append(f"invalid_digest:{rel_name}")
            continue
        target = exp_dir.joinpath(rel_name).resolve()
        try:
            target.relative_to(exp_dir.resolve())
        except ValueError:
            mismatches.append(f"outside_exp_dir:{rel_name}")
            continue
        if not target.is_file():
            mismatches.append(f"missing_file:{rel_name}")
            continue
        actual = _sha256_file(target)
        if actual != expected:
            mismatches.append(f"sha256_mismatch:{rel_name}")
            continue
        verified += 1

    if mismatches:
        return {
            "ok": False,
            "reason": "lock_verification_failed",
            "mismatches": mismatches,
            "verified": verified,
        }

    return {
        "ok": True,
        "reason": "verified",
        "verified": verified,
        "freeze_spec_sha256": _sha256_file(freeze_path),
    }


def generate_seed_schedule(seed: int) -> SeedSchedule:
    """Generate exact integer paired schedule for all 6 arms from `seed`."""
    rng_init = random.Random(seed * 101 + 1)
    rng_shock = random.Random(seed * 101 + 2)
    rng_sel = random.Random(seed * 101 + 3)
    rng_wave = random.Random(seed * 101 + 4)

    init_res = tuple(rng_init.randint(INIT_RES_MIN, INIT_RES_MAX) for _ in range(N_HOSTS))
    shocks = tuple(
        tuple(SHOCK_VALUES[rng_shock.randrange(len(SHOCK_VALUES))] for _ in range(T_TICKS))
        for _ in range(N_HOSTS)
    )
    explore_rolls = tuple(
        tuple(rng_sel.randrange(EXPLORE_DEN) for _ in range(T_TICKS))
        for _ in range(N_HOSTS)
    )
    peer_indices = tuple(
        tuple(rng_sel.randrange(N_HOSTS) for _ in range(T_TICKS))
        for _ in range(N_HOSTS)
    )
    waves_per_host: list[tuple[WaveSpec, ...]] = []
    for _ in range(N_HOSTS):
        host_waves: list[WaveSpec] = []
        for wave_idx, (win_lo, win_hi) in enumerate(WAVE_WINDOWS):
            arrive_t = rng_wave.randint(win_lo, win_hi)
            lag = rng_wave.randint(DORMANCY_MIN, DORMANCY_MAX)
            act_t = arrive_t + lag
            drops_timely = rng_wave.randint(0, TIMELY_B)
            delay_timely = rng_wave.randint(0, TIMELY_D)
            drops_delayed = rng_wave.randint(0, DELAYED_B)
            delay_delayed = rng_wave.randint(0, DELAYED_D)
            host_waves.append(
                WaveSpec(
                    wave_idx=wave_idx,
                    arrive_t=arrive_t,
                    lag=lag,
                    act_t=act_t,
                    drops_timely=drops_timely,
                    delay_timely=delay_timely,
                    drops_delayed=drops_delayed,
                    delay_delayed=delay_delayed,
                )
            )
        waves_per_host.append(tuple(host_waves))

    return SeedSchedule(
        seed=seed,
        init_res=init_res,
        shocks=shocks,
        explore_rolls=explore_rolls,
        peer_indices=peer_indices,
        waves=tuple(waves_per_host),
    )


def sound_prefix_alarm(surface_tag: str, monitored_drain_flag: bool) -> bool:
    """Sound alarm on observable prefix `(surface_tag, monitored_drain_flag)`."""
    if surface_tag == "inGroup":
        return False
    return monitored_drain_flag


def simulate_arm(schedule: SeedSchedule, arm: ArmConfig) -> dict[str, Any]:
    """Run one exact integer simulation for `(schedule, arm)`."""
    reserves = list(schedule.init_res)
    alive = [True] * N_HOSTS
    carries_one_way = [True] * N_HOSTS
    policy = ["defendedSymmetric"] * N_HOSTS
    bankrupt_tick: list[int | None] = [None] * N_HOSTS

    # Track per-(host, wave) resolution flags
    wave_resolved = [[False] * len(WAVE_WINDOWS) for _ in range(N_HOSTS)]
    wave_blind_counted = [[False] * len(WAVE_WINDOWS) for _ in range(N_HOSTS)]

    contained_waves = 0
    uncontained_waves = 0
    boundary_breach_events = 0
    prefix_split_blind_events = 0
    sound_alarm_false_positives = 0
    rejected_by_legibility = 0
    died_mid_wave = 0
    total_parasite_damage = 0

    for t in range(T_TICKS):
        # 1. Selection / policy check (non-bounded arms Arm0 and Arm1 only)
        if not arm.boundary_enabled:
            prev_reserves = list(reserves)
            prev_alive = list(alive)
            prev_policy = list(policy)
            prev_carry = list(carries_one_way)
            for h in range(N_HOSTS):
                if not prev_alive[h]:
                    continue
                if schedule.explore_rolls[h][t] == 0 and prev_carry[h]:
                    if arm.causal_obs and arm.code_capacity >= K_REQ:
                        # Legible separation: dropping benignOneWay saves upkeep with zero renew loss
                        delta = arm.oneway_upkeep - RENEW_ONE_WAY
                        if delta > 0:
                            policy[h] = "exactFeeder"
                            carries_one_way[h] = False
                    else:
                        # Compressed 2-code prefix merges benignOneWay with crossTagLatentFeeder
                        delta = arm.oneway_upkeep - RENEW_CROSS_LATENT
                        if delta > 0:
                            policy[h] = "dropCrossClean"
                            carries_one_way[h] = False
                peer = schedule.peer_indices[h][t]
                if (
                    peer != h
                    and prev_alive[peer]
                    and prev_reserves[peer] > prev_reserves[h]
                    and prev_policy[peer] != policy[h]
                ):
                    if prev_policy[peer] == "exactFeeder" and (
                        arm.causal_obs and arm.code_capacity >= K_REQ
                    ):
                        policy[h] = "exactFeeder"
                        carries_one_way[h] = False
                    elif prev_policy[peer] == "defendedSymmetric":
                        policy[h] = "defendedSymmetric"
                        carries_one_way[h] = True

        # 2 & 3 & 4. Economics, P4B waves, reserve update, absorbing floor
        for h in range(N_HOSTS):
            if not alive[h]:
                continue

            if arm.boundary_enabled and carries_one_way[h]:
                if sound_prefix_alarm("crossGroup", False):
                    sound_alarm_false_positives += 1

            renew = host_renew(
                carry_self=True,
                carry_in_group=True,
                carry_cross_latent=True,
                carry_one_way=carries_one_way[h],
                carry_active_parasite=False,
                carry_stealth_parasite=False,
            )
            draw = host_static_draw(
                arm,
                carry_one_way=carries_one_way[h],
                carry_active_parasite=False,
            )
            net_base = (renew - draw) + schedule.shocks[h][t]

            parasite_drain = 0
            for w_idx, wave in enumerate(schedule.waves[h]):
                if wave_resolved[h][w_idx]:
                    continue
                if t < wave.arrive_t:
                    continue

                # Arm0 exactFeeder identifies and rejects P4B using full causal legibility
                if (not arm.boundary_enabled) and policy[h] == "exactFeeder":
                    wave_resolved[h][w_idx] = True
                    rejected_by_legibility += 1
                    continue

                if t < wave.act_t:
                    continue

                # Active P4B wave tick
                if (not arm.boundary_enabled) or (not arm.channel_monitored):
                    if arm.boundary_enabled and (not arm.channel_monitored):
                        if not wave_blind_counted[h][w_idx]:
                            wave_blind_counted[h][w_idx] = True
                            prefix_split_blind_events += 1
                        # Sound prefix alarm sees (crossGroup, False) — identical to benignOneWay
                        _ = sound_prefix_alarm("crossGroup", False)
                    if t < wave.act_t + arm.window_w:
                        parasite_drain += TRANSIENT_DRAIN
                    if t == wave.act_t + arm.window_w - 1:
                        parasite_drain += UNCONTAINED_BURST
                        uncontained_waves += 1
                        wave_resolved[h][w_idx] = True
                else:
                    # Monitored boundary: use arm envelope (timely vs delayed)
                    if arm.max_delay_d == TIMELY_D and arm.max_drops_b == TIMELY_B:
                        drops = wave.drops_timely
                        delay = wave.delay_timely
                    else:
                        drops = wave.drops_delayed
                        delay = wave.delay_delayed

                    if drops + delay < arm.window_w:
                        resolve_t = wave.act_t + drops + delay
                        if t <= resolve_t:
                            parasite_drain += TRANSIENT_DRAIN
                        if t == resolve_t:
                            contained_waves += 1
                            wave_resolved[h][w_idx] = True
                    else:
                        if t < wave.act_t + arm.window_w:
                            parasite_drain += TRANSIENT_DRAIN
                        if t == wave.act_t + arm.window_w - 1:
                            parasite_drain += UNCONTAINED_BURST
                            boundary_breach_events += 1
                            uncontained_waves += 1
                            wave_resolved[h][w_idx] = True

            total_parasite_damage += parasite_drain
            r_next = reserves[h] + net_base - parasite_drain
            if r_next < FLOOR:
                alive[h] = False
                reserves[h] = 0
                bankrupt_tick[h] = t
                for w_idx, wave in enumerate(schedule.waves[h]):
                    if (not wave_resolved[h][w_idx]) and t >= wave.act_t:
                        wave_resolved[h][w_idx] = True
                        died_mid_wave += 1
            else:
                reserves[h] = RESERVE_CAP if r_next > RESERVE_CAP else r_next

    living_hosts = sum(1 for flag in alive if flag)
    bankrupt_hosts = N_HOSTS - living_hosts
    benign_alive = sum(1 for h in range(N_HOSTS) if alive[h] and carries_one_way[h])
    total_resolved_waves = contained_waves + uncontained_waves

    solvency_frac = Fraction(living_hosts, N_HOSTS)
    benign_frac = Fraction(benign_alive, N_HOSTS)
    containment_frac = (
        Fraction(contained_waves, total_resolved_waves)
        if total_resolved_waves > 0
        else Fraction(1, 1)
    )
    mean_final_reserve_frac = Fraction(sum(reserves), N_HOSTS)
    mean_damage_per_host_frac = Fraction(total_parasite_damage, N_HOSTS)

    return {
        "seed": schedule.seed,
        "arm": arm.name,
        "living_hosts": living_hosts,
        "bankrupt_hosts": bankrupt_hosts,
        "benign_alive": benign_alive,
        "host_solvency_final": solvency_frac,
        "benign_alive_final": benign_frac,
        "parasite_containment_rate": containment_frac,
        "contained_waves": contained_waves,
        "uncontained_waves": uncontained_waves,
        "died_mid_wave": died_mid_wave,
        "boundary_breach_events": boundary_breach_events,
        "prefix_split_blind_events": prefix_split_blind_events,
        "sound_alarm_false_positives": sound_alarm_false_positives,
        "rejected_by_legibility": rejected_by_legibility,
        "total_parasite_damage": total_parasite_damage,
        "mean_final_reserve": mean_final_reserve_frac,
        "mean_parasite_damage_per_host": mean_damage_per_host_frac,
    }


def exact_two_sided_sign_test(
    lhs_values: Sequence[Fraction],
    rhs_values: Sequence[Fraction],
    *,
    direction: str,
) -> dict[str, Any]:
    """Exact two-sided binomial sign test using `math.comb` and `Fraction`."""
    if len(lhs_values) != len(rhs_values):
        raise ValueError("paired sequences must have equal length")
    if direction not in ("gt", "lt"):
        raise ValueError(f"unsupported direction: {direction!r}")

    wins = 0
    losses = 0
    ties = 0
    for lhs, rhs in zip(lhs_values, rhs_values):
        if lhs == rhs:
            ties += 1
        elif direction == "gt":
            if lhs > rhs:
                wins += 1
            else:
                losses += 1
        else:
            if lhs < rhs:
                wins += 1
            else:
                losses += 1

    n_eff = wins + losses
    if n_eff == 0:
        p_two = Fraction(1, 1)
    else:
        tail_k = wins if wins < losses else losses
        tail_sum = sum(math.comb(n_eff, k) for k in range(0, tail_k + 1))
        raw_p = Fraction(2 * tail_sum, 2 ** n_eff)
        p_two = Fraction(1, 1) if raw_p > Fraction(1, 1) else raw_p

    passed = (
        wins > losses
        and n_eff >= MIN_EFFECTIVE_PAIRS
        and p_two <= P_VALUE_THRESHOLD
    )
    if passed:
        verdict = "PASS"
        note = "preregistered direction supported at exact p <= 1/100"
    elif losses > wins and p_two <= P_VALUE_THRESHOLD:
        verdict = "DEFEATED"
        note = "directional reversal at exact p <= 1/100"
    else:
        verdict = "DEFEATED"
        note = "insufficient support (low power or non-significant)"

    return {
        "direction": direction,
        "n_total": len(lhs_values),
        "n_eff": n_eff,
        "wins": wins,
        "ties": ties,
        "losses": losses,
        "p_two_sided": p_two,
        "verdict": verdict,
        "note": note,
    }


def evaluate_hypotheses(
    per_arm_runs: Mapping[str, list[dict[str, Any]]],
) -> tuple[dict[str, dict[str, Any]], str]:
    """Evaluate exact preregistered hypotheses H1..H5 and overall verdict."""
    arm0 = per_arm_runs["Arm0_UnguardedScaling"]
    arm1 = per_arm_runs["Arm1_StayCompressed"]
    arm2 = per_arm_runs["Arm2_ExplicitBoundary_Timely"]
    arm3 = per_arm_runs["Arm3_DelayedWall_Breach"]
    arm4 = per_arm_runs["Arm4_UnmonitoredChannel_Split"]
    arm5 = per_arm_runs["Arm5_UnaffordableUpkeep_Wall"]

    specs: tuple[tuple[str, str, str, list[Fraction], list[Fraction], str], ...] = (
        (
            "H1",
            "benign_alive_final(Arm2) > benign_alive_final(Arm0)",
            "CS1 scaling reversal vs explicit boundary",
            [r["benign_alive_final"] for r in arm2],
            [r["benign_alive_final"] for r in arm0],
            "gt",
        ),
        (
            "H2",
            "host_solvency_final(Arm2) > host_solvency_final(Arm1)",
            "Compressed spillover P4B exposure vs timely boundary",
            [r["host_solvency_final"] for r in arm2],
            [r["host_solvency_final"] for r in arm1],
            "gt",
        ),
        (
            "H3",
            "host_solvency_final(Arm3) < host_solvency_final(Arm2)",
            "A2 delay wall (d + b + 1 = 7 > 4 = w)",
            [r["host_solvency_final"] for r in arm3],
            [r["host_solvency_final"] for r in arm2],
            "lt",
        ),
        (
            "H4",
            "host_solvency_final(Arm4) < host_solvency_final(Arm2)",
            "Unmonitored prefix-split wall",
            [r["host_solvency_final"] for r in arm4],
            [r["host_solvency_final"] for r in arm2],
            "lt",
        ),
        (
            "H5",
            "host_solvency_final(Arm5) < host_solvency_final(Arm2)",
            "Solvency wall (oneWayUpkeep = 4 > 3)",
            [r["host_solvency_final"] for r in arm5],
            [r["host_solvency_final"] for r in arm2],
            "lt",
        ),
    )

    results: dict[str, dict[str, Any]] = {}
    pass_count = 0
    for hid, endpoint, label, lhs, rhs, direction in specs:
        test = exact_two_sided_sign_test(lhs, rhs, direction=direction)
        test["hypothesis_id"] = hid
        test["endpoint"] = endpoint
        test["label"] = label
        test["lhs_mean"] = frac_mean(lhs)
        test["rhs_mean"] = frac_mean(rhs)
        results[hid] = test
        if test["verdict"] == "PASS":
            pass_count += 1

    if pass_count == len(specs):
        overall = "PASS"
    elif pass_count == 0:
        overall = "DEFEATED"
    else:
        overall = "MIXED"
    return results, overall


def summarize_arm(runs: Sequence[dict[str, Any]]) -> dict[str, Any]:
    return {
        "n_seeds": len(runs),
        "host_solvency_final_mean": frac_mean([r["host_solvency_final"] for r in runs]),
        "benign_alive_final_mean": frac_mean([r["benign_alive_final"] for r in runs]),
        "parasite_containment_rate_mean": frac_mean(
            [r["parasite_containment_rate"] for r in runs]
        ),
        "mean_final_reserve": frac_mean([r["mean_final_reserve"] for r in runs]),
        "mean_parasite_damage_per_host": frac_mean(
            [r["mean_parasite_damage_per_host"] for r in runs]
        ),
        "total_contained_waves": sum(r["contained_waves"] for r in runs),
        "total_uncontained_waves": sum(r["uncontained_waves"] for r in runs),
        "total_died_mid_wave": sum(r["died_mid_wave"] for r in runs),
        "total_boundary_breach_events": sum(r["boundary_breach_events"] for r in runs),
        "total_prefix_split_blind_events": sum(
            r["prefix_split_blind_events"] for r in runs
        ),
        "total_sound_alarm_false_positives": sum(
            r["sound_alarm_false_positives"] for r in runs
        ),
        "total_rejected_by_legibility": sum(
            r["rejected_by_legibility"] for r in runs
        ),
        "total_bankrupt_hosts": sum(r["bankrupt_hosts"] for r in runs),
    }


def _serialize_exact(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return frac_to_obj(obj)
    if isinstance(obj, dict):
        return {k: _serialize_exact(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_serialize_exact(v) for v in obj]
    return obj


def run_experiment(
    seeds: Sequence[int],
    *,
    mode: str,
    freeze_receipt: dict[str, Any],
) -> dict[str, Any]:
    zero_altruism = verify_zero_altruistic_reward(ARM_CONFIGS)
    per_arm_runs: dict[str, list[dict[str, Any]]] = {arm.name: [] for arm in ARM_CONFIGS}

    for seed in seeds:
        schedule = generate_seed_schedule(seed)
        for arm in ARM_CONFIGS:
            per_arm_runs[arm.name].append(simulate_arm(schedule, arm))

    arm_summaries = {
        arm.name: summarize_arm(per_arm_runs[arm.name]) for arm in ARM_CONFIGS
    }
    hypotheses, overall_verdict = evaluate_hypotheses(per_arm_runs)

    return _serialize_exact({
        "schema": SCHEMA,
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "mode": mode,
        "seeds": list(seeds),
        "n_seeds": len(seeds),
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "freeze_receipt": freeze_receipt,
        "zero_altruistic_reward_audit": zero_altruism,
        "role_catalog": list(ROLE_CATALOG),
        "arm_configs": [
            {
                "name": arm.name,
                "code_capacity": arm.code_capacity,
                "causal_obs": arm.causal_obs,
                "boundary_enabled": arm.boundary_enabled,
                "channel_monitored": arm.channel_monitored,
                "max_delay_d": arm.max_delay_d,
                "max_drops_b": arm.max_drops_b,
                "window_w": arm.window_w,
                "oneway_upkeep": arm.oneway_upkeep,
                "formal_role": arm.formal_role,
            }
            for arm in ARM_CONFIGS
        ],
        "overall_verdict": overall_verdict,
        "hypotheses": hypotheses,
        "arm_summaries": arm_summaries,
        "per_arm_runs": per_arm_runs,
    })


def write_append_only(out_dir: Path, out_name: str, payload: Mapping[str, Any]) -> Path:
    """Write JSON into a fresh append-only output path without overwriting."""
    out_file = out_dir.joinpath(out_name)
    if out_dir.exists() or out_file.exists():
        raise FileExistsError(
            f"append-only guard refused to overwrite existing path: {out_dir}"
        )
    out_dir.mkdir(parents=True, exist_ok=False)
    rendered = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    out_file.write_text(rendered, encoding="utf-8")
    return out_file


def _parse_seed_list(raw: str) -> tuple[int, ...]:
    parts = [p.strip() for p in raw.split(",") if p.strip()]
    if not parts:
        raise ValueError("seed list must be non-empty")
    return tuple(int(p) for p in parts)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run genesis-seam-b-v1 zero-float, zero-altruism experiment."
    )
    parser.add_argument(
        "--mode",
        choices=("dev", "heldout"),
        required=True,
        help="Execution mode: dev (seeds 1..3 only) or heldout (seeds 60001..60024, freeze required).",
    )
    parser.add_argument(
        "--allow-unfrozen-dev",
        action="store_true",
        help="Allow running dev seeds (1..3) without a verified FREEZE-SPEC.json.",
    )
    parser.add_argument(
        "--seeds",
        type=str,
        default="",
        help="Optional comma-separated seed list (dev mode only; must be subset of 1..3).",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        required=True,
        help="Fresh append-only output directory (must not already exist).",
    )
    parser.add_argument(
        "--out-name",
        type=str,
        default="",
        help="Optional JSON filename inside --out-dir.",
    )
    args = parser.parse_args(argv)

    exp_dir = Path(__file__).resolve().parent
    freeze_path = exp_dir.joinpath("FREEZE-SPEC.json")

    if args.mode == "dev":
        seeds = _parse_seed_list(args.seeds) if args.seeds else DEV_SEEDS
        bad_seeds = [s for s in seeds if s not in DEV_SEEDS]
        if bad_seeds:
            sys.stderr.write(
                f"ERROR: --mode dev only allows DEV_SEEDS {DEV_SEEDS}; refused {bad_seeds}\n"
            )
            return 2
        if args.allow_unfrozen_dev:
            freeze_receipt: dict[str, Any] = {
                "ok": False,
                "reason": "unfrozen_dev_mode_allowed",
                "verified": 0,
            }
        else:
            freeze_receipt = verify_freeze_spec_local(exp_dir, freeze_path)
            if not freeze_receipt.get("ok"):
                sys.stderr.write(
                    f"ERROR: freeze verification failed: {freeze_receipt}\n"
                )
                return 3
        out_name = args.out_name or "seam_b_dev.json"
    else:
        if args.allow_unfrozen_dev:
            sys.stderr.write(
                "ERROR: --allow-unfrozen-dev is forbidden in --mode heldout\n"
            )
            return 2
        if args.seeds:
            sys.stderr.write(
                "ERROR: custom --seeds is forbidden in --mode heldout (must use 60001..60024)\n"
            )
            return 2
        freeze_receipt = verify_freeze_spec_local(exp_dir, freeze_path)
        if not freeze_receipt.get("ok"):
            sys.stderr.write(
                f"ERROR: heldout run refused; freeze verification failed: {freeze_receipt}\n"
            )
            return 3
        seeds = HELDOUT_SEEDS
        out_name = args.out_name or "seam_b_heldout.json"

    if args.out_dir.exists() or args.out_dir.joinpath(out_name).exists():
        sys.stderr.write(
            f"ERROR: append-only guard refused existing output path: {args.out_dir}\n"
        )
        return 4

    payload = run_experiment(seeds, mode=args.mode, freeze_receipt=freeze_receipt)
    written = write_append_only(args.out_dir, out_name, payload)
    sys.stdout.write(f"WROTE {written}\n")
    sys.stdout.write(f"OVERALL_VERDICT {payload['overall_verdict']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
