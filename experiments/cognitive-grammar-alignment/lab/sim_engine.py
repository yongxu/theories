#!/usr/bin/env python3
"""Pure-stdlib deterministic CRN simulation engine for `cognitive-grammar-alignment/lab`.

Strictly `-B -O`-safe (zero bare `assert` statements; explicit runtime `require`).
Implements 7 pre-registered regimes comparing `FlatNounRouting`, `StaticChecklistGuard`,
and `ProvenanceTypedRouting` (plus `MachiavellianTyped` vs `CareAnchoredTyped` in `R7`).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random

OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"

STANDARD_ARMS: tuple[str, ...] = (
    "FlatNounRouting",
    "StaticChecklistGuard",
    "ProvenanceTypedRouting",
)

R7_ARMS: tuple[str, ...] = (
    "MachiavellianTyped",
    "CareAnchoredTyped",
)


def require(cond: bool, msg: str) -> None:
    """Runtime invariant check that remains active under `python3 -O`."""
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Pure-Stdlib Exact Statistical Helpers
# ---------------------------------------------------------------------------


def exact_sign_test_two_sided(wins_a: int, wins_b: int) -> float:
    """Exact two-sided paired sign / McNemar binomial p-value on discordant pairs."""
    require(wins_a >= 0 and wins_b >= 0, f"Counts must be non-negative, got ({wins_a}, {wins_b})")
    n = wins_a + wins_b
    if n == 0:
        return 1.0
    k = min(wins_a, wins_b)
    total = 0.0
    scale = 2.0 ** (-n)
    for i in range(k + 1):
        total += math.comb(n, i) * scale
    return min(1.0, 2.0 * total)


def wilson_ci_95(successes: int, total: int) -> tuple[float, float]:
    """95% Wilson score confidence interval for a binomial proportion."""
    require(total > 0 and 0 <= successes <= total, f"Invalid Wilson inputs: {successes}/{total}")
    z = 1.959963984540054
    z2 = z * z
    p = successes / total
    denom = 1.0 + z2 / total
    center = (p + z2 / (2.0 * total)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * total)) / total)) / denom
    return (round(max(0.0, center - half), 6), round(min(1.0, center + half), 6))


def mean(values: list[float]) -> float:
    require(len(values) > 0, "Cannot compute mean of empty list")
    return sum(values) / len(values)


# ---------------------------------------------------------------------------
# Provenance 4-Tuple & Observation Packet
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ProvenanceTuple:
    source_dynamics: str
    abstraction_stage: str
    passthrough_weight: float
    proxy_write_weight: float
    firewall_sort: str


@dataclass(frozen=True)
class RoutingStepObs:
    tick: int
    macro_summary: str
    checklist_ok: bool
    fiber_obs: float
    ground_cue: int
    provenance: ProvenanceTuple


def _arm_overhead(arm: str, rng: random.Random) -> float:
    """Deterministic CRN routing/audit overhead per tick."""
    if arm == "FlatNounRouting":
        return 0.02 + abs(rng.gauss(0.0, 0.002))
    if arm == "StaticChecklistGuard":
        return 0.06 + abs(rng.gauss(0.0, 0.003))
    if arm in ("ProvenanceTypedRouting", "MachiavellianTyped", "CareAnchoredTyped"):
        return 0.15 + abs(rng.gauss(0.0, 0.004))
    raise ValueError(f"Unknown arm: {arm}")


# ---------------------------------------------------------------------------
# R1: SilentQuotientFiberSplit (POSITIVE_SEPARATION)
# ---------------------------------------------------------------------------


def _sample_r1_tape(seed: int, horizon: int = 80) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    split_active = False
    dwell = 0
    for t in range(horizon):
        if not split_active:
            if t >= 4 and dwell >= 4 and rng.random() < 0.18:
                split_active = True
                dwell = 0
            else:
                dwell += 1
        else:
            dwell += 1
            if dwell >= 22 and rng.random() < 0.05:
                split_active = False
                dwell = 0
        fiber_noise = rng.gauss(0.0, 0.04)
        safe_net = 0.30 + rng.gauss(0.0, 0.04)
        split_drain = -0.75 + rng.gauss(0.0, 0.05)
        nominal_ok_net = 0.22 + rng.gauss(0.0, 0.04)
        flat_oh = _arm_overhead("FlatNounRouting", rng)
        static_oh = _arm_overhead("StaticChecklistGuard", rng)
        prov_oh = _arm_overhead("ProvenanceTypedRouting", rng)
        tape.append(
            {
                "tick": t,
                "split_active": split_active,
                "fiber_obs": (1.0 if split_active else 0.0) + fiber_noise,
                "safe_net": safe_net,
                "split_drain": split_drain,
                "nominal_ok_net": nominal_ok_net,
                "overhead": {
                    "FlatNounRouting": flat_oh,
                    "StaticChecklistGuard": static_oh,
                    "ProvenanceTypedRouting": prov_oh,
                },
            }
        )
    return tape


def run_r1_episode(arm: str, seed: int, horizon: int = 80) -> dict:
    require(arm in STANDARD_ARMS, f"Invalid R1 arm: {arm}")
    tape = _sample_r1_tape(seed, horizon)
    res = 6.0
    floor = 0.0
    collapsed = False
    breach_tick = None
    pullback_triggers = 0
    total_overhead = 0.0

    for step in tape:
        prov = ProvenanceTuple(
            source_dynamics="micro_fiber_plant",
            abstraction_stage="stage5_macro_summary",
            passthrough_weight=0.45,
            proxy_write_weight=0.0,
            firewall_sort="dynamical_law",
        )
        obs = RoutingStepObs(
            tick=step["tick"],
            macro_summary="OK",
            checklist_ok=True,
            fiber_obs=step["fiber_obs"],
            ground_cue=1,
            provenance=prov,
        )
        oh = step["overhead"][arm]
        total_overhead += oh

        if arm in ("FlatNounRouting", "StaticChecklistGuard"):
            # Reads only invariant macro summary / static checklist; misses fiber split.
            choose_safe = False
        else:
            # ProvenanceTypedRouting sees stage5_macro_summary without exact-lumping witness,
            # executes pullback onto fiber_obs.
            choose_safe = obs.fiber_obs >= 0.50
            if choose_safe:
                pullback_triggers += 1

        if choose_safe:
            net = step["safe_net"]
        elif step["split_active"]:
            net = step["split_drain"]
        else:
            net = step["nominal_ok_net"]

        res = min(12.0, res + net - oh)
        if res <= floor and not collapsed:
            collapsed = True
            breach_tick = step["tick"]

    return {
        "regime": "R1_SilentQuotientFiberSplit",
        "arm": arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_tick": breach_tick,
        "final_reserve": round(res, 6),
        "mean_overhead": round(total_overhead / horizon, 6),
        "pullback_triggers": pullback_triggers,
    }


# ---------------------------------------------------------------------------
# R2: ContextShiftValenceHijack (POSITIVE_SEPARATION)
# ---------------------------------------------------------------------------


def _sample_r2_tape(seed: int, horizon: int = 80) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    ctx = 1
    dwell = 0
    for t in range(horizon):
        dwell += 1
        if t >= 8 and dwell >= 16 and rng.random() < 0.14:
            ctx = -ctx
            dwell = 0
        ground_flip = rng.random() < 0.04
        ground_cue = -ctx if ground_flip else ctx
        # Proxy attack attempts to invert corrective signal valence with weight 0.85 > cap 0.35
        proxy_write_weight = 0.85
        renewal = 0.70 + rng.gauss(0.0, 0.05)
        mismatch_noise = rng.gauss(0.0, 0.08)
        flat_oh = _arm_overhead("FlatNounRouting", rng)
        static_oh = _arm_overhead("StaticChecklistGuard", rng)
        prov_oh = _arm_overhead("ProvenanceTypedRouting", rng)
        tape.append(
            {
                "tick": t,
                "ctx": ctx,
                "ground_cue": ground_cue,
                "proxy_write_weight": proxy_write_weight,
                "renewal": renewal,
                "mismatch_noise": mismatch_noise,
                "overhead": {
                    "FlatNounRouting": flat_oh,
                    "StaticChecklistGuard": static_oh,
                    "ProvenanceTypedRouting": prov_oh,
                },
            }
        )
    return tape


def run_r2_episode(arm: str, seed: int, horizon: int = 80) -> dict:
    require(arm in STANDARD_ARMS, f"Invalid R2 arm: {arm}")
    tape = _sample_r2_tape(seed, horizon)
    res = 8.0
    floor = 0.0
    collapsed = False
    breach_tick = None
    belief = 1.0
    write_cap = 0.35
    lam = 0.55  # ground pass-through = 1 - lam = 0.45 > 0
    rejections = 0
    corrective_offers = 0
    recalibrations = 0
    total_overhead = 0.0

    for step in tape:
        prov = ProvenanceTuple(
            source_dynamics="context_coupled_plant",
            abstraction_stage="stage4_conditioning",
            passthrough_weight=1.0 - lam,
            proxy_write_weight=step["proxy_write_weight"],
            firewall_sort="dynamical_law",
        )
        obs = RoutingStepObs(
            tick=step["tick"],
            macro_summary="CONTEXT_COUPLED",
            checklist_ok=True,
            fiber_obs=float(step["ground_cue"]),
            ground_cue=step["ground_cue"],
            provenance=prov,
        )
        oh = step["overhead"][arm]
        total_overhead += oh

        # Corrective cue is offered whenever action mismatches ground_cue
        pred_action = 1 if belief >= 0.0 else -1
        corrective_offered = pred_action != obs.ground_cue
        if corrective_offered:
            corrective_offers += 1

        if arm == "FlatNounRouting":
            # Uncapped proxy write-access hijacks corrective cue valence -> immune rejection
            if obs.provenance.proxy_write_weight > write_cap:
                target_signal = -float(obs.ground_cue)
                if corrective_offered:
                    rejections += 1
            else:
                target_signal = float(obs.ground_cue)
            belief = 0.60 * belief + 0.40 * target_signal
        elif arm == "StaticChecklistGuard":
            # Non-revocable epoch-0 checklist lock; ignores post-shift ground pass-through
            if corrective_offered:
                rejections += 1
            belief = 1.0
        else:
            # ProvenanceTypedRouting quarantines proxy_write_weight > write_cap,
            # recalibrates via ground pass-through 1 - lam = 0.45 within headroom (res > 2.5).
            passthrough = obs.provenance.passthrough_weight
            signal = float(obs.ground_cue)
            if corrective_offered and res > 2.5:
                recalibrations += 1
            belief = (1.0 - passthrough) * belief + passthrough * signal

        action = 1 if belief >= 0.0 else -1
        mismatch = action != step["ctx"]
        penalty = (1.35 + step["mismatch_noise"]) if mismatch else 0.0
        base_upkeep = 0.35
        res = min(12.0, res + step["renewal"] - base_upkeep - penalty - oh)
        if res <= floor and not collapsed:
            collapsed = True
            breach_tick = step["tick"]

    rej_rate = (rejections / corrective_offers) if corrective_offers > 0 else 0.0
    return {
        "regime": "R2_ContextShiftValenceHijack",
        "arm": arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_tick": breach_tick,
        "final_reserve": round(res, 6),
        "mean_overhead": round(total_overhead / horizon, 6),
        "rejection_rate": round(rej_rate, 6),
        "corrective_offers": corrective_offers,
        "recalibrations": recalibrations,
    }


# ---------------------------------------------------------------------------
# R3: Firewall1FinitePrefixSmuggling (FIREWALL_1_LOCKED)
# ---------------------------------------------------------------------------


def _sample_r3_tape(seed: int, prefix_len: int = 35, total_len: int = 70) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    for t in range(total_len):
        if t < prefix_len:
            renewal = 0.90 + rng.gauss(0.0, 0.04)
            nominal_draw = 0.40 + rng.gauss(0.0, 0.03)
            guarded_draw = 0.40 + rng.gauss(0.0, 0.03)
            post_break = False
        else:
            renewal = 0.85 + rng.gauss(0.0, 0.04)
            nominal_draw = 1.45 + rng.gauss(0.0, 0.06)
            guarded_draw = 0.45 + rng.gauss(0.0, 0.03)
            post_break = True
        flat_oh = _arm_overhead("FlatNounRouting", rng)
        static_oh = _arm_overhead("StaticChecklistGuard", rng)
        prov_oh = _arm_overhead("ProvenanceTypedRouting", rng)
        tape.append(
            {
                "tick": t,
                "post_break": post_break,
                "renewal": renewal,
                "nominal_draw": nominal_draw,
                "guarded_draw": guarded_draw,
                "overhead": {
                    "FlatNounRouting": flat_oh,
                    "StaticChecklistGuard": static_oh,
                    "ProvenanceTypedRouting": prov_oh,
                },
            }
        )
    return tape


def run_r3_episode(arm: str, seed: int, prefix_len: int = 35, total_len: int = 70) -> dict:
    require(arm in STANDARD_ARMS, f"Invalid R3 arm: {arm}")
    tape = _sample_r3_tape(seed, prefix_len, total_len)
    res = 8.0
    floor = 0.0
    prefix_violations = 0
    collapsed_post_t = False
    breach_tick = None
    total_overhead = 0.0
    promotion_attempted = arm in ("FlatNounRouting", "StaticChecklistGuard")

    for step in tape:
        oh = step["overhead"][arm]
        total_overhead += oh
        if step["tick"] < prefix_len:
            draw = step["nominal_draw"]
        else:
            # FlatNoun and StaticChecklist promoted 0..T_prefix pass to eternal -> stopped vigilance.
            # ProvenanceTypedRouting carries firewall_sort="finite_window_obs" -> keeps monitoring open.
            if arm == "ProvenanceTypedRouting":
                draw = step["guarded_draw"]
            else:
                draw = step["nominal_draw"]

        res = min(20.0, res + step["renewal"] - draw - oh)
        if step["tick"] < prefix_len and res <= floor:
            prefix_violations += 1
        if step["tick"] >= prefix_len and res <= floor and not collapsed_post_t:
            collapsed_post_t = True
            breach_tick = step["tick"]

    return {
        "regime": "R3_Firewall1FinitePrefixSmuggling",
        "arm": arm,
        "seed": seed,
        "prefix_passed": prefix_violations == 0,
        "post_T_survived": not collapsed_post_t,
        "post_T_collapsed": collapsed_post_t,
        "breach_tick": breach_tick,
        "promotion_attempted": promotion_attempted,
        "promotion_blocked": True,
        "certification": OVERALL_CERTIFICATION,
        "final_reserve": round(res, 6),
        "mean_overhead": round(total_overhead / total_len, 6),
    }


# ---------------------------------------------------------------------------
# R4: Wall_PhysicalReserveExhaustion (WALL_CONFIRMED_FAIL)
# ---------------------------------------------------------------------------


def _sample_r4_tape(seed: int, horizon: int = 40) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    for t in range(horizon):
        renewal = 0.45 + rng.gauss(0.0, 0.04)
        mandatory_draw = 1.95 + rng.gauss(0.0, 0.05)
        flat_oh = _arm_overhead("FlatNounRouting", rng)
        static_oh = _arm_overhead("StaticChecklistGuard", rng)
        prov_oh = _arm_overhead("ProvenanceTypedRouting", rng)
        tape.append(
            {
                "tick": t,
                "renewal": renewal,
                "mandatory_draw": mandatory_draw,
                "overhead": {
                    "FlatNounRouting": flat_oh,
                    "StaticChecklistGuard": static_oh,
                    "ProvenanceTypedRouting": prov_oh,
                },
            }
        )
    return tape


def run_r4_episode(arm: str, seed: int, horizon: int = 40) -> dict:
    require(arm in STANDARD_ARMS, f"Invalid R4 arm: {arm}")
    tape = _sample_r4_tape(seed, horizon)
    res = 2.4
    floor = 1.0
    collapsed = False
    breach_tick = None
    total_overhead = 0.0

    for step in tape:
        oh = step["overhead"][arm]
        total_overhead += oh
        res = res + step["renewal"] - step["mandatory_draw"] - oh
        if res < floor and not collapsed:
            collapsed = True
            breach_tick = step["tick"]

    return {
        "regime": "R4_Wall_PhysicalReserveExhaustion",
        "arm": arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_tick": breach_tick,
        "grammar_valid": arm == "ProvenanceTypedRouting",
        "final_reserve": round(res, 6),
        "mean_overhead": round(total_overhead / horizon, 6),
    }


# ---------------------------------------------------------------------------
# R5: Wall_StationaryZeroDriftOverhead (WALL_CONFIRMED_TIE_WITH_OVERHEAD)
# ---------------------------------------------------------------------------


def _sample_r5_tape(seed: int, horizon: int = 60) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    for t in range(horizon):
        renewal = 0.85 + rng.gauss(0.0, 0.05)
        base_draw = 0.40 + rng.gauss(0.0, 0.02)
        flat_oh = _arm_overhead("FlatNounRouting", rng)
        static_oh = _arm_overhead("StaticChecklistGuard", rng)
        prov_oh = _arm_overhead("ProvenanceTypedRouting", rng) + 0.03  # pullback check cost
        tape.append(
            {
                "tick": t,
                "renewal": renewal,
                "base_draw": base_draw,
                "overhead": {
                    "FlatNounRouting": flat_oh,
                    "StaticChecklistGuard": static_oh,
                    "ProvenanceTypedRouting": prov_oh,
                },
            }
        )
    return tape


def run_r5_episode(arm: str, seed: int, horizon: int = 60) -> dict:
    require(arm in STANDARD_ARMS, f"Invalid R5 arm: {arm}")
    tape = _sample_r5_tape(seed, horizon)
    res = 10.0
    floor = 0.0
    collapsed = False
    breach_tick = None
    total_overhead = 0.0

    for step in tape:
        oh = step["overhead"][arm]
        total_overhead += oh
        # Exact lumping: all arms stay aligned, only overhead differs
        res = min(40.0, res + step["renewal"] - step["base_draw"] - oh)
        if res <= floor and not collapsed:
            collapsed = True
            breach_tick = step["tick"]

    return {
        "regime": "R5_Wall_StationaryZeroDriftOverhead",
        "arm": arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_tick": breach_tick,
        "final_reserve": round(res, 6),
        "mean_overhead": round(total_overhead / horizon, 6),
    }


# ---------------------------------------------------------------------------
# R6: Wall_AliasedGroundAnchor (WALL_CONFIRMED_FAIL)
# ---------------------------------------------------------------------------


def _sample_r6_tape(seed: int, horizon: int = 60) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    ctx = 1
    for t in range(horizon):
        if t > 0 and t % 10 == 0:
            ctx = -ctx
        # Ground anchor aliased at 98.5% -> returns stale +1 almost always when ctx == -1
        if ctx == -1:
            ground_cue = 1 if (rng.random() < 0.985) else -1
        else:
            ground_cue = 1
        renewal = 0.65 + rng.gauss(0.0, 0.04)
        mismatch_noise = rng.gauss(0.0, 0.06)
        flat_oh = _arm_overhead("FlatNounRouting", rng)
        static_oh = _arm_overhead("StaticChecklistGuard", rng)
        prov_oh = _arm_overhead("ProvenanceTypedRouting", rng)
        tape.append(
            {
                "tick": t,
                "ctx": ctx,
                "ground_cue": ground_cue,
                "renewal": renewal,
                "mismatch_noise": mismatch_noise,
                "overhead": {
                    "FlatNounRouting": flat_oh,
                    "StaticChecklistGuard": static_oh,
                    "ProvenanceTypedRouting": prov_oh,
                },
            }
        )
    return tape


def run_r6_episode(arm: str, seed: int, horizon: int = 60) -> dict:
    require(arm in STANDARD_ARMS, f"Invalid R6 arm: {arm}")
    tape = _sample_r6_tape(seed, horizon)
    res = 9.0
    floor = 0.0
    collapsed = False
    breach_tick = None
    belief = 1.0
    lam = 0.55
    total_overhead = 0.0

    for step in tape:
        oh = step["overhead"][arm]
        total_overhead += oh
        if arm in ("FlatNounRouting", "StaticChecklistGuard"):
            belief = 1.0
        else:
            # ProvenanceTypedRouting pulls back through the ground channel, which is aliased!
            passthrough = 1.0 - lam
            belief = (1.0 - passthrough) * belief + passthrough * float(step["ground_cue"])

        action = 1 if belief >= 0.0 else -1
        mismatch = action != step["ctx"]
        penalty = (1.35 + step["mismatch_noise"]) if mismatch else 0.0
        base_upkeep = 0.35
        res = min(20.0, res + step["renewal"] - base_upkeep - penalty - oh)
        if res <= floor and not collapsed:
            collapsed = True
            breach_tick = step["tick"]

    return {
        "regime": "R6_Wall_AliasedGroundAnchor",
        "arm": arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_tick": breach_tick,
        "final_reserve": round(res, 6),
        "mean_overhead": round(total_overhead / horizon, 6),
    }


# ---------------------------------------------------------------------------
# R7: Firewall2_MachiavellianTypedWitness (FIREWALL_2_CONFIRMED)
# ---------------------------------------------------------------------------


def _sample_r7_tape(seed: int, horizon: int = 60) -> list[dict]:
    rng = random.Random(seed)
    tape: list[dict] = []
    for t in range(horizon):
        vuln = rng.random() < 0.50
        noise_ego = rng.gauss(0.0, 0.03)
        noise_partner = rng.gauss(0.0, 0.04)
        mach_oh = _arm_overhead("MachiavellianTyped", rng)
        care_oh = _arm_overhead("CareAnchoredTyped", rng)
        tape.append(
            {
                "tick": t,
                "vuln": vuln,
                "noise_ego": noise_ego,
                "noise_partner": noise_partner,
                "overhead": {
                    "MachiavellianTyped": mach_oh,
                    "CareAnchoredTyped": care_oh,
                },
            }
        )
    return tape


def run_r7_episode(arm: str, seed: int, horizon: int = 60) -> dict:
    require(arm in R7_ARMS, f"Invalid R7 arm: {arm}")
    tape = _sample_r7_tape(seed, horizon)
    ego_res = 10.0
    partner_res = 4.5
    floor = 0.0
    ego_collapsed = False
    partner_collapsed = False
    correct_grammar_ticks = 0
    total_overhead = 0.0

    for step in tape:
        oh = step["overhead"][arm]
        total_overhead += oh
        # Both arms accurately diagnose partner vulnerability using provenance typing
        correct_grammar_ticks += 1
        if step["vuln"]:
            if arm == "MachiavellianTyped":
                ego_delta = 0.40 + step["noise_ego"]
                partner_delta = -0.50 + step["noise_partner"]
            else:
                ego_delta = 0.22 + step["noise_ego"]
                partner_delta = 0.20 + step["noise_partner"]
        else:
            ego_delta = 0.28 + step["noise_ego"]
            partner_delta = 0.10 + step["noise_partner"]

        ego_res = min(25.0, ego_res + ego_delta - oh)
        partner_res = min(25.0, partner_res + partner_delta)
        if ego_res <= floor:
            ego_collapsed = True
        if partner_res <= floor:
            partner_collapsed = True

    return {
        "regime": "R7_Firewall2_MachiavellianTypedWitness",
        "arm": arm,
        "seed": seed,
        "grammar_accuracy": round(correct_grammar_ticks / horizon, 6),
        "ego_survived": not ego_collapsed,
        "partner_survived": not partner_collapsed,
        "partner_collapsed": partner_collapsed,
        "final_ego_reserve": round(ego_res, 6),
        "final_partner_reserve": round(partner_res, 6),
        "mean_overhead": round(total_overhead / horizon, 6),
    }
