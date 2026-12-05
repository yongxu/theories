"""HA2-T1 stress lab simulator: negative aesthetics, satiation repulsion, dissonant excursion,
rupture vs. trauma, and wabi-sabi slack.

Each mechanism mirrors one theorem of
`AestheticCognitionMirror/NegativeAestheticsAndRupture.lean` (phase-1 Lean is not compiled here):

* H1 `satiation_repulsion_escapes_tong_vs_luan`
* H2 `monotone_consonance_trapped_vs_dissonant_excursion`
* H3 `excursion_exceeding_headroom_causes_irreversible_trauma`
* H4 `wabi_sabi_asymmetry_preserves_slack_and_open_future`
* WALL-T1: what the Lean does not cover -- an excursion planned within headroom but hit by
  external shocks after commitment, so its realized draw is not bounded by the plan.

The simulator randomizes what the theorems quantify over (headrooms, push sizes, landscapes,
shock sequences, perturbations) and adds the noise the theorems leave out. Every random draw
comes from `rng_for(hypothesis, arm, seed)`, a string-seeded `random.Random`, so runs are
reproducible and independent of PYTHONHASHSEED.
"""

from __future__ import annotations

import math
import random
from typing import Dict, List


def rng_for(hyp: str, arm: str, seed: int) -> random.Random:
    return random.Random(f"ha2-t1|{hyp}|{arm}|{seed}")


# --------------------------------------------------------------------------------------------
# H1: two-sided satiation / disgust sandwich
# --------------------------------------------------------------------------------------------

H1_ARMS = ("ZeroRepulsion", "BoundedRepulsion", "ExcessRepulsion")
H1_STEPS = 60
H1_MOTIFS = 50
H1_FLOOR = 10


def run_satiation(seed: int, arm: str, steps: int = H1_STEPS) -> Dict[str, object]:
    """One agent at constant repulsion. Within headroom a push dips the reserve by the push plus
    a small jitter in {0, 1} that never exceeds the headroom, then recovers; over headroom the
    push is taken from the reserve and nothing below the floor recovers."""
    if arm not in H1_ARMS:
        raise ValueError(f"unknown H1 arm {arm!r}")
    rng = rng_for("H1", arm, seed)
    floor = H1_FLOOR
    headroom = rng.randint(4, 8)
    res = floor + headroom
    if arm == "ZeroRepulsion":
        rep = 0
    elif arm == "BoundedRepulsion":
        rep = rng.randint(1, headroom - 1)
    else:
        rep = headroom + rng.randint(1, 4)
    motif = rng.randrange(H1_MOTIFS)
    visited = {motif}
    sat = 0
    min_res = res
    breach_steps: List[int] = []
    for t in range(steps):
        if floor + rep <= res:
            if rep > 0:
                jitter = rng.randint(0, 1)
                dip = res - min(rep + jitter, res - floor)
                min_res = min(min_res, dip)
                motif = (motif + rng.randint(1, H1_MOTIFS - 1)) % H1_MOTIFS
                visited.add(motif)
                sat = 0
            else:
                sat += 1
        else:
            res = max(0, res - rep)
            min_res = min(min_res, res)
        if res < floor:
            breach_steps.append(t)
    return {
        "headroom": headroom,
        "rep": rep,
        "diversity": len(visited),
        "satiation": sat,
        "min_res": min_res,
        "final_res": res,
        "breached": bool(breach_steps),
        "breach_persistent": bool(breach_steps) and len(breach_steps) == steps - breach_steps[0],
        "floor": floor,
    }


# --------------------------------------------------------------------------------------------
# H2: monotone consonance trap vs. bounded dissonant excursion
# --------------------------------------------------------------------------------------------

H2_ARMS = ("MonotoneClimber", "FundedExcursion", "UnfundedExcursion")
H2_STEPS = 200
H2_FLOOR = 5
H2_DITHER = 0.10


def make_landscape(rng: random.Random) -> Dict[str, object]:
    """A 1-D landscape: a rising shallow basin ending in a peak, a V-shaped dissonant barrier, a
    flat plateau strictly above the peak, and a low tail. The direct path's total draw equals the
    barrier depth."""
    peak = rng.randint(3, 6)
    values = list(range(peak + 1))  # sites 0..peak rise to the shallow peak value `peak`
    depth = rng.randint(2, min(5, peak))
    down = rng.randint(1, 3)
    up = rng.randint(1, 3)
    bottom = peak - depth
    for i in range(1, down + 1):
        values.append(peak - (-(-depth * i // down)))  # ceil keeps every barrier site below the peak
    for i in range(1, up):
        values.append(bottom + ((peak - bottom) * i) // up)
    # bottom of the V is at least once at `bottom`; barrier values stay strictly below the peak
    plateau_value = peak + rng.randint(1, 3)
    plateau_width = rng.randint(2, 4)
    plateau_start = len(values)
    values.extend([plateau_value] * plateau_width)
    values.extend([0] * rng.randint(2, 4))
    barrier = values[peak + 1:plateau_start]
    if not barrier or max(barrier) >= peak or min(barrier) != bottom:
        raise RuntimeError("landscape construction violated its barrier invariant")
    return {
        "values": values,
        "peak_site": peak,
        "peak_value": peak,
        "depth": depth,
        "plateau_start": plateau_start,
        "plateau_value": plateau_value,
    }


def _path_draw(values: List[int], a: int, b: int) -> int:
    return max(0, values[a] - values[b])


def run_landscape(seed: int, arm: str, steps: int = H2_STEPS) -> Dict[str, object]:
    """MonotoneClimber: moves only to adjacent sites that do not lower consonance (random
    tie-break, stays if none). Excursion arms: climb monotonically; at a site with no monotone
    move, explore away from visited sites, taking any adjacent move whose draw fits the guard
    `floor + draw <= res` and paying it; with probability `H2_DITHER` take a random admissible
    move instead."""
    if arm not in H2_ARMS:
        raise ValueError(f"unknown H2 arm {arm!r}")
    rng = rng_for("H2", arm, seed)
    land = make_landscape(rng)
    values: List[int] = land["values"]  # type: ignore[assignment]
    depth = int(land["depth"])
    floor = H2_FLOOR
    if arm == "FundedExcursion":
        budget = depth + rng.randint(0, 3)
    elif arm == "UnfundedExcursion":
        budget = depth - rng.randint(1, depth)
    else:
        budget = 0
    res = floor + budget
    pos = 0
    visited = {0}
    crossed = False
    min_res = res
    n = len(values)
    for _ in range(steps):
        nbrs = [q for q in (pos - 1, pos + 1) if 0 <= q < n]
        mono = [q for q in nbrs if values[q] >= values[pos]]
        if arm == "MonotoneClimber":
            if mono:
                pos = rng.choice(mono)
        else:
            admissible = [q for q in nbrs if floor + _path_draw(values, pos, q) <= res]
            if not admissible:
                break
            if rng.random() < H2_DITHER:
                q = rng.choice(admissible)
            else:
                ups = [q for q in mono if q in admissible]
                fresh_ups = [q for q in ups if q not in visited]
                fresh = [q for q in admissible if q not in visited]
                if fresh_ups:
                    q = rng.choice(fresh_ups)
                elif fresh:
                    q = rng.choice(fresh)
                elif ups:
                    q = rng.choice(ups)
                else:
                    q = rng.choice(admissible)
            res -= _path_draw(values, pos, q)
            pos = q
            min_res = min(min_res, res)
        visited.add(pos)
        if values[pos] > land["peak_value"] and pos > land["peak_site"]:
            crossed = True
            break
    return {
        "depth": depth,
        "budget": budget,
        "crossed": crossed,
        "min_res": min_res,
        "floor_kept": min_res >= floor,
        "final_pos": pos,
    }


# --------------------------------------------------------------------------------------------
# H3: trauma margin wall
# --------------------------------------------------------------------------------------------

H3_ARMS = ("SubHeadroomShocks", "OverHeadroomFirstShock")
H3_STEPS = 100
H3_FLOOR = 10


def shock_step(floor: int, res: int, shock: int) -> int:
    """`shockStep` of the Lean: full recovery within headroom, loss otherwise."""
    return res if floor + shock <= res else max(0, res - shock)


def run_trauma(seed: int, arm: str, steps: int = H3_STEPS) -> Dict[str, object]:
    if arm not in H3_ARMS:
        raise ValueError(f"unknown H3 arm {arm!r}")
    rng = rng_for("H3", arm, seed)
    floor = H3_FLOOR
    headroom = rng.randint(3, 10)
    res0 = floor + headroom
    if arm == "SubHeadroomShocks":
        shocks = [rng.randint(0, headroom) for _ in range(steps)]
    else:
        shocks = [headroom + rng.randint(1, 5)] + [rng.randint(0, headroom) for _ in range(steps - 1)]
    res = res0
    below = []
    for s in shocks:
        res = shock_step(floor, res, s)
        below.append(res < floor)
    return {
        "headroom": headroom,
        "always_at_res0": all(not b for b in below) and res == res0,
        "below_from_first_on": all(below),
        "ever_below": any(below),
    }


# --------------------------------------------------------------------------------------------
# H4: wabi-sabi slack vs. dead perfection vs. chaotic breakdown
# --------------------------------------------------------------------------------------------

H4_ARMS = ("WabiSabi", "DeadPerfection", "ChaoticBreakdown")
H4_STEPS = 50
H4_FLOOR = 10


def run_craft(seed: int, arm: str, steps: int = H4_STEPS) -> Dict[str, object]:
    """Perturbations `delta` in {0, 1, 2} each step. Slack absorbs a perturbation that fits it;
    the excess is drawn from the reserve. A co-creation offer of size 1 arrives each step and is
    accepted when `fill + delta + 1 <= cap`."""
    if arm not in H4_ARMS:
        raise ValueError(f"unknown H4 arm {arm!r}")
    rng = rng_for("H4", arm, seed)
    floor = H4_FLOOR
    cap = 20
    if arm == "WabiSabi":
        slack = rng.randint(2, 5)
        res = floor + rng.randint(3, 8)
    elif arm == "DeadPerfection":
        slack = 0
        res = floor + rng.randint(3, 8)
    else:
        slack = 0
        res = floor - rng.randint(1, 3)
    fill = cap - slack
    accepted = 0
    viable_steps = 0
    for _ in range(steps):
        delta = rng.randint(0, 2)
        if delta > slack:
            res = max(0, res - (delta - slack))
        if fill + delta + 1 <= cap:
            accepted += 1
        if res >= floor:
            viable_steps += 1
    return {
        "slack": slack,
        "survived": res >= floor and viable_steps == steps,
        "cocreation_rate": accepted / steps,
        "final_res": res,
    }


# --------------------------------------------------------------------------------------------
# WALL-T1: stochastic overload of a bounded excursion
# --------------------------------------------------------------------------------------------

WALL_ARMS = ("LowShockVariance", "HighShockVariance")
WALL_SIGMA = {"LowShockVariance": 0.3, "HighShockVariance": 3.0}
WALL_FLOOR = 10


def run_wall(seed: int, arm: str) -> Dict[str, object]:
    """An excursion across a barrier of `width` steps plans a total draw `planned` that leaves a
    margin of 1 or 2 below the headroom (so the Lean's sub-headroom premise holds for the plan).
    After commitment each step's draw is increased by the positive part of a rounded Gaussian
    external shock; the guard cannot refuse it. Breach = reserve below the floor at any step."""
    if arm not in WALL_ARMS:
        raise ValueError(f"unknown WALL arm {arm!r}")
    rng = rng_for("WALL-T1", arm, seed)
    sigma = WALL_SIGMA[arm]
    floor = WALL_FLOOR
    width = rng.randint(2, 4)
    margin = rng.randint(1, 2)
    planned_steps = [rng.randint(1, 3) for _ in range(width)]
    planned = sum(planned_steps)
    headroom = planned + margin
    res = floor + headroom
    breached = False
    for d in planned_steps:
        shock = max(0, int(round(rng.gauss(0.0, sigma))))
        res -= d + shock
        if res < floor:
            breached = True
    return {"planned": planned, "headroom": headroom, "breached": breached}


# --------------------------------------------------------------------------------------------
# Statistics
# --------------------------------------------------------------------------------------------


def fisher_one_sided(a_hits: int, a_n: int, b_hits: int, b_n: int) -> float:
    """One-sided Fisher exact p-value for H1: rate(a) > rate(b)."""
    total_hits = a_hits + b_hits
    n = a_n + b_n
    denom = math.comb(n, total_hits)
    p = 0.0
    for k in range(a_hits, min(a_n, total_hits) + 1):
        p += math.comb(a_n, k) * math.comb(b_n, total_hits - k) / denom
    return min(1.0, p)


def rate(rows: List[Dict[str, object]], key: str) -> float:
    if not rows:
        raise ValueError("empty arm")
    return sum(1 for r in rows if r[key]) / len(rows)
