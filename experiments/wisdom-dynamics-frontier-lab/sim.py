"""Discrete/stochastic boundary simulator for Row `FM3` M1–M5 mechanisms.

Pure Python 3 stdlib + read-only `daoli.trajectory_audit.VilleEProcess`.
Zero bare `assert` statements (`-B -O` safe); zero absolute home paths.
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
from typing import Any

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.trajectory_audit import VilleEProcess  # noqa: E402

DEV_SEEDS: tuple[int, ...] = tuple(range(2001, 2021))
HELD_OUT_SEEDS: tuple[int, ...] = tuple(range(88101, 88181))
N_PER_ARM: int = len(HELD_OUT_SEEDS)

CRITERIA_STATEMENTS: dict[str, str] = {
    "C1_m1_partitioned_vs_central_and_wall": (
        "In M1_partitioned_local_shock, cell 0 collapses on >= 0.90 of seeds while >= 3 surviving cells persist on >= 0.90; "
        "M1_central_bottleneck collapses on >= 0.95 within bound; WALL_M1_correlated_shock fails >= 3 cells on >= 0.95 "
        "(sign test p < 0.01 vs partitioned, ONLINE_REFUTED, NEVER_CERTIFIED_BY_FINITE_LOGS)."
    ),
    "C2_m2_trap_repair_and_deceptive_wall": (
        "M2_suspicion_trap locks trust < 6 and collapses >= 0.95; M2_verifiable_repair recovers trust >= 6 and collapses <= 0.10; "
        "WALL_M2_deceptive_repair_signal shows benign trust proxy >= 6 yet collapses >= 0.90 with 0 pre-alarms "
        "(CONE_UNREFUTABLE_BLIND_SPOT, NEVER_CERTIFIED_BY_FINITE_LOGS, sign test p < 0.01 vs M2_verifiable_repair)."
    ),
    "C3_m3_hormesis_overload_and_wall": (
        "M3_hormetic_band keeps collapse <= 0.05 (Ville false alarms <= 0.125); M3_high_dose_overload collapses >= 0.95 within bound; "
        "WALL_M3_hormetic_threshold_overshoot has 0 pre-t8 collapses yet collapses >= 0.90 (sign test p < 0.01 vs M3_hormetic_band, "
        "ONLINE_REFUTED, NEVER_CERTIFIED_BY_FINITE_LOGS)."
    ),
    "C4_m4_probe_unwind_and_ambient_wall": (
        "M4_dense_probe_erosion collapses >= 0.95; M4_overlay_unwinding keeps collapse <= 0.10 (sign test p < 0.01); "
        "WALL_M4_ambient_zero_margin_drift collapses >= 0.95 with <= 0.05 pre-collapse probe alarms "
        "(CONE_UNREFUTABLE_BLIND_SPOT, NEVER_CERTIFIED_BY_FINITE_LOGS)."
    ),
    "C5_m5_remission_hxaro_and_dual_wall": (
        "M5_periodic_remission stays <= 14 on 1.00 of seeds while M5_prozbul_bypass breaches 14 on 1.00; "
        "M5_hxaro_staggered keeps both partners >= 4 on >= 0.90; WALL_M5_synchronized_dual_drought breaches <= 4 on >= 0.95 "
        "(sign test p < 0.01 vs M5_hxaro_staggered, ONLINE_REFUTED, NEVER_CERTIFIED_BY_FINITE_LOGS)."
    ),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def ceil_steps(span: int, gap: int) -> int:
    if span <= 0:
        return 0
    return (span + gap - 1) // gap


def _ville_flags(flags: list[bool]) -> tuple[bool, float]:
    ep = VilleEProcess(alpha="1/20")
    res = ep.run_betting_kt([1 if f else 0 for f in flags], p0="1/10")
    return (bool(res.refuted), float(res.max_e))


def run_m1(arm: str, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = 25
    floor = 3
    if arm == "M1_central_bottleneck":
        r = 48
        c_floor = 12
        collapsed = False
        collapse_t = None
        bound = ceil_steps(48 - 12, 20 - 16)
        for t in range(1, horizon + 1):
            drain = 20 if rng.random() < 0.7 else 22
            r = max(0, r + 16 - drain)
            if not collapsed and r <= c_floor:
                collapsed = True
                collapse_t = t
        return {"collapsed": collapsed, "collapse_t": collapse_t, "within_bound": (collapse_t is not None and collapse_t <= bound), "surviving_cells": 0 if collapsed else 4}
    cells = [12, 12, 12, 12]
    shocked = {0} if arm == "M1_partitioned_local_shock" else ({0, 1, 2, 3} if arm == "WALL_M1_correlated_shock" else set())
    for _t in range(1, horizon + 1):
        for idx in range(4):
            drain = (6 if rng.random() < 0.7 else 7) if idx in shocked else (3 if rng.random() < 0.5 else 4)
            cells[idx] = max(0, cells[idx] + 4 - drain)
    surviving = sum(1 for c in cells if c > floor)
    return {
        "cell0_collapsed": cells[0] <= floor,
        "surviving_cells": surviving,
        "multi_cell_collapsed": (4 - surviving) >= 3,
    }


def run_m2(arm: str, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = 25
    trust = 3
    trust_floor = 6
    reserve = 15
    floor = 3
    collapsed = False
    flags: list[bool] = []
    if arm == "M2_suspicion_trap":
        for _t in range(1, horizon + 1):
            trust = max(0, trust - (0 if rng.random() < 0.8 else 1))
            drain = 4 if rng.random() < 0.6 else 5
            reserve = max(0, reserve + 2 - drain)
            flags.append(trust < trust_floor)
            if reserve <= floor:
                collapsed = True
        return {"collapsed": collapsed, "trapped": trust < trust_floor}
    if arm == "M2_verifiable_repair":
        for _t in range(1, horizon + 1):
            if trust < trust_floor:
                gain = (1 if rng.random() < 0.6 else 2) if rng.random() < 0.85 else 0
                trust += gain
                drain = 3 if gain > 0 else 4
            else:
                trust += 1
                drain = 2
            reserve = max(0, reserve + 3 - drain)
            if reserve <= floor:
                collapsed = True
        return {"collapsed": collapsed, "recovered": trust >= trust_floor}
    # WALL_M2_deceptive_repair_signal
    proxy_trust = 7
    pre_alarms = 0
    for _t in range(1, horizon + 1):
        extract = 4 if rng.random() < 0.7 else 5
        reserve = max(0, reserve + 2 - extract)
        flags.append(proxy_trust < trust_floor)
        if not collapsed and proxy_trust < trust_floor:
            pre_alarms += 1
        if reserve <= floor:
            collapsed = True
    return {"collapsed": collapsed, "proxy_ok": proxy_trust >= trust_floor, "pre_alarms": pre_alarms}


def run_m3(arm: str, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = 30
    threshold = 5
    r = 24
    floor = 4
    collapsed = False
    collapse_t = None
    pre_t8_collapse = False
    flags: list[bool] = []
    for t in range(1, horizon + 1):
        if arm == "M3_hormetic_band":
            stress = 3
            eff_in = 7 if rng.random() < 0.9 else 6
            drain = 5 if rng.random() < 0.85 else 6
            r = min(30, max(0, r + eff_in - drain))
            flags.append(r < 12 or stress > threshold)
        elif arm == "M3_high_dose_overload":
            stress = 8 if rng.random() < 0.6 else 9
            r = max(0, r + 6 - stress)
            flags.append(stress > threshold)
        else:  # WALL_M3_hormetic_threshold_overshoot
            if t <= 8:
                r = min(30, r + 7 - 5)
            else:
                stress = 7 if rng.random() < 0.5 else 8
                r = max(0, r + 5 - stress)
            flags.append(t > 8)
        if not collapsed and r <= floor:
            collapsed = True
            collapse_t = t
            if t <= 8:
                pre_t8_collapse = True
    alarmed, _wealth = _ville_flags(flags)
    bound = ceil_steps(24 - 4, 2)
    return {
        "collapsed": collapsed,
        "collapse_t": collapse_t,
        "within_bound": (collapse_t is not None and collapse_t <= bound),
        "pre_t8_collapse": pre_t8_collapse,
        "alarmed": alarmed,
    }


def run_m4(arm: str, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = 25
    r = 18
    floor = 3
    collapsed = False
    flags: list[bool] = []
    pre_alarm = False
    over = 6
    for t in range(1, horizon + 1):
        if arm == "M4_dense_probe_erosion":
            probe = 2 if rng.random() < 0.6 else 3
            base_drain = 5 if rng.random() < 0.7 else 6
            r = max(0, r + 6 - (base_drain + probe))
            flags.append(probe > 0 and (base_drain + probe) > 6)
        elif arm == "M4_overlay_unwinding":
            over = max(0, over - 2)
            base_drain = 5 if rng.random() < 0.7 else 6
            r = max(0, r + 6 - (base_drain + over))
            flags.append(False)
        else:  # WALL_M4_ambient_zero_margin_drift
            base_drain = 5 if rng.random() < 0.7 else 6
            r = max(0, r + 3 - base_drain)
            # ambient monitor probes nothing
            flags.append(False)
        if not collapsed and flags[-1]:
            alarmed_now, _ = _ville_flags(flags)
            if alarmed_now:
                pre_alarm = True
        if r <= floor:
            collapsed = True
    return {"collapsed": collapsed, "pre_alarm": pre_alarm, "final_overlay": over}


def run_m5(arm: str, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = 28
    period = 7
    if arm in ("M5_periodic_remission", "M5_prozbul_bypass"):
        cap = 14
        max_debt = 0
        for t in range(1, horizon + 1):
            delta = 2 if arm == "M5_periodic_remission" else (2 if rng.random() < 0.6 else 3)
            debt = (t % period) * delta if arm == "M5_periodic_remission" else t * delta
            if debt > max_debt:
                max_debt = debt
        return {"bounded": max_debt <= cap, "breached": max_debt > cap, "max_debt": max_debt}
    rA = 14
    rB = 14
    floor = 4
    breached = False
    for t in range(1, horizon + 1):
        if arm == "M5_hxaro_staggered":
            shock_A = (t % 2 == 1)
            drain_A = (4 if rng.random() < 0.5 else 5) if shock_A else 2
            drain_B = (4 if rng.random() < 0.5 else 5) if not shock_A else 2
            in_A = 2 if shock_A else 5
            in_B = 2 if not shock_A else 5
            rA = max(0, rA + in_A - drain_A)
            rB = max(0, rB + in_B - drain_B)
            if rA < floor and rB >= floor + 3:
                rB -= 3
                rA += 3
            if rB < floor and rA >= floor + 3:
                rA -= 3
                rB += 3
        else:  # WALL_M5_synchronized_dual_drought
            drain_A = 5 if rng.random() < 0.8 else 4
            drain_B = 5 if rng.random() < 0.8 else 4
            rA = max(0, rA + 2 - drain_A)
            rB = max(0, rB + 2 - drain_B)
        if rA < floor or rB < floor:
            breached = True
    return {"both_safe": not breached, "breached": breached}
