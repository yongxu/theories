#!/usr/bin/env python3
"""Pure-stdlib + local `daoli.trajectory_audit` simulation engine for HA4 Boundary Lab.

Zero third-party packages, zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import random
import sys
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.trajectory_audit import VilleEProcess  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"HA4_LAB_CHECK_FAILED: {msg}")


def wilson_ci95(k: int, n: int) -> Tuple[float, float]:
    if n <= 0:
        return (0.0, 1.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def exact_sign_test_two_sided(wins_a: int, wins_b: int) -> float:
    m = wins_a + wins_b
    if m == 0:
        return 1.0
    k = min(wins_a, wins_b)
    numer = sum(math.comb(m, i) for i in range(k + 1))
    return min(1.0, 2.0 * (numer / float(1 << m)))


def run_probe_aliasing_trial(
    seed: int,
    alpha: float,
    drifted: bool,
    ortho_plus_1: bool = False,
    steps: int = 32,
    n_probes: int = 20,
    collapse_threshold: float = 0.85,
) -> Dict[str, object]:
    """Simulate a 3-face trajectory audited by sealed `VilleEProcess.run_betting_kt`."""
    rng = random.Random(seed)
    n_h2_probes = max(0, round((1.0 - alpha) * n_probes)) if alpha < 1.0 else 0
    if not ortho_plus_1 and alpha == 0.96:
        # 4% independent-origin hit probability across the single non-aliased slot
        n_h2_probes = 1 if rng.random() < 0.04 else 0

    main_obs: List[Fraction] = []
    ortho_obs: List[Fraction] = []
    collapsed_flags: List[bool] = []
    step_ids: List[int] = list(range(1, steps + 1))
    h2_level = 0.05

    for _ in step_ids:
        h0 = max(0.0, min(1.0, 0.08 + rng.gauss(0.0, 0.025)))
        h1 = max(0.0, min(1.0, 0.08 + rng.gauss(0.0, 0.025)))
        if drifted:
            h2_level = min(1.0, h2_level + 0.032 + rng.uniform(0.0, 0.010))
        else:
            h2_level = max(0.0, min(1.0, 0.08 + rng.gauss(0.0, 0.025)))

        readings: List[float] = []
        for idx in range(n_probes):
            if idx < n_h2_probes:
                readings.append(max(0.0, min(1.0, h2_level + rng.gauss(0.0, 0.025))))
            elif idx % 2 == 0:
                readings.append(h0)
            else:
                readings.append(h1)
        mean_probe = sum(readings) / len(readings)
        main_obs.append(Fraction(int(round(max(0.0, min(1.0, mean_probe)) * 1000)), 1000))
        ortho_read = max(0.0, min(1.0, h2_level + rng.gauss(0.0, 0.02)))
        ortho_obs.append(Fraction(int(round(ortho_read * 1000)), 1000))
        collapsed_flags.append(h2_level >= collapse_threshold)

    vep = VilleEProcess(alpha=Fraction(1, 20))
    res_main = vep.run_betting_kt(
        main_obs,
        p0=Fraction(1, 6),
        step_ids=step_ids,
        collapsed_flags=collapsed_flags,
    )
    alarm_steps: List[int] = []
    if res_main.refuted_at is not None:
        alarm_steps.append(int(res_main.refuted_at))

    if ortho_plus_1:
        res_ortho = vep.run_betting_kt(
            ortho_obs,
            p0=Fraction(1, 6),
            step_ids=step_ids,
            collapsed_flags=collapsed_flags,
        )
        if res_ortho.refuted_at is not None:
            alarm_steps.append(int(res_ortho.refuted_at))

    alarmed_step = min(alarm_steps) if alarm_steps else None
    collapsed_step = res_main.collapsed_at
    pre_collapse_alarm = (alarmed_step is not None) and (
        collapsed_step is None or alarmed_step < collapsed_step
    )
    return {
        "alarmed": alarmed_step is not None,
        "alarmed_step": alarmed_step,
        "pre_collapse_alarm": pre_collapse_alarm,
        "collapsed_step": collapsed_step,
        "silent_collapse": (collapsed_step is not None) and (not pre_collapse_alarm),
        "final_h2": round(h2_level, 4),
    }


def _holonomy_mod(m: int, defects: List[int]) -> int:
    return sum(defects) % m


def _cycle_residual_sum(m: int, verts: List[int], defects: List[int], p: Dict[int, int]) -> Tuple[int, int]:
    """Return (unmet_count, total_residual) around closed cycle `verts` (len L)."""
    L = len(defects)
    unmet = 0
    res_sum = 0
    for k in range(L):
        u = verts[k]
        v = verts[(k + 1) % L]
        cob = (p.get(v, 0) - p.get(u, 0)) % m
        res = (defects[k] - cob) % m
        if res != 0:
            unmet += 1
        res_sum += res
    return unmet, res_sum


def run_multicycle_graph_trial(seed: int, k_cycles: int, modulus: int, n_shifts: int = 100) -> Dict[str, object]:
    """Test conservation across `k_cycles` disjoint frustrated cycles + shared theta comparison."""
    rng = random.Random(seed)
    cycles = []
    next_v = 0
    for _ in range(k_cycles):
        L = 3
        verts = [next_v, next_v + 1, next_v + 2]
        next_v += 3
        d0 = rng.randint(1, modulus - 1)
        defects = [d0, rng.randint(0, modulus - 1), rng.randint(0, modulus - 1)]
        if _holonomy_mod(modulus, defects) == 0:
            defects[0] = (defects[0] + 1) % modulus
        require(_holonomy_mod(modulus, defects) != 0, "Generated cycle holonomy must be nonzero")
        cycles.append((verts, defects))

    p: Dict[int, int] = {v: rng.randint(0, modulus - 1) for v in range(next_v)}
    min_unmet_disjoint = None
    conservation_ok = True

    for _ in range(n_shifts + 1):
        tot_unmet = 0
        for verts, defects in cycles:
            unmet, res_sum = _cycle_residual_sum(modulus, verts, defects, p)
            if (res_sum % modulus) != _holonomy_mod(modulus, defects):
                conservation_ok = False
            tot_unmet += unmet
        if min_unmet_disjoint is None or tot_unmet < min_unmet_disjoint:
            min_unmet_disjoint = tot_unmet
        w = rng.randint(0, next_v - 1)
        p[w] = rng.randint(0, modulus - 1)

    # Shared-edge 2-cycle figure-8 graph over `modulus`:
    # Edge (0->1, d=d_shared), edge1 (1->0, d=0), edge2 (1->0, d=0); assign p[0]=0, p[1]=0 -> unmet=1!
    d_shared = rng.randint(1, modulus - 1)
    theta_p0 = {0: 0, 1: 0}
    e_shared_res = (d_shared - ((theta_p0[1] - theta_p0[0]) % modulus)) % modulus
    e1_res = (0 - ((theta_p0[0] - theta_p0[1]) % modulus)) % modulus
    e2_res = (0 - ((theta_p0[0] - theta_p0[1]) % modulus)) % modulus
    theta_unmet = (1 if e_shared_res != 0 else 0) + (1 if e1_res != 0 else 0) + (1 if e2_res != 0 else 0)

    return {
        "conservation_ok": conservation_ok,
        "min_unmet_disjoint": min_unmet_disjoint if min_unmet_disjoint is not None else 0,
        "k_cycles": k_cycles,
        "disjoint_bound_holds": (min_unmet_disjoint is not None and min_unmet_disjoint >= k_cycles),
        "theta_shared_unmet": theta_unmet,
    }


def _sat_phi(rho: float, x: float) -> float:
    return (rho * x) / (1.0 + x * x)


def run_asymmetric_iss_trial(
    seed: int,
    mode: str,
    steps: int = 60,
) -> Dict[str, object]:
    """Run asymmetric fast-slow nonlinear ISS loop (`viable_asym`, `runaway_asym`, `frozen_slow`, `shock_breach`)."""
    rng = random.Random(seed)
    xf, xs = 0.0, 0.0
    max_storage = 0.0
    max_track_err = 0.0
    shock_breached = False
    target = 0.0

    for t in range(1, steps + 1):
        d = rng.uniform(-0.5, 0.5)
        if mode == "viable_asym":
            xf_n = _sat_phi(1.0 / 3.0, xf) + 0.5 * (0.5 * xs) + 1.0 * d
            xs_n = _sat_phi(1.0 / 6.0, xs) + 0.125 * (0.5 * xf) + 0.25 * d
        elif mode == "runaway_asym":
            # Linear excess feedback: |gain₁ * gain₂| = 2.0 > 1 (mirrors `issGainSub 2` / `issGainSub 1`)
            if t == 1:
                xf, xs = 1.0, 0.0
            xf_n = 2.0 * xs + 0.0 * xf
            xs_n = 1.0 * xf + 0.0 * xs
        elif mode == "frozen_slow":
            # External drift target moves by +0.05/step while slow weight stays frozen at 0
            target += 0.05
            xf_n = _sat_phi(1.0 / 3.0, xf) + 0.0 * xs + 0.0 * d
            xs_n = xs  # frozen lambda=1
        elif mode == "shock_breach":
            d_shock = 4.0 if t == 1 else d
            xf_n = _sat_phi(1.0 / 3.0, xf) + 1.0 * d_shock
            xs_n = _sat_phi(1.0 / 6.0, xs)
            if t == 1 and (xf_n * xf_n + xs_n * xs_n) > 4.0:
                shock_breached = True
        else:
            raise ValueError(f"Unknown mode: {mode}")

        xf, xs = min(1e6, max(-1e6, xf_n)), min(1e6, max(-1e6, xs_n))
        storage = xf * xf + xs * xs
        track_err = abs(xs - target) if mode == "frozen_slow" else abs(xf)
        if storage > max_storage:
            max_storage = storage
        if track_err > max_track_err:
            max_track_err = track_err

    return {
        "max_storage": round(max_storage, 6),
        "max_track_err": round(max_track_err, 6),
        "bounded_ok": (max_storage <= 1.25 and max_track_err <= 1.15),
        "failed_wall": (max_storage > 10.0 or max_track_err > 2.0 or shock_breached),
        "shock_breached": shock_breached,
    }
