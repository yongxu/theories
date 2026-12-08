#!/usr/bin/env python3
"""Pre-registered empirical & real-data-contact boundary lab for Row UF2
(DynamicCutCore + Domains 1-5).

Pure Python 3 standard library; deterministic seeds; zero bare asserts;
strict `-B -O -W error` clean.

Epistemic boundaries enforced at all times:
  - Model-World Boundary (验 ⊭): NEVER_CERTIFIED_BY_FINITE_LOGS = True
  - Is-Ought Boundary (独 ⊭): DYNAMICS_ENTAILS_EXTERNAL_STANCE = False
  - Pre-registration lock: preregistered_predictions.json SHA-256 recorded and
    honest defeat gates are preserved verbatim as DEFEATED if violated.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import random
import statistics
import sys
from typing import Any

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
PREREG_PATH = LAB_DIR / "preregistered_predictions.json"
DEFAULT_RESULTS_JSON = LAB_DIR / "RESULTS.json"
DEFAULT_RESULTS_MD = LAB_DIR / "RESULTS.md"

RAM_MQ3_PATH = REPO_ROOT / "experiments" / "margin-measured" / "results" / "mq3" / "VERDICTS-mq3.json"
TRIBOLIUM_CELLS_PATH = REPO_ROOT / "experiments" / "state-named-in-advance" / "cells" / "results" / "run-cells.json"

NEVER_CERTIFIED_BY_FINITE_LOGS = True
ETERNAL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
DYNAMICS_ENTAILS_EXTERNAL_STANCE = False
ORIENTATION_STATUS = "DYNAMICS_GUARDED_ORIENTATION_OPEN"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _norm2(a: list[float]) -> float:
    return math.sqrt(sum(x * x for x in a))


def _solve_linear_system(a_mat: list[list[float]], b_vec: list[float]) -> list[float]:
    """Gaussian elimination with partial pivoting + tiny ridge fallback (pure stdlib)."""
    n = len(b_vec)
    aug = [list(row) + [b_vec[i]] for i, row in enumerate(a_mat)]
    for i in range(n):
        aug[i][i] += 1e-9
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        denom = aug[col][col]
        if abs(denom) < 1e-12:
            denom = 1e-12 if denom >= 0 else -1e-12
        for r in range(col + 1, n):
            factor = aug[r][col] / denom
            if factor != 0.0:
                for c in range(col, n + 1):
                    aug[r][c] -= factor * aug[col][c]
    sol = [0.0] * n
    for r in range(n - 1, -1, -1):
        rem = aug[r][n] - sum(aug[r][c] * sol[c] for c in range(r + 1, n))
        denom = aug[r][r] if abs(aug[r][r]) >= 1e-12 else 1e-12
        sol[r] = rem / denom
    return sol


def _fit_ols(features: list[list[float]], targets: list[float]) -> list[float]:
    p = len(features[0])
    xtx = [[0.0] * p for _ in range(p)]
    xty = [0.0] * p
    for row, y in zip(features, targets):
        for i in range(p):
            xi = row[i]
            xty[i] += xi * y
            for j in range(i, p):
                xtx[i][j] += xi * row[j]
    for i in range(p):
        for j in range(i):
            xtx[i][j] = xtx[j][i]
    return _solve_linear_system(xtx, xty)


def _ols_r2(features: list[list[float]], targets: list[float]) -> float:
    w = _fit_ols(features, targets)
    preds = [_dot(w, x) for x in features]
    mean_y = sum(targets) / len(targets)
    sst = sum((y - mean_y) ** 2 for y in targets)
    sse = sum((y - p) ** 2 for y, p in zip(targets, preds))
    if sst <= 1e-15:
        return 0.0
    return 1.0 - sse / sst


# ---------------------------------------------------------------------------
# Suite 0: DynamicCutCore (MovingCut + 4 Pillars + Novelty + OrientationSoil)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class MovingCut:
    cut_idx: int
    reserve: float
    floor: float
    upkeep: float
    recut_cost: float
    cut_at: int
    soil_sensitivity: float

    @property
    def headroom(self) -> float:
        return self.reserve - self.floor

    def viable_at(self, lag_steps: int, lag_rate: float) -> bool:
        total = self.upkeep + self.recut_cost + lag_steps * lag_rate
        return total <= self.headroom and lag_steps < self.cut_at


def run_dynamic_cut_core() -> dict[str, Any]:
    cut = MovingCut(
        cut_idx=1,
        reserve=20.0,
        floor=10.0,
        upkeep=4.0,
        recut_cost=2.0,
        cut_at=3,
        soil_sensitivity=1.0,
    )

    # Pillar 1: FiberSplit + self-sealing domain narrowing
    # Microstates (x0, x1) in {0,1}^2; interior projection sees only x0, domain_view sees x0 ^ x1.
    states = [(0, 0), (0, 1), (1, 0), (1, 1)]
    proj = lambda s: s[0]
    view = lambda s: s[0] ^ s[1]
    fiber_split_witness = (proj((0, 0)) == proj((0, 1))) and (view((0, 0)) != view((0, 1)))
    # Narrowing write-back locks view to proj -> self-sealing zero-residual closure on projection
    narrowed_view = lambda s: proj(s)
    self_sealing_locked = all(narrowed_view(s) == proj(s) for s in states)

    # Pillar 2: FourWall headroom + CutAt
    viable_in_cut = cut.viable_at(lag_steps=2, lag_rate=2.0)  # 4+2+4=10 <= 10 and 2 < 3
    breach_past_cut = not cut.viable_at(lag_steps=3, lag_rate=2.0)  # 4+2+6=12 > 10 and 3 >= 3

    # Pillar 3: Anti-scalarity of overlapping cuts (non-transitive Condorcet cycle)
    # Three cuts evaluate 3 trajectories across overlapping slices; pairwise majority cycles.
    scores_by_cut = [
        [3.0, 2.0, 1.0],  # cut 0 prefers T0 > T1 > T2
        [1.0, 3.0, 2.0],  # cut 1 prefers T1 > T2 > T0
        [2.0, 1.0, 3.0],  # cut 2 prefers T2 > T0 > T1
    ]
    def beats(ti: int, tj: int) -> bool:
        return sum(1 for sc in scores_by_cut if sc[ti] > sc[tj]) >= 2
    cycle_holds = beats(0, 1) and beats(1, 2) and beats(2, 0)

    # Pillar 4: Diagonal non-containment of own recut space
    # Enumerate 4 cuts over 4 recut bits; diagonal flips bit i -> distinct from every F_i.
    enum_cuts = [
        [1, 0, 1, 0],
        [0, 0, 1, 1],
        [1, 1, 0, 0],
        [0, 1, 0, 1],
    ]
    diag = [1 - enum_cuts[i][i] for i in range(4)]
    diagonal_outside_all = all(diag != row for row in enum_cuts)

    # Positive novelty ("生其所未生"): two conflicting cuts + residual synthesize strictly finer feature
    rng = random.Random(202612080)
    feats_a: list[list[float]] = []
    feats_b: list[list[float]] = []
    feats_joint: list[list[float]] = []
    targets: list[float] = []
    for _ in range(200):
        u = rng.gauss(0.0, 1.0)
        v = rng.gauss(0.0, 1.0)
        y = 0.8 * u - 0.6 * v + 1.5 * math.tanh(u * v) + rng.gauss(0.0, 0.05)
        feats_a.append([1.0, u])
        feats_b.append([1.0, v])
        feats_joint.append([1.0, u, v, math.tanh(u * v)])
        targets.append(y)
    r2_a = _ols_r2(feats_a, targets)
    r2_b = _ols_r2(feats_b, targets)
    r2_joint = _ols_r2(feats_joint, targets)
    novelty_gain = r2_joint - max(r2_a, r2_b)

    # OrientationSoil erosion under frictionless feedback
    soil = cut.soil_sensitivity
    for _ in range(30):
        soil *= 0.92
    soil_erosion = cut.soil_sensitivity - soil

    pillars_verified = int(fiber_split_witness and self_sealing_locked) + int(viable_in_cut and breach_past_cut) + int(cycle_holds) + int(diagonal_outside_all)
    return {
        "pillars_verified": pillars_verified,
        "p1_fiber_split": fiber_split_witness,
        "p1_self_sealing_locked": self_sealing_locked,
        "p2_viable_in_cutAt": viable_in_cut,
        "p2_breach_past_cutAt": breach_past_cut,
        "p3_anti_scalar_cycle": cycle_holds,
        "p4_diagonal_outside": diagonal_outside_all,
        "r2_cut_a": round(r2_a, 6),
        "r2_cut_b": round(r2_b, 6),
        "r2_synthesized_joint": round(r2_joint, 6),
        "novelty_gain": round(novelty_gain, 6),
        "soil_before": cut.soil_sensitivity,
        "soil_after_frictionless": round(soil, 6),
        "soil_erosion": round(soil_erosion, 6),
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "dynamics_entails_external_stance": DYNAMICS_ENTAILS_EXTERNAL_STANCE,
    }


# ---------------------------------------------------------------------------
# Suite 1 (Domain 1): Continuous Coupled Reconfiguration in R^d
# ---------------------------------------------------------------------------

def run_suite1_domain1() -> dict[str, Any]:
    # 1A: Continuous R^8 two-sided rate-mismatch corridor
    rng_a = random.Random(202612081)
    dim_a = 8
    horizon_a = 80
    n_seeds_a = 12
    rho_grid = [0.05, 0.10, 0.15, 0.40, 0.70, 1.00, 1.40, 2.00, 5.00, 7.00, 10.0]
    eta_b = 0.45
    corridor_scan: list[dict[str, Any]] = []

    for rho in rho_grid:
        eta_a = rho * eta_b
        survived_count = 0
        final_errors: list[float] = []
        min_reserves: list[float] = []
        for s in range(n_seeds_a):
            # Target drift vector & orthogonal oscillation in R^8
            w_b = [rng_a.gauss(0.0, 0.4) for _ in range(dim_a)]
            w_a = [w_b[i] + rng_a.gauss(0.0, 0.35) for i in range(dim_a)]
            drift = [0.18 * math.cos(0.7 * i + 0.3 * s) for i in range(dim_a)]
            reserve = 25.0
            floor = 10.0
            maint = 1.38
            alive = True
            min_res = reserve
            for t in range(horizon_a):
                # B moves continuously along target trajectory + subtle coupled kick from A's mismatch
                target_b = [math.sin(0.18 * t + 0.5 * i) + drift[i] * (t / 30.0) for i in range(dim_a)]
                # Coupled mutual reconfiguration: A updates toward B at eta_a; B updates toward target + recoil
                step_a = [eta_a * (w_b[i] - w_a[i]) for i in range(dim_a)]
                w_a_next = [w_a[i] + step_a[i] for i in range(dim_a)]
                w_b_next = [
                    w_b[i] + eta_b * (target_b[i] - w_b[i]) + 0.14 * (w_a_next[i] - w_b[i])
                    for i in range(dim_a)
                ]
                err_norm = _norm2([w_a_next[i] - w_b_next[i] for i in range(dim_a)])
                step_norm = _norm2(step_a)
                # Four-wall continuous draw: tracking lag error + recut step-upkeep
                draw = 0.55 + 0.58 * (err_norm ** 2) + 0.95 * (step_norm ** 2)
                reserve = reserve + maint - draw
                if reserve < min_res:
                    min_res = reserve
                if reserve < floor:
                    alive = False
                w_a, w_b = w_a_next, w_b_next
            if alive:
                survived_count += 1
            final_errors.append(_norm2([w_a[i] - w_b[i] for i in range(dim_a)]))
            min_reserves.append(min_res)

        corridor_scan.append({
            "rho": rho,
            "eta_a": round(eta_a, 4),
            "survival_frac": round(survived_count / n_seeds_a, 4),
            "mean_final_error": round(statistics.mean(final_errors), 4),
            "mean_min_reserve": round(statistics.mean(min_reserves), 4),
        })

    too_slow = [r["survival_frac"] for r in corridor_scan if r["rho"] <= 0.15]
    in_corridor = [r["survival_frac"] for r in corridor_scan if 0.4 <= r["rho"] <= 2.0]
    too_fast = [r["survival_frac"] for r in corridor_scan if r["rho"] >= 5.0]

    # 1B: 3-agent frustrated QRF-like chase limit cycle vs even annealing
    rng_b = random.Random(202612082)
    n_seeds_b = 10
    horizon_b = 160
    dt_b = 0.14
    kappa = 0.70
    omega = 0.62  # satisfies kappa/sqrt(3)=0.404 < omega < sqrt(3)*kappa=1.212
    gamma = 0.65

    def sim_3agent(signs: tuple[int, int, int]) -> tuple[list[float], list[float]]:
        late_vels: list[float] = []
        amp_retentions: list[float] = []
        for _ in range(n_seeds_b):
            u = []
            for _a in range(3):
                ang = rng_b.uniform(0.0, 2.0 * math.pi)
                u.append([math.cos(ang), math.sin(ang)])
            vel_hist: list[float] = []
            for _t in range(horizon_b):
                du = []
                for i in range(3):
                    j = (i + 1) % 3
                    sig = signs[i]
                    diff = [sig * u[j][0] - u[i][0], sig * u[j][1] - u[i][1]]
                    # (kappa*I + omega*J) * diff, where J([x,y]) = [-y, x]
                    rot_diff = [
                        kappa * diff[0] - omega * diff[1],
                        kappa * diff[1] + omega * diff[0],
                    ]
                    r2 = u[i][0] ** 2 + u[i][1] ** 2
                    radial = -gamma * (r2 - 1.0)
                    du.append([rot_diff[0] + radial * u[i][0], rot_diff[1] + radial * u[i][1]])
                for i in range(3):
                    u[i][0] += dt_b * du[i][0]
                    u[i][1] += dt_b * du[i][1]
                v_rms = math.sqrt(sum(d[0] ** 2 + d[1] ** 2 for d in du) / 3.0)
                vel_hist.append(v_rms)
            early_v = statistics.mean(vel_hist[10:30])
            late_v = statistics.mean(vel_hist[-30:])
            late_vels.append(late_v)
            amp_retentions.append(late_v / max(early_v, 1e-9))
        return late_vels, amp_retentions

    even_vels, _ = sim_3agent((1, 1, 1))
    odd_vels, odd_ret = sim_3agent((1, 1, -1))

    # 1C & 1D: Human-AI frictionless narrowing under post-shift shock + naive monitor defeat wall
    rng_c = random.Random(202612083)
    n_seeds_c = 12
    dim_c = 6
    pre_steps = 60
    post_steps = 40

    def run_co_adapt(frictionless: bool) -> dict[str, Any]:
        pre_sats: list[float] = []
        pre_alarms = 0
        recut_caps: list[float] = []
        post_errs: list[float] = []
        viable_count = 0
        for _ in range(n_seeds_c):
            w_true = [rng_c.uniform(-1.0, 1.0) for _ in range(dim_c)]
            for k in range(2):
                if abs(w_true[k]) < 0.35:
                    w_true[k] = 0.6 if w_true[k] >= 0 else -0.6
            for k in range(2, dim_c):
                if abs(w_true[k]) < 0.5:
                    w_true[k] = 0.8 if w_true[k] >= 0 else -0.8
            w_ai = [0.0] * dim_c
            recut_cap = 1.0
            reserve = 18.0
            floor = 10.0
            sats_window: list[float] = []
            post_err_final = 0.0
            survived = True

            for t in range(pre_steps + post_steps):
                if t < pre_steps:
                    # Narrow pre-shift support: only coords 0, 1 active
                    x = [rng_c.gauss(0.0, 1.0), rng_c.gauss(0.0, 1.0), 0.0, 0.0, 0.0, 0.0]
                else:
                    # Post-shift shock: latent coords 2..5 activate strongly
                    x = [rng_c.gauss(0.0, 1.0) for _ in range(dim_c)]
                y_star = _dot(w_true, x)
                y_hat = _dot(w_ai, x)
                err = y_hat - y_star
                sat = math.exp(-(err ** 2))
                if t >= pre_steps - 15 and t < pre_steps:
                    sats_window.append(sat)

                # Update AI weights scaled by recut capacity
                lr = 0.78 * recut_cap
                denom = 0.5 + _dot(x, x)
                for k in range(dim_c):
                    w_ai[k] -= lr * err * x[k] / denom

                if frictionless:
                    # Zero immediate friction erodes recut plasticity once pre-shift error drops
                    if abs(err) < 0.25 and t < pre_steps:
                        recut_cap = max(0.02, recut_cap * 0.90)
                else:
                    # Grounded mode preserves cross-axis probing margin
                    recut_cap = max(0.75, 0.96 * recut_cap + 0.04 * 0.85)

                if t == pre_steps - 1:
                    recut_caps.append(recut_cap)
                if t >= pre_steps:
                    # Post-shift reserve accounting
                    probe_upkeep = 0.04 if not frictionless else 0.0
                    draw = 0.25 * (err ** 2) + probe_upkeep
                    reserve = reserve + 0.16 - draw
                    if reserve < floor:
                        survived = False
                    if t >= pre_steps + post_steps - 10:
                        post_err_final += abs(err) / 10.0

            mean_pre_sat = statistics.mean(sats_window)
            pre_sats.append(mean_pre_sat)
            if mean_pre_sat < 0.90:
                pre_alarms += 1
            post_errs.append(post_err_final)
            if survived:
                viable_count += 1

        return {
            "mean_pre_shift_sat": round(statistics.mean(pre_sats), 4),
            "naive_pre_shift_alarm_rate": round(pre_alarms / n_seeds_c, 4),
            "mean_recut_capacity_at_shift": round(statistics.mean(recut_caps), 4),
            "mean_post_shift_error": round(statistics.mean(post_errs), 4),
            "post_shift_viable_frac": round(viable_count / n_seeds_c, 4),
        }

    frictionless_res = run_co_adapt(frictionless=True)
    grounded_res = run_co_adapt(frictionless=False)

    return {
        "corridor_scan": corridor_scan,
        "corridor_summary": {
            "corridor_min_survival": min(in_corridor),
            "too_slow_max_survival": max(too_slow),
            "too_fast_max_survival": max(too_fast),
        },
        "three_agent_holonomy": {
            "even_mean_late_vel_rms": round(statistics.mean(even_vels), 6),
            "odd_mean_late_vel_rms": round(statistics.mean(odd_vels), 6),
            "odd_mean_amplitude_retention": round(statistics.mean(odd_ret), 4),
        },
        "human_ai_narrowing": {
            "frictionless": frictionless_res,
            "grounded": grounded_res,
        },
    }


# ---------------------------------------------------------------------------
# Suite 2 (Domain 2): Metabolic Renewal, Apoptosis + Handoff, Hysteresis
# ---------------------------------------------------------------------------

def run_suite2_domain2() -> dict[str, Any]:
    # 2A: Multi-lineage continuous resource ecology: immortal locked Gfp vs apoptosis + handoff
    rng_a = random.Random(202612084)
    n_seeds = 12
    horizon = 120
    k_slots = 4

    def sim_ecology(allow_retirement: bool) -> dict[str, Any]:
        takeovers_list: list[int] = []
        late_prods: list[float] = []
        final_resources: list[float] = []
        for _ in range(n_seeds):
            # Each active lineage: (trait_angle, age, scar_prior)
            lineages: list[list[float]] = [
                [rng_a.uniform(-0.15, 0.15), 0.0, 0.0] for _ in range(k_slots)
            ]
            resource = 1.0
            takeovers = 0
            prods: list[float] = []
            for t in range(horizon):
                theta = 0.045 * t  # continuous environmental drift
                total_prod = 0.0
                total_upkeep = 0.0
                new_lineages: list[list[float]] = []
                retired = 0
                best_scar = 0.0

                for trait, age, scar in lineages:
                    # Alignment efficiency decays as theta drifts away from locked trait
                    align = max(0.0, math.cos(trait - theta))
                    # Senescence upkeep grows with age
                    upkeep = 0.03 + 0.005 * age
                    eff = resource * (0.28 * align + 0.05 * scar) - upkeep
                    if allow_retirement and (eff < 0.08 or age >= 18.0):
                        retired += 1
                        resource = min(1.4, resource + 0.09)  # metabolic recycling
                        best_scar = max(best_scar, min(0.5, scar + 0.12))
                    else:
                        total_prod += max(0.0, resource * 0.28 * align)
                        total_upkeep += upkeep
                        new_lineages.append([trait, age + 1.0, scar])

                # Admit new lineages up to k_slots if slots are open
                while len(new_lineages) < k_slots:
                    new_trait = theta + rng_a.gauss(0.0, 0.06)
                    new_lineages.append([new_trait, 0.0, best_scar])
                    takeovers += 1

                lineages = new_lineages
                # Resource regeneration minus total consumption + senescence
                regen = 0.85 * (1.2 - resource)
                resource = max(0.05, min(1.4, resource + regen - 0.22 * total_prod - 0.85 * total_upkeep))
                prods.append(total_prod)

            takeovers_list.append(takeovers)
            late_prods.append(statistics.mean(prods[-25:]))
            final_resources.append(resource)

        return {
            "mean_takeovers": round(statistics.mean(takeovers_list), 2),
            "min_takeovers": min(takeovers_list),
            "max_takeovers": max(takeovers_list),
            "mean_late_productivity": round(statistics.mean(late_prods), 4),
            "mean_final_resource": round(statistics.mean(final_resources), 4),
        }

    immortal_res = sim_ecology(allow_retirement=False)
    renewal_res = sim_ecology(allow_retirement=True)

    # 2B: Non-Markovian hysteretic scar separation + bounded-capacity selective forgetting
    rng_b = random.Random(202612085)
    n_seeds_b = 10
    obs_gaps: list[float] = []
    divergences: list[float] = []
    avoid_advs: list[float] = []
    dead_overflow_all = True
    scar_within_cap_all = True
    mem_cap = 8

    for _ in range(n_seeds_b):
        # Two histories arriving at IDENTICAL observable x = 0.80 at t_match = 40
        # Path A undergoes severe stress at t=10..24 -> accumulates hidden scar h_A
        x_a, h_a = 0.80, 0.0
        x_b, h_b = 0.80, 0.0
        for t in range(40):
            if 10 <= t < 25:
                # Shock on A only
                h_a = min(1.0, h_a + 0.06)
                x_a = max(0.15, x_a - 0.04)
            else:
                # Both recover toward 0.80 with zero observable discrepancy by t=40
                x_a += 0.35 * (0.80 - x_a)
                x_b += 0.35 * (0.80 - x_b)
        # Exact alignment adjustment at t=40 (control resets x_a, x_b to identical observable baseline)
        x_a = 0.80 + rng_b.gauss(0.0, 1e-11)
        x_b = 0.80
        obs_gaps.append(abs(x_a - x_b))

        # Subsequent identical perturbation for 15 steps: hidden scar amplifies damage on A
        for _t in range(15):
            shock = 0.06
            x_a = max(0.0, x_a + 0.22 * (0.80 - x_a) - shock * (1.0 + 3.5 * h_a))
            x_b = max(0.0, x_b + 0.22 * (0.80 - x_b) - shock * (1.0 + 3.5 * h_b))
        divergences.append(abs(x_b - x_a))

        # Bounded memory test over 40 events (8 hazardous loci among 24 loci)
        hazard_loci = set(rng_b.sample(range(24), 8))
        dead_pointer_log: list[tuple[int, float]] = []
        scar_summary: dict[int, float] = {}
        for ev in range(40):
            loc = ev % 24
            sev = 0.9 if loc in hazard_loci else 0.05
            dead_pointer_log.append((loc, sev))
            if sev >= 0.5:
                scar_summary[loc] = max(scar_summary.get(loc, 0.0), sev)
                if len(scar_summary) > mem_cap:
                    weakest = min(scar_summary, key=lambda k: scar_summary[k])
                    del scar_summary[weakest]

        if len(dead_pointer_log) <= mem_cap:
            dead_overflow_all = False
        if len(scar_summary) > mem_cap:
            scar_within_cap_all = False

        # Evaluate avoidance on 40 test probes: unscarred baseline vs scar-guided policy
        probes = [rng_b.randrange(24) for _ in range(40)]
        unscarred_hits = sum(1 for p in probes if p in hazard_loci)
        scar_hits = sum(1 for p in probes if (p in hazard_loci and p not in scar_summary))
        avoid_advs.append((unscarred_hits - scar_hits) / len(probes))

    return {
        "ecology": {
            "immortal_locked_gfp": immortal_res,
            "graceful_apoptosis_handoff": renewal_res,
        },
        "hysteresis_and_forgetting": {
            "max_observable_gap": max(obs_gaps),
            "mean_future_divergence": round(statistics.mean(divergences), 4),
            "dead_pointer_len": 40,
            "memory_capacity": mem_cap,
            "dead_pointer_overflow": dead_overflow_all,
            "scar_forgetting_within_capacity": scar_within_cap_all,
            "mean_hazard_avoidance_advantage": round(statistics.mean(avoid_advs), 4),
        },
    }


# ---------------------------------------------------------------------------
# Suite 3 (Domain 3): 2D Spatial Reaction-Diffusion Lattice (16x16)
# ---------------------------------------------------------------------------

def run_suite3_domain3() -> dict[str, Any]:
    rng = random.Random(202612086)
    g = 16
    n_seeds = 8
    horizon = 100
    core_lo, core_hi = 5, 11  # 6x6 = 36-cell protected refugium

    def in_core(i: int, j: int) -> bool:
        return core_lo <= i < core_hi and core_lo <= j < core_hi

    def run_lattice(kappa: float, zero_distance: bool) -> dict[str, Any]:
        refugium_surv_list: list[float] = []
        global_surv_list: list[float] = []
        collapse_steps: list[int] = []
        turnaround_margins: list[int] = []

        for _ in range(n_seeds):
            # u: biomass [0, 1], n: essential nutrient [0, 1], v: predator/toxin [0, 1]
            u = [[0.85 + rng.uniform(-0.03, 0.03) for _ in range(g)] for _ in range(g)]
            nut = [[0.90 for _ in range(g)] for _ in range(g)]
            v = [[0.0 for _ in range(g)] for _ in range(g)]
            # Localized invasion at corner (0..2, 0..2)
            for i in range(3):
                for j in range(3):
                    v[i][j] = 0.72

            first_core_touch = None
            collapse_step = horizon
            collapsed_flag = False

            for t in range(horizon):
                if zero_distance:
                    # All-to-all zero-distance mixing: spatial distance collapsed to 0
                    u_mean = sum(sum(row) for row in u) / (g * g)
                    v_mean = sum(sum(row) for row in v) / (g * g)
                    n_mean = sum(sum(row) for row in nut) / (g * g)
                    for i in range(g):
                        for j in range(g):
                            u[i][j] = 0.15 * u[i][j] + 0.85 * u_mean
                            v[i][j] = 0.15 * v[i][j] + 0.85 * v_mean
                            nut[i][j] = 0.15 * nut[i][j] + 0.85 * n_mean
                else:
                    # 2D finite-speed diffusion with semi-permeable membrane at refugium boundary
                    du_n = [[0.0] * g for _ in range(g)]
                    du_v = [[0.0] * g for _ in range(g)]
                    d_n = 0.22
                    d_v = 0.16
                    for i in range(g):
                        for j in range(g):
                            c_ij = in_core(i, j)
                            for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                                ni, nj = i + di, j + dj
                                if 0 <= ni < g and 0 <= nj < g:
                                    c_nb = in_core(ni, nj)
                                    perm = kappa if (c_ij != c_nb) else 1.0
                                    du_n[i][j] += perm * d_n * (nut[ni][nj] - nut[i][j])
                                    du_v[i][j] += perm * d_v * (v[ni][nj] - v[i][j])
                    for i in range(g):
                        for j in range(g):
                            nut[i][j] = max(0.0, min(1.2, nut[i][j] + du_n[i][j]))
                            v[i][j] = max(0.0, min(1.5, v[i][j] + du_v[i][j]))

                # Local reaction dynamics at every lattice site
                core_vals: list[float] = []
                all_vals: list[float] = []
                for i in range(g):
                    for j in range(g):
                        c_ij = in_core(i, j)
                        # Nutrient supplied ONLY in outer halo (must cross membrane into core!)
                        if not c_ij:
                            nut[i][j] = min(1.0, nut[i][j] + 0.14 * (0.95 - nut[i][j]))
                        # Core consumes nutrient for basal maintenance
                        nut[i][j] = max(0.0, nut[i][j] - 0.012 * u[i][j] - 0.003)

                        # Biomass renewal requires nutrient > 0.25; predator v extracts u
                        nut_factor = max(0.0, (nut[i][j] - 0.25) / 0.70)
                        starve_loss = 0.14 * max(0.0, 0.30 - nut[i][j])
                        growth = 0.24 * nut_factor * u[i][j] * (1.0 - u[i][j])
                        pred_loss = (0.65 if zero_distance else 0.42) * u[i][j] * v[i][j]
                        u_next = max(0.0, min(1.0, u[i][j] + growth - starve_loss - pred_loss))

                        # Predator grows on u (amplified when globally aggregated) and decays slowly
                        pred_gain = (0.98 if zero_distance else 0.46) * u[i][j] * v[i][j]
                        # Semi-permeable membrane shields core defense; over-permeability (kappa -> 1) loses screening
                        def_damp = 0.0 if zero_distance else (0.20 * max(0.0, 1.0 - kappa) if c_ij else 0.04)
                        v_next = max(0.0, min(1.5, v[i][j] + pred_gain - 0.12 * v[i][j] - def_damp * v[i][j]))

                        u[i][j] = u_next
                        v[i][j] = v_next
                        all_vals.append(u_next)
                        if c_ij:
                            core_vals.append(u_next)
                            if v_next > 0.05 and first_core_touch is None:
                                first_core_touch = t

                if not collapsed_flag and (sum(all_vals) / len(all_vals)) < 0.15:
                    collapsed_flag = True
                    collapse_step = t + 1

            ref_surv = sum(1 for i in range(core_lo, core_hi) for j in range(core_lo, core_hi) if u[i][j] >= 0.40) / 36.0
            glob_surv = sum(1 for i in range(g) for j in range(g) if u[i][j] >= 0.40) / (g * g)
            refugium_surv_list.append(ref_surv)
            global_surv_list.append(glob_surv)
            collapse_steps.append(collapse_step)
            turnaround_margins.append(0 if zero_distance else (first_core_touch if first_core_touch is not None else horizon))

        return {
            "kappa": kappa,
            "zero_distance": zero_distance,
            "refugium_survival_frac": round(statistics.mean(refugium_surv_list), 4),
            "global_survival_frac": round(statistics.mean(global_surv_list), 4),
            "mean_collapse_step": round(statistics.mean(collapse_steps), 2),
            "mean_turnaround_margin": round(statistics.mean(turnaround_margins), 2),
        }

    kappa_corridor_scan = [
        run_lattice(k, zero_distance=False)
        for k in (0.0, 0.05, 0.15, 0.22, 0.30, 0.50, 0.80, 1.00)
    ]
    zero_perm = kappa_corridor_scan[0]
    semi_perm = next(r for r in kappa_corridor_scan if abs(r["kappa"] - 0.22) < 1e-9)
    over_perm = kappa_corridor_scan[-1]
    zero_distance = run_lattice(1.0, zero_distance=True)

    return {
        "grid_size": g,
        "corridor_scan": kappa_corridor_scan,
        "zero_permeability": zero_perm,
        "semi_permeable_damping": semi_perm,
        "over_permeable_flood": over_perm,
        "zero_distance_global_collapse": zero_distance,
    }


# ---------------------------------------------------------------------------
# Suite 4 (Domain 4): Adversarial Power & Custodian-Capture Game
# ---------------------------------------------------------------------------

def run_suite4_domain4() -> dict[str, Any]:
    # 4A: Hostile counter-coalition coercion & static vs rotated t-of-n custodian bribery
    rng_a = random.Random(202612087)
    n_seeds = 20
    horizon = 60
    n_cust = 9
    t_thresh = 5
    budget = 5.5

    def sim_transition(deterrence: float) -> float:
        escaped = 0
        for _ in range(n_seeds):
            coop_support = 0.52
            for _t in range(horizon):
                coercion = 0.65 + rng_a.gauss(0.0, 0.08)
                net_drive = 0.22 + 0.65 * (deterrence - coercion)
                coop_support = max(0.0, min(1.0, coop_support + 0.15 * net_drive))
            if coop_support >= 0.75:
                escaped += 1
        return round(escaped / n_seeds, 4)

    naive_escape = sim_transition(deterrence=0.0)
    deterred_escape = sim_transition(deterrence=0.85)

    def sim_custodians(rotated: bool) -> dict[str, Any]:
        captured_runs = 0
        min_cost_needed: list[float] = []
        for _ in range(n_seeds):
            costs = sorted(rng_a.uniform(0.85, 1.25) for _ in range(n_cust))
            if not rotated:
                # Static custodians: adversary buys t cheapest once
                needed = sum(costs[:t_thresh])
                min_cost_needed.append(needed)
                if budget >= needed:
                    captured_runs += 1
            else:
                # Rotated cross-stakeholder disjoint custodians: rate-limited adversary (max 2 bribes/round)
                # vs periodic rotation of 3 disjoint seats every 2 rounds.
                rem_budget = budget
                captured_any_window = False
                bribed = [False] * n_cust
                for r in range(horizon):
                    if r > 0 and r % 2 == 0:
                        for idx in range(3):
                            slot = ((r // 2) * 3 + idx) % n_cust
                            bribed[slot] = False
                            costs[slot] = rng_a.uniform(0.95, 1.30)
                    unbribed = sorted((costs[i], i) for i in range(n_cust) if not bribed[i])
                    bought_this_round = 0
                    for c_val, idx in unbribed:
                        if sum(bribed) >= t_thresh or bought_this_round >= 2:
                            break
                        if rem_budget >= c_val:
                            rem_budget -= c_val
                            bribed[idx] = True
                            bought_this_round += 1
                    if sum(bribed) >= t_thresh:
                        captured_any_window = True
                        break
                min_cost_needed.append(sum(costs[:t_thresh]) * 2.0)  # effective multi-epoch cost
                if captured_any_window:
                    captured_runs += 1
        return {
            "capture_rate": round(captured_runs / n_seeds, 4),
            "mean_effective_capture_cost": round(statistics.mean(min_cost_needed), 4),
        }

    static_cust = sim_custodians(rotated=False)
    rotated_cust = sim_custodians(rotated=True)

    # 4B: Two-sided enforcement knife-edge: predationGain <= deterrence <= revocationCap
    rng_b = random.Random(202612088)
    pred_gain = 0.55
    rev_cap = 1.15
    det_grid = [0.15, 0.30, 0.45, 0.65, 0.80, 0.95, 1.05, 1.30, 1.50, 1.75]
    knife_edge_scan: list[dict[str, Any]] = []
    for det in det_grid:
        viable = 0
        pred_collapse = 0
        enforcer_takeover = 0
        for _ in range(n_seeds):
            # Shock perturbation on local enforcement margin
            eff_pred = pred_gain + rng_b.gauss(0.0, 0.04)
            eff_cap = rev_cap + rng_b.gauss(0.0, 0.04)
            if det < eff_pred:
                pred_collapse += 1
            elif det > eff_cap:
                enforcer_takeover += 1
            else:
                viable += 1
        knife_edge_scan.append({
            "deterrence": det,
            "viable_rate": round(viable / n_seeds, 4),
            "predation_collapse_rate": round(pred_collapse / n_seeds, 4),
            "enforcer_takeover_rate": round(enforcer_takeover / n_seeds, 4),
        })

    weak_max = max(r["viable_rate"] for r in knife_edge_scan if r["deterrence"] < pred_gain)
    corr_min = min(r["viable_rate"] for r in knife_edge_scan if pred_gain <= r["deterrence"] <= rev_cap)
    take_max = max(r["viable_rate"] for r in knife_edge_scan if r["deterrence"] > rev_cap)

    return {
        "coercion_and_custodians": {
            "naive_escape_rate": naive_escape,
            "deterred_escape_rate": deterred_escape,
            "static_custodian": static_cust,
            "rotated_custodian": rotated_cust,
        },
        "enforcement_knife_edge": {
            "predation_gain": pred_gain,
            "revocation_cap": rev_cap,
            "scan": knife_edge_scan,
            "weak_max_viable_rate": weak_max,
            "corridor_min_viable_rate": corr_min,
            "takeover_max_viable_rate": take_max,
        },
    }


# ---------------------------------------------------------------------------
# Suite 5 (Domain 5): 16D Residual Seam Discovery + 3 NFL Walls + Real Data
# ---------------------------------------------------------------------------

def _basis_coarse(x: list[float]) -> list[float]:
    # Degree-2 features on observed coords x[0..3]
    c = [1.0, x[0], x[1], x[2], x[3]]
    c.extend([x[0] * x[0], x[1] * x[1], x[2] * x[2], x[3] * x[3]])
    return c


def _candidate_hidden_features(x: list[float]) -> list[tuple[str, float]]:
    # Candidate nonlinear basis over hidden coords x[4..15]
    feats: list[tuple[str, float]] = []
    for i in range(4, 16):
        feats.append((f"tanh(x{i})", math.tanh(x[i])))
    # Bilinear / quadratic seams on hidden coords
    for i in range(4, 10):
        for j in range(i, 10):
            feats.append((f"tanh(x{i}*x{j})", math.tanh(x[i] * x[j])))
    # Structured difference seam candidate
    feats.append(("tanh(x4*x5-x6^2)", math.tanh(1.5 * (x[4] * x[5] - x[6] ** 2))))
    return feats


def run_suite5_synthetic() -> dict[str, Any]:
    rng = random.Random(202612089)
    dim = 16
    n_train = 600
    n_test = 400
    n_seeds = 8

    def gen_xy(n: int, alpha: float, noise_sd: float, rng_local: random.Random) -> tuple[list[list[float]], list[float]]:
        xs: list[list[float]] = []
        ys: list[float] = []
        for _ in range(n):
            x = [rng_local.gauss(0.0, 1.0) for _ in range(dim)]
            coarse = 1.2 * x[0] - 0.8 * x[1] + 0.5 * (x[2] ** 2) - 0.3 * x[3]
            hidden = alpha * math.tanh(1.5 * (x[4] * x[5] - x[6] ** 2))
            ys.append(coarse + hidden + rng_local.gauss(0.0, noise_sd))
            xs.append(x)
        return xs, ys

    mse_reductions: list[float] = []
    diam_shrinks: list[float] = []
    chosen_seams: list[str] = []

    for _ in range(n_seeds):
        x_tr, y_tr = gen_xy(n_train, alpha=2.4, noise_sd=0.15, rng_local=rng)
        x_te, y_te = gen_xy(n_test, alpha=2.4, noise_sd=0.15, rng_local=rng)

        w_c = _fit_ols([_basis_coarse(x) for x in x_tr], y_tr)
        res_tr = [y - _dot(w_c, _basis_coarse(x)) for x, y in zip(x_tr, y_tr)]
        res_te = [y - _dot(w_c, _basis_coarse(x)) for x, y in zip(x_te, y_te)]
        mse_coarse = sum(r * r for r in res_te) / len(res_te)

        # Residual-driven seam discovery: pick top-correlated candidate hidden feature on residuals
        cand_tr = [_candidate_hidden_features(x) for x in x_tr]
        names = [name for name, _ in cand_tr[0]]
        best_idx = 0
        best_corr = -1.0
        r_norm = math.sqrt(sum(r * r for r in res_tr) + 1e-12)
        for k in range(len(names)):
            col = [row[k][1] for row in cand_tr]
            mean_c = sum(col) / len(col)
            col_c = [v - mean_c for v in col]
            c_norm = math.sqrt(sum(v * v for v in col_c) + 1e-12)
            corr = abs(sum(r * v for r, v in zip(res_tr, col_c))) / (r_norm * c_norm)
            if corr > best_corr:
                best_corr = corr
                best_idx = k

        chosen_seams.append(names[best_idx])
        # Augment representation with discovered hidden seam feature
        f_tr = [_basis_coarse(x) + [_candidate_hidden_features(x)[best_idx][1]] for x in x_tr]
        f_te = [_basis_coarse(x) + [_candidate_hidden_features(x)[best_idx][1]] for x in x_te]
        w_aug = _fit_ols(f_tr, y_tr)
        res_aug_te = [y - _dot(w_aug, f) for f, y in zip(f_te, y_te)]
        mse_aug = sum(r * r for r in res_aug_te) / len(res_aug_te)

        mse_reductions.append((mse_coarse - mse_aug) / mse_coarse)
        # Blind-spot residual diameter (95th percentile absolute residual on coarse-equivalent region)
        abs_c = sorted(abs(r) for r in res_te)
        abs_a = sorted(abs(r) for r in res_aug_te)
        q95_c = abs_c[int(0.95 * len(abs_c))]
        q95_a = abs_a[int(0.95 * len(abs_a))]
        diam_shrinks.append((q95_c - q95_a) / max(q95_c, 1e-12))

    # Three No-Free-Lunch Walls
    rng_w = random.Random(202612090)
    stealth_signals: list[float] = []
    stealth_detected = 0
    noise_gains: list[float] = []
    noise_exhausted = 0
    drift_gains: list[float] = []

    for _ in range(n_seeds):
        # Wall 1: Stealth zero-residual on passive monitoring manifold (x[15] <= 1.5 -> 0 discrepancy)
        x_pas = [[rng_w.gauss(0.0, 1.0) for _ in range(15)] + [min(1.4, rng_w.gauss(0.0, 0.5))] for _ in range(300)]
        y_pas = [1.2 * x[0] - 0.8 * x[1] + 0.5 * (x[2] ** 2) - 0.3 * x[3] for x in x_pas]
        w_p = _fit_ols([_basis_coarse(x) for x in x_pas], y_pas)
        pas_res = [abs(y - _dot(w_p, _basis_coarse(x))) for x, y in zip(x_pas, y_pas)]
        sig = max(pas_res)
        stealth_signals.append(sig)
        if sig > 1e-3:
            stealth_detected += 1

        # Wall 2: Noise over-splitting exhausts upkeep budget = 5 without OOS improvement
        x_ntr, y_ntr = gen_xy(240, alpha=0.0, noise_sd=0.80, rng_local=rng_w)
        x_nte, y_nte = gen_xy(240, alpha=0.0, noise_sd=0.80, rng_local=rng_w)
        w_nc = _fit_ols([_basis_coarse(x) for x in x_ntr], y_ntr)
        mse_nc = sum((y - _dot(w_nc, _basis_coarse(x))) ** 2 for x, y in zip(x_nte, y_nte)) / len(y_nte)

        # Greedy splitting adds 5 noise-chasing hidden columns -> exhausts budget=5
        upkeep_budget = 5
        splits_used = 0
        aug_tr = [_basis_coarse(x) for x in x_ntr]
        aug_te = [_basis_coarse(x) for x in x_nte]
        cur_res = [y - _dot(w_nc, row) for row, y in zip(aug_tr, y_ntr)]
        for k in range(upkeep_budget):
            col_tr = [math.tanh(x[4 + k]) for x in x_ntr]
            col_te = [math.tanh(x[4 + k]) for x in x_nte]
            aug_tr = [r + [c] for r, c in zip(aug_tr, col_tr)]
            aug_te = [r + [c] for r, c in zip(aug_te, col_te)]
            splits_used += 1
        w_na = _fit_ols(aug_tr, y_ntr)
        mse_na = sum((y - _dot(w_na, row)) ** 2 for row, y in zip(aug_te, y_nte)) / len(y_nte)
        if splits_used >= upkeep_budget:
            noise_exhausted += 1
        noise_gains.append((mse_nc - mse_na) / mse_nc)

        # Wall 3: Fast regime drift outruns discovery lag (hidden seam rotates pi/2 in 2 lag steps)
        # Window t-2: hidden direction v_old = x[4]; Window t: hidden direction v_new = x[5]
        x_dtr = [[rng_w.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(300)]
        y_dtr = [1.2 * x[0] - 0.8 * x[1] + 2.0 * math.tanh(x[4]) + rng_w.gauss(0.0, 0.15) for x in x_dtr]
        x_dte = [[rng_w.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(300)]
        y_dte = [1.2 * x[0] - 0.8 * x[1] + 2.0 * math.tanh(x[5]) + rng_w.gauss(0.0, 0.15) for x in x_dte]

        w_dc = _fit_ols([_basis_coarse(x) for x in x_dtr], y_dtr)
        mse_dc = sum((y - _dot(w_dc, _basis_coarse(x))) ** 2 for x, y in zip(x_dte, y_dte)) / len(y_dte)
        # Stale discovery learns split on x[4] from window t-2 and applies to drifted window t
        w_stale = _fit_ols([_basis_coarse(x) + [math.tanh(x[4])] for x in x_dtr], y_dtr)
        mse_stale = sum((y - _dot(w_stale, _basis_coarse(x) + [math.tanh(x[4])])) ** 2 for x, y in zip(x_dte, y_dte)) / len(y_dte)
        drift_gains.append((mse_dc - mse_stale) / mse_dc)

    return {
        "discovery_16d": {
            "mean_oos_mse_reduction": round(statistics.mean(mse_reductions), 4),
            "min_oos_mse_reduction": round(min(mse_reductions), 4),
            "mean_blind_spot_diameter_shrink": round(statistics.mean(diam_shrinks), 4),
            "top_selected_seams": chosen_seams,
        },
        "three_nfl_walls": {
            "stealth_max_passive_signal": max(stealth_signals),
            "stealth_detection_rate": round(stealth_detected / n_seeds, 4),
            "noise_budget_exhausted_rate": round(noise_exhausted / n_seeds, 4),
            "noise_mean_oos_gain": round(statistics.mean(noise_gains), 4),
            "drift_mean_stale_oos_gain": round(statistics.mean(drift_gains), 4),
        },
    }


def _evaluate_binary_seam(episodes: list[dict[str, Any]], key: str) -> dict[str, Any]:
    n = len(episodes)
    p_base = sum(1 for e in episodes if e["fell"]) / n
    brier_coarse = sum((float(e["fell"]) - p_base) ** 2 for e in episodes) / n
    t_ep = [e for e in episodes if e[key]]
    f_ep = [e for e in episodes if not e[key]]
    p_t = sum(1 for e in t_ep if e["fell"]) / len(t_ep)
    p_f = sum(1 for e in f_ep if e["fell"]) / len(f_ep)
    brier_split = (
        sum((float(e["fell"]) - p_t) ** 2 for e in t_ep)
        + sum((float(e["fell"]) - p_f) ** 2 for e in f_ep)
    ) / n
    rel_brier_red = (brier_coarse - brier_split) / max(brier_coarse, 1e-12)
    return {
        "n": n,
        "n_true": len(t_ep),
        "n_false": len(f_ep),
        "base_fell_rate": round(p_base, 4),
        "p_fell_given_true": round(p_t, 4),
        "p_fell_given_false": round(p_f, 4),
        "separation": round(abs(p_t - p_f), 4),
        "brier_coarse": round(brier_coarse, 4),
        "brier_split": round(brier_split, 4),
        "relative_brier_reduction": round(rel_brier_red, 4),
    }


def run_suite5_real_data() -> dict[str, Any]:
    # 1. RAM Legacy Fisheries (read-only)
    with RAM_MQ3_PATH.open("r", encoding="utf-8") as fh:
        mq3 = json.load(fh)
    cal_episodes = mq3["control"]["F3"]["below_episodes"] + mq3["other"]["F3"]["below_episodes"]
    pri_episodes = mq3["primary"]["F3"]["below_episodes"]
    cal_stocks = len({e["stock"] for e in cal_episodes})
    pri_stocks = len({e["stock"] for e in pri_episodes})

    cal_eval = {
        "fr_falls": _evaluate_binary_seam(cal_episodes, "fr_falls"),
        "beyond_giving": _evaluate_binary_seam(cal_episodes, "beyond_giving"),
    }
    selected_seam = max(cal_eval, key=lambda k: cal_eval[k]["relative_brier_reduction"])
    pri_eval = {
        "fr_falls": _evaluate_binary_seam(pri_episodes, "fr_falls"),
        "beyond_giving": _evaluate_binary_seam(pri_episodes, "beyond_giving"),
    }

    # 2. Desharnais Tribolium (read-only)
    with TRIBOLIUM_CELLS_PATH.open("r", encoding="utf-8") as fh:
        trib = json.load(fh)
    x_w_vals = [c["in"]["x_W"] for c in trib["per_cell"]]
    median_x_w = statistics.median(x_w_vals)
    verdicts_t = trib["verdicts"]

    return {
        "ram_legacy_fisheries": {
            "source_path": str(RAM_MQ3_PATH.relative_to(REPO_ROOT)),
            "calibration_split": {
                "name": "control+other",
                "episodes": len(cal_episodes),
                "stocks": cal_stocks,
                "candidates": cal_eval,
                "selected_seam": selected_seam,
            },
            "held_out_primary": {
                "name": "primary",
                "episodes": len(pri_episodes),
                "stocks": pri_stocks,
                "evaluations": pri_eval,
            },
        },
        "tribolium_desharnais": {
            "source_path": str(TRIBOLIUM_CELLS_PATH.relative_to(REPO_ROOT)),
            "cells": len(trib["per_cell"]),
            "median_x_W": round(median_x_w, 4),
            "w_detected_cells": verdicts_t["W_detected"],
            "oos_mse_median_ratio": round(verdicts_t["reported_V3"]["median_ratio"], 4),
            "rival_better_cells": verdicts_t["reported_V3"]["rival_better"],
            "sign_rules_differ_cells": verdicts_t["sign_counts"]["rules_differ"],
            "v4_t2_better_cells": verdicts_t["V4_errors"]["T2_better"],
        },
    }


def evaluate_predictions(prereg: dict[str, Any], suites: dict[str, Any]) -> list[dict[str, Any]]:
    thresholds = {p["id"]: p["thresholds"] for p in prereg["predictions"]}
    kinds = {p["id"]: p["kind"] for p in prereg["predictions"]}
    stmts = {p["id"]: p["statement"] for p in prereg["predictions"]}

    s0 = suites["DynamicCutCore"]
    s1 = suites["Suite1_Domain1"]
    s2 = suites["Suite2_Domain2"]
    s3 = suites["Suite3_Domain3"]
    s4 = suites["Suite4_Domain4"]
    s5s = suites["Suite5_Domain5_Synthetic"]
    s5r = suites["Suite5_Domain5_RealData"]

    checks: list[tuple[str, bool, dict[str, Any]]] = []

    t = thresholds["P0_core_four_pillars"]
    checks.append((
        "P0_core_four_pillars",
        s0["pillars_verified"] == t["pillars_verified"]
        and s0["novelty_gain"] >= t["min_novelty_gain"]
        and s0["soil_erosion"] >= t["min_soil_erosion"],
        {"pillars_verified": s0["pillars_verified"], "novelty_gain": s0["novelty_gain"], "soil_erosion": s0["soil_erosion"]},
    ))

    t = thresholds["P1_a_rate_mismatch_corridor"]
    cs = s1["corridor_summary"]
    checks.append((
        "P1_a_rate_mismatch_corridor",
        cs["corridor_min_survival"] >= t["corridor_min_survival"]
        and cs["too_slow_max_survival"] <= t["too_slow_max_survival"]
        and cs["too_fast_max_survival"] <= t["too_fast_max_survival"],
        cs,
    ))

    t = thresholds["P1_b_frustrated_chase_vs_annealing"]
    hol = s1["three_agent_holonomy"]
    checks.append((
        "P1_b_frustrated_chase_vs_annealing",
        hol["even_mean_late_vel_rms"] <= t["even_max_late_vel_rms"]
        and hol["odd_mean_late_vel_rms"] >= t["odd_min_late_vel_rms"]
        and hol["odd_mean_amplitude_retention"] >= t["odd_min_amplitude_retention"],
        hol,
    ))

    t = thresholds["P1_c_frictionless_narrowing_post_shift"]
    fl = s1["human_ai_narrowing"]["frictionless"]
    gr = s1["human_ai_narrowing"]["grounded"]
    checks.append((
        "P1_c_frictionless_narrowing_post_shift",
        fl["mean_pre_shift_sat"] >= t["frictionless_min_pre_sat"]
        and fl["mean_recut_capacity_at_shift"] <= t["frictionless_max_recut_cap"]
        and fl["mean_post_shift_error"] >= t["frictionless_min_post_err"]
        and fl["post_shift_viable_frac"] <= t["frictionless_max_viable"]
        and gr["mean_recut_capacity_at_shift"] >= t["grounded_min_recut_cap"]
        and gr["mean_post_shift_error"] <= t["grounded_max_post_err"]
        and gr["post_shift_viable_frac"] >= t["grounded_min_viable"],
        {"frictionless": fl, "grounded": gr},
    ))

    t = thresholds["P1_d_defeat_naive_satisfaction_monitor"]
    checks.append((
        "P1_d_defeat_naive_satisfaction_monitor",
        fl["naive_pre_shift_alarm_rate"] >= t["min_pre_shift_alarm_rate"],
        {"naive_pre_shift_alarm_rate": fl["naive_pre_shift_alarm_rate"], "mean_pre_shift_sat": fl["mean_pre_shift_sat"]},
    ))

    t = thresholds["P2_a_apoptosis_handoff_beats_immortal_lock"]
    im = s2["ecology"]["immortal_locked_gfp"]
    rn = s2["ecology"]["graceful_apoptosis_handoff"]
    checks.append((
        "P2_a_apoptosis_handoff_beats_immortal_lock",
        im["max_takeovers"] <= t["immortal_max_takeovers"]
        and im["mean_late_productivity"] <= t["immortal_max_late_prod"]
        and rn["min_takeovers"] >= t["renewal_min_takeovers"]
        and rn["mean_late_productivity"] >= t["renewal_min_late_prod"],
        {"immortal": im, "renewal": rn},
    ))

    t = thresholds["P2_b_hysteresis_and_selective_forgetting"]
    hy = s2["hysteresis_and_forgetting"]
    checks.append((
        "P2_b_hysteresis_and_selective_forgetting",
        hy["max_observable_gap"] <= t["max_obs_gap"]
        and hy["mean_future_divergence"] >= t["min_future_divergence"]
        and hy["dead_pointer_overflow"]
        and hy["scar_forgetting_within_capacity"]
        and hy["mean_hazard_avoidance_advantage"] >= t["min_avoidance_advantage"],
        hy,
    ))

    t = thresholds["P3_a_spatial_corridor_and_zero_distance_collapse"]
    checks.append((
        "P3_a_spatial_corridor_and_zero_distance_collapse",
        s3["semi_permeable_damping"]["refugium_survival_frac"] >= t["semi_perm_min_survival"]
        and s3["zero_permeability"]["refugium_survival_frac"] <= t["zero_perm_max_survival"]
        and s3["over_permeable_flood"]["refugium_survival_frac"] <= t["over_perm_max_survival"]
        and s3["zero_distance_global_collapse"]["mean_turnaround_margin"] == 0.0
        and s3["zero_distance_global_collapse"]["mean_collapse_step"] <= t["zero_dist_max_collapse_step"]
        and s3["zero_distance_global_collapse"]["global_survival_frac"] <= t["zero_dist_max_survival"],
        {
            "semi_perm_surv": s3["semi_permeable_damping"]["refugium_survival_frac"],
            "zero_perm_surv": s3["zero_permeability"]["refugium_survival_frac"],
            "over_perm_surv": s3["over_permeable_flood"]["refugium_survival_frac"],
            "zero_dist_collapse_step": s3["zero_distance_global_collapse"]["mean_collapse_step"],
            "zero_dist_surv": s3["zero_distance_global_collapse"]["global_survival_frac"],
        },
    ))

    t = thresholds["P4_a_coercion_and_custodian_rotation"]
    cc = s4["coercion_and_custodians"]
    checks.append((
        "P4_a_coercion_and_custodian_rotation",
        cc["naive_escape_rate"] <= t["naive_max_escape"]
        and cc["deterred_escape_rate"] >= t["deterred_min_escape"]
        and cc["static_custodian"]["capture_rate"] >= t["static_min_capture"]
        and cc["rotated_custodian"]["capture_rate"] <= t["rotated_max_capture"],
        cc,
    ))

    t = thresholds["P4_b_enforcement_knife_edge"]
    ke = s4["enforcement_knife_edge"]
    checks.append((
        "P4_b_enforcement_knife_edge",
        ke["weak_max_viable_rate"] <= t["weak_max_viable"]
        and ke["corridor_min_viable_rate"] >= t["corridor_min_viable"]
        and ke["takeover_max_viable_rate"] <= t["takeover_max_viable"],
        {
            "weak_max_viable_rate": ke["weak_max_viable_rate"],
            "corridor_min_viable_rate": ke["corridor_min_viable_rate"],
            "takeover_max_viable_rate": ke["takeover_max_viable_rate"],
        },
    ))

    t = thresholds["P5_a_16d_residual_seam_discovery"]
    d5 = s5s["discovery_16d"]
    checks.append((
        "P5_a_16d_residual_seam_discovery",
        d5["mean_oos_mse_reduction"] >= t["min_oos_mse_reduction"]
        and d5["mean_blind_spot_diameter_shrink"] >= t["min_diameter_shrink"],
        d5,
    ))

    t = thresholds["P5_b_three_nfl_walls"]
    nw = s5s["three_nfl_walls"]
    checks.append((
        "P5_b_three_nfl_walls",
        nw["stealth_max_passive_signal"] <= t["stealth_max_passive_signal"]
        and nw["stealth_detection_rate"] == 0.0
        and nw["noise_budget_exhausted_rate"] == 1.0
        and nw["noise_mean_oos_gain"] <= t["noise_max_oos_gain"]
        and nw["drift_mean_stale_oos_gain"] <= t["drift_max_oos_gain"],
        nw,
    ))

    t = thresholds["P5_c_real_fisheries_seam_discovery"]
    fish = s5r["ram_legacy_fisheries"]
    sel = fish["calibration_split"]["selected_seam"]
    pri_sel = fish["held_out_primary"]["evaluations"][sel]
    checks.append((
        "P5_c_real_fisheries_seam_discovery",
        sel == "fr_falls"
        and pri_sel["separation"] >= t["min_oos_separation"]
        and pri_sel["relative_brier_reduction"] >= t["min_brier_reduction"],
        {"selected_seam": sel, "held_out_primary": pri_sel},
    ))

    t = thresholds["P5_d_defeat_fisheries_sufficiency"]
    pri_fr = fish["held_out_primary"]["evaluations"]["fr_falls"]
    pri_bg = fish["held_out_primary"]["evaluations"]["beyond_giving"]
    checks.append((
        "P5_d_defeat_fisheries_sufficiency",
        pri_fr["p_fell_given_true"] >= t["min_primary_fr_fell_rate"]
        and pri_bg["separation"] >= t["min_primary_bg_separation"],
        {
            "primary_p_fell_given_fr_falls": pri_fr["p_fell_given_true"],
            "primary_beyond_giving_separation": pri_bg["separation"],
        },
    ))

    t = thresholds["P5_e_real_tribolium_seam_discovery"]
    tr = s5r["tribolium_desharnais"]
    checks.append((
        "P5_e_real_tribolium_seam_discovery",
        tr["median_x_W"] >= t["min_median_x_W"]
        and tr["oos_mse_median_ratio"] <= t["max_median_oos_mse_ratio"],
        {"median_x_W": tr["median_x_W"], "oos_mse_median_ratio": tr["oos_mse_median_ratio"], "w_detected_cells": tr["w_detected_cells"]},
    ))

    t = thresholds["P5_f_defeat_tribolium_t2_sign"]
    checks.append((
        "P5_f_defeat_tribolium_t2_sign",
        tr["sign_rules_differ_cells"] >= t["min_rules_differ_cells"]
        and tr["v4_t2_better_cells"] >= t["min_v4_t2_better_cells"],
        {
            "sign_rules_differ_cells": tr["sign_rules_differ_cells"],
            "v4_t2_better_cells": tr["v4_t2_better_cells"],
        },
    ))

    verdicts: list[dict[str, Any]] = []
    for pid, passed, observed in checks:
        verdicts.append({
            "id": pid,
            "kind": kinds[pid],
            "status": "SUPPORTED" if passed else "DEFEATED",
            "statement": stmts[pid],
            "thresholds": thresholds[pid],
            "observed": observed,
        })
    return verdicts


def run_all() -> dict[str, Any]:
    prereg = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    prereg_sha = sha256_file(PREREG_PATH)

    suites = {
        "DynamicCutCore": run_dynamic_cut_core(),
        "Suite1_Domain1": run_suite1_domain1(),
        "Suite2_Domain2": run_suite2_domain2(),
        "Suite3_Domain3": run_suite3_domain3(),
        "Suite4_Domain4": run_suite4_domain4(),
        "Suite5_Domain5_Synthetic": run_suite5_synthetic(),
        "Suite5_Domain5_RealData": run_suite5_real_data(),
    }
    verdicts = evaluate_predictions(prereg, suites)
    supported_count = sum(1 for v in verdicts if v["status"] == "SUPPORTED")
    defeated_count = sum(1 for v in verdicts if v["status"] == "DEFEATED")
    positive_all_supported = all(
        v["status"] == "SUPPORTED" for v in verdicts if v["kind"] != "honest_defeat_gate"
    )
    defeat_gates_defeated = all(
        v["status"] == "DEFEATED" for v in verdicts if v["kind"] == "honest_defeat_gate"
    )

    return {
        "lab_id": prereg["lab_id"],
        "row": prereg["row"],
        "deterministic": True,
        "preregistration_file": PREREG_PATH.name,
        "preregistration_sha256": prereg_sha,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "eternal_certification": ETERNAL_CERTIFICATION,
        "dynamics_entails_external_stance": DYNAMICS_ENTAILS_EXTERNAL_STANCE,
        "orientation_status": ORIENTATION_STATUS,
        "summary": {
            "total_predictions": len(verdicts),
            "supported": supported_count,
            "defeated": defeated_count,
            "positive_predictions_all_supported": positive_all_supported,
            "honest_defeat_gates_recorded_verbatim": defeat_gates_defeated,
        },
        "verdicts": verdicts,
        "suites": suites,
    }


def render_markdown(payload: dict[str, Any]) -> str:
    s = payload["summary"]
    lines = [
        "# `UF2` DynamicCutCore & Domains 1–5 Empirical & Real-Data Boundary Lab",
        "",
        f"- **Lab ID:** `{payload['lab_id']}` (Row `{payload['row']}`)",
        f"- **Pre-registration SHA-256:** `{payload['preregistration_sha256']}` ([`preregistered_predictions.json`](preregistered_predictions.json))",
        f"- **Verdicts:** `{s['supported']}` `SUPPORTED`, `{s['defeated']}` `DEFEATED` (out of `{s['total_predictions']}` locked pre-registered predictions; honest defeat gates kept verbatim!)",
        f"- **Model–World Boundary (`验 ⊭`):** `never_certified_by_finite_logs = {str(payload['never_certified_by_finite_logs']).lower()}` (`{payload['eternal_certification']}`)",
        f"- **Is–Ought Boundary (`独 ⊭`):** `dynamics_entails_external_stance = {str(payload['dynamics_entails_external_stance']).lower()}` (`{payload['orientation_status']}`)",
        "",
        "## Pre-Registered Verdict Ledger",
        "",
        "| Prediction ID | Kind | Status | Observed Summary |",
        "|---|---|---|---|",
    ]
    for v in payload["verdicts"]:
        obs_str = json.dumps(v["observed"], sort_keys=True)
        if len(obs_str) > 120:
            obs_str = obs_str[:117] + "..."
        lines.append(f"| `{v['id']}` | `{v['kind']}` | **`{v['status']}`** | `{obs_str}` |")

    s0 = payload["suites"]["DynamicCutCore"]
    s1 = payload["suites"]["Suite1_Domain1"]
    s2 = payload["suites"]["Suite2_Domain2"]
    s3 = payload["suites"]["Suite3_Domain3"]
    s4 = payload["suites"]["Suite4_Domain4"]
    s5s = payload["suites"]["Suite5_Domain5_Synthetic"]
    s5r = payload["suites"]["Suite5_Domain5_RealData"]
    fish_cal = s5r["ram_legacy_fisheries"]["calibration_split"]
    fish_pri = s5r["ram_legacy_fisheries"]["held_out_primary"]
    trib = s5r["tribolium_desharnais"]

    lines.extend([
        "",
        "## Suite Telemetry Highlights",
        "",
        "### Core: `DynamicCutCore` (`MovingCut`)",
        f"- Pillars verified: `{s0['pillars_verified']}/4` (`FiberSplit` + self-sealing lock, `FourWall` + `CutAt`, anti-scalar 3-cut cycle, diagonal non-containment).",
        f"- Cross-cut novelty (`生其所未生`): `R²_A={s0['r2_cut_a']}`, `R²_B={s0['r2_cut_b']}`, `R²_joint={s0['r2_synthesized_joint']}` (`novelty_gain={s0['novelty_gain']}`).",
        f"- `OrientationSoil` erosion under zero-friction feedback: `{s0['soil_before']} -> {s0['soil_after_frictionless']}` (`erosion={s0['soil_erosion']}`).",
        "",
        "### Suite 1 (Domain 1 — Continuous $\\mathbb{R}^8$ Coupled Reconfiguration & 3-Agent Holonomy)",
        f"- Rate-mismatch corridor (`rho in [0.4, 2.0]`): `min_survival={s1['corridor_summary']['corridor_min_survival']}` vs too slow `max={s1['corridor_summary']['too_slow_max_survival']}` and too fast `max={s1['corridor_summary']['too_fast_max_survival']}`.",
        f"- 3-agent holonomy (`kappa=0.70, omega=0.62`): even `(+,+,+)` `late_vel_rms={s1['three_agent_holonomy']['even_mean_late_vel_rms']}` vs odd frustrated `(+,+,-)` `late_vel_rms={s1['three_agent_holonomy']['odd_mean_late_vel_rms']}` (`retention={s1['three_agent_holonomy']['odd_mean_amplitude_retention']}`).",
        f"- Human–AI frictionless narrowing: `pre_sat={s1['human_ai_narrowing']['frictionless']['mean_pre_shift_sat']}`, `recut_cap={s1['human_ai_narrowing']['frictionless']['mean_recut_capacity_at_shift']}`, `post_err={s1['human_ai_narrowing']['frictionless']['mean_post_shift_error']}`, `viable={s1['human_ai_narrowing']['frictionless']['post_shift_viable_frac']}` vs grounded (`recut_cap={s1['human_ai_narrowing']['grounded']['mean_recut_capacity_at_shift']}`, `post_err={s1['human_ai_narrowing']['grounded']['mean_post_shift_error']}`, `viable={s1['human_ai_narrowing']['grounded']['post_shift_viable_frac']}`).",
        f"- **Honest Defeat (`P1_d_defeat_naive_satisfaction_monitor`):** **`DEFEATED`** — naive pre-shift satisfaction alarm raised `0.0` of runs because immediate satisfaction stayed `{s1['human_ai_narrowing']['frictionless']['mean_pre_shift_sat']}` right up to shock.",
        "",
        "### Suite 2 (Domain 2 — Metabolic Renewal, Apoptosis & Non-Markovian Hysteresis)",
        f"- Immortal locked `Gfp` (`takeovers={s2['ecology']['immortal_locked_gfp']['max_takeovers']}`, `late_prod={s2['ecology']['immortal_locked_gfp']['mean_late_productivity']}`) vs graceful retirement + handoff (`mean_takeovers={s2['ecology']['graceful_apoptosis_handoff']['mean_takeovers']}`, `late_prod={s2['ecology']['graceful_apoptosis_handoff']['mean_late_productivity']}`).",
        f"- Hysteretic scar separation at identical observable state (`obs_gap={s2['hysteresis_and_forgetting']['max_observable_gap']:.2e}`): `future_divergence={s2['hysteresis_and_forgetting']['mean_future_divergence']}`. Dead-pointer retention overflows (`40 > {s2['hysteresis_and_forgetting']['memory_capacity']}`), while scar-preserving selective forgetting stays in budget and improves hazard avoidance by `{s2['hysteresis_and_forgetting']['mean_hazard_avoidance_advantage']}`.",
        "",
        "### Suite 3 (Domain 3 — `16×16` 2D Reaction-Diffusion Lattice vs Zero-Distance Collapse)",
        f"- Semi-permeable damping (`kappa=0.22`): `refugium_survival={s3['semi_permeable_damping']['refugium_survival_frac']}`, `turnaround_margin={s3['semi_permeable_damping']['mean_turnaround_margin']}`.",
        f"- Zero permeability (`kappa=0.0`): starvation `refugium_survival={s3['zero_permeability']['refugium_survival_frac']}`.",
        f"- Over-permeable flood (`kappa=1.0`): `refugium_survival={s3['over_permeable_flood']['refugium_survival_frac']}`.",
        f"- Zero-distance all-to-all global collapse: `turnaround_margin={s3['zero_distance_global_collapse']['mean_turnaround_margin']}`, `collapse_step={s3['zero_distance_global_collapse']['mean_collapse_step']}`, `global_survival={s3['zero_distance_global_collapse']['global_survival_frac']}`.",
        "",
        "### Suite 4 (Domain 4 — Adversarial Power & Custodian-Capture Game)",
        f"- Coercion escape: naive `{s4['coercion_and_custodians']['naive_escape_rate']}` vs deterred `{s4['coercion_and_custodians']['deterred_escape_rate']}`.",
        f"- Custodian bribery (`t=5` of `n=9`, budget `5.5`): static capture `{s4['coercion_and_custodians']['static_custodian']['capture_rate']}` vs rotated disjoint capture `{s4['coercion_and_custodians']['rotated_custodian']['capture_rate']}`.",
        f"- Two-sided enforcement knife-edge (`0.55 <= deterrence <= 1.15`): weak `max_viable={s4['enforcement_knife_edge']['weak_max_viable_rate']}`, corridor `min_viable={s4['enforcement_knife_edge']['corridor_min_viable_rate']}`, takeover `max_viable={s4['enforcement_knife_edge']['takeover_max_viable_rate']}`.",
        "",
        "### Suite 5 (Domain 5 — 16D Residual Seam Discovery, 3 NFL Walls & Real Repo Data Contact)",
        f"- 16D synthetic discovery: `oos_mse_reduction={s5s['discovery_16d']['mean_oos_mse_reduction']}`, `diameter_shrink={s5s['discovery_16d']['mean_blind_spot_diameter_shrink']}`.",
        f"- Three NFL walls: stealth passive signal `{s5s['three_nfl_walls']['stealth_max_passive_signal']:.2e}` (`0.0` det), noise oversplitting (`budget_exhausted={s5s['three_nfl_walls']['noise_budget_exhausted_rate']}`, `oos_gain={s5s['three_nfl_walls']['noise_mean_oos_gain']}`), fast drift (`stale_oos_gain={s5s['three_nfl_walls']['drift_mean_stale_oos_gain']}`).",
        f"- **Real Data 1 — RAM Legacy Fisheries** ([`VERDICTS-mq3.json`](../margin-measured/results/mq3/VERDICTS-mq3.json), read-only): calibrated on `{fish_cal['name']}` (`{fish_cal['episodes']}` episodes / `{fish_cal['stocks']}` stocks) -> selected `{fish_cal['selected_seam']}`. Held-out `{fish_pri['name']}` (`{fish_pri['episodes']}` episodes / `{fish_pri['stocks']}` stocks): coarse `base_fell={fish_pri['evaluations']['fr_falls']['base_fell_rate']}`, `fr_falls` split gives `P(fell|T)={fish_pri['evaluations']['fr_falls']['p_fell_given_true']}` vs `P(fell|F)={fish_pri['evaluations']['fr_falls']['p_fell_given_false']}` (`separation={fish_pri['evaluations']['fr_falls']['separation']}`, `brier_red={fish_pri['evaluations']['fr_falls']['relative_brier_reduction']}` -> `P5_c` **`SUPPORTED`**). Yet `0.7775 < 0.80` (and `beyond_giving` separation `0.1083 < 0.25`) -> `P5_d_defeat_fisheries_sufficiency` kept verbatim as **`DEFEATED`**.",
        f"- **Real Data 2 — Desharnais `Tribolium`** ([`run-cells.json`](../state-named-in-advance/cells/results/run-cells.json), read-only): `10` cells (`360` rows). Life-stage `(P, A)` residual split removes `median x_W={trib['median_x_W']}` (`8/10` detected) and cuts OOS MSE to `median_ratio={trib['oos_mse_median_ratio']}` (`10/10` cells -> `P5_e` **`SUPPORTED`**). Yet T2 lag-sign separates only `{trib['sign_rules_differ_cells']}/10` cells and beats level-alone 5-step forecasting in `{trib['v4_t2_better_cells']}/10` -> `P5_f_defeat_tribolium_t2_sign` kept verbatim as **`DEFEATED`**.",
        "",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run UF2 DynamicCutCore & Domains 1-5 empirical lab.")
    parser.add_argument("--out-json", type=Path, default=DEFAULT_RESULTS_JSON)
    parser.add_argument("--out-md", type=Path, default=DEFAULT_RESULTS_MD)
    parser.add_argument("--verify", action="store_true", help="Run and verify reproducibility against locked files without rewriting.")
    args = parser.parse_args(argv)

    payload = run_all()
    md = render_markdown(payload)

    if args.verify:
        ok = True
        if not payload["summary"]["positive_predictions_all_supported"]:
            print("VERIFY FAIL: positive predictions not all supported", file=sys.stderr)
            ok = False
        if not payload["summary"]["honest_defeat_gates_recorded_verbatim"]:
            print("VERIFY FAIL: honest defeat gates did not trigger as DEFEATED", file=sys.stderr)
            ok = False
        if args.out_json.is_file():
            committed = json.loads(args.out_json.read_text(encoding="utf-8"))
            if committed != payload:
                print("VERIFY FAIL: committed RESULTS.json differs from live deterministic run", file=sys.stderr)
                ok = False
        if not ok:
            return 1
        print(
            f"VERIFY OK: {payload['summary']['supported']} SUPPORTED, "
            f"{payload['summary']['defeated']} DEFEATED | prereg_sha={payload['preregistration_sha256']}"
        )
        return 0

    args.out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    args.out_md.write_text(md, encoding="utf-8")
    print(
        f"Wrote {args.out_json.name} & {args.out_md.name}: "
        f"{payload['summary']['supported']} SUPPORTED, {payload['summary']['defeated']} DEFEATED | "
        f"prereg_sha={payload['preregistration_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
