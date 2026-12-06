#!/usr/bin/env python3
"""Deterministic pre-registered trial for Row BOT2 (BipolarOpenTowerContinuous).

Exercises 8 continuous/real deterministic regimes (H1-H8) over pure Python 3
stdlib matching the three Lean 4 modules of BipolarOpenTowerContinuous:
  H1. continuous_viable_four_wall_cone (T=60, dt=0.25): real ContinuousFourWallEnvelope
      headroom holds and continuous reserve flow keeps reserve >= floor.
  H2. real_breach_coarse_only: other 3 walls fit individually & jointly; coarse draw breaks cone.
  H3. real_breach_interface_only: other 3 walls fit individually & jointly; interface draw breaks cone.
  H4. real_breach_lag_only: other 3 walls fit individually & jointly; lag draw breaks cone.
  H5. willems_small_gain_stable_vs_runaway: gamma1*gamma2 = 0.8 <= 1 stabilizes monotonically
      while gamma1*gamma2 = 1.25 > 1 escapes every finite sublevel.
  H6. continuous_gronwall_bound_vs_ode: verifies V(t) <= gronwallBound across [0, 4]
      for exact saturation, sub-bound RK4 ODE, and nonpositive-supply antitone flow.
  H7. baseDist_isometry_vs_mixing_contraction: reversible permutation preserves baseDist
      (Delta_d = 0) whereas mixState(lam=0.25) strictly contracts (Delta_d > 0) and breaks invertibility.
  H8. operational_seat_tube_absorbing_vs_supercritical: eps=0.2 <= 0.4 stays inside R=1.0
      for T=60 steps while eps=0.5 > 0.4 escapes from both boundary and origin.

Zero bare checks; strict -B -O -W error safe; zero external dependencies.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

TRIAL_ID = "BOT2-BIPOLAR-OPEN-TOWER-CONTINUOUS-TRIAL-v1"
DEFAULT_HORIZON = 60
DEFAULT_DT = 0.25


@dataclass(frozen=True)
class ContinuousFourWallConfig:
    regime: str
    floor: float
    initial_reserve: float
    coarse_draw: float
    iface_draw: float
    lag_duration: float
    lag_rate: float
    pooled_deficit: float
    replenish_rate: float

    @property
    def headroom(self) -> float:
        return self.initial_reserve - self.floor

    @property
    def lag_draw(self) -> float:
        return self.lag_duration * self.lag_rate

    @property
    def total_draw(self) -> float:
        return self.coarse_draw + self.iface_draw + self.lag_draw + self.pooled_deficit


def evaluate_continuous_four_wall(
    cfg: ContinuousFourWallConfig,
    *,
    horizon: int = DEFAULT_HORIZON,
    dt: float = DEFAULT_DT,
) -> dict[str, Any]:
    """Evaluate real four-wall envelope and continuous-time flow over T steps of dt."""
    headroom = cfg.headroom
    coarse_fits = cfg.coarse_draw <= headroom
    iface_fits = cfg.iface_draw <= headroom
    lag_fits = cfg.lag_draw <= headroom
    pooled_fits = cfg.pooled_deficit <= headroom

    unified_headroom_lhs = cfg.floor + cfg.total_draw <= cfg.initial_reserve
    unified_headroom_rhs = cfg.floor <= cfg.initial_reserve - cfg.total_draw
    unified_headroom_holds = unified_headroom_lhs and unified_headroom_rhs

    other_three_map = {
        "continuous_viable_four_wall_cone": (
            coarse_fits and iface_fits and lag_fits and pooled_fits,
            cfg.total_draw <= headroom,
        ),
        "real_breach_coarse_only": (
            iface_fits and lag_fits and pooled_fits,
            (cfg.iface_draw + cfg.lag_draw + cfg.pooled_deficit) <= headroom,
        ),
        "real_breach_interface_only": (
            coarse_fits and lag_fits and pooled_fits,
            (cfg.coarse_draw + cfg.lag_draw + cfg.pooled_deficit) <= headroom,
        ),
        "real_breach_lag_only": (
            coarse_fits and iface_fits and pooled_fits,
            (cfg.coarse_draw + cfg.iface_draw + cfg.pooled_deficit) <= headroom,
        ),
    }
    other_three_fit_individually, other_three_fit_jointly = other_three_map[cfg.regime]

    reserve = cfg.initial_reserve
    min_post_draw = reserve
    breach_step: int | None = None
    sample: list[dict[str, float | int]] = []

    for step in range(horizon):
        t = step * dt
        post_draw = reserve - cfg.total_draw
        if post_draw < min_post_draw:
            min_post_draw = post_draw
        if post_draw < cfg.floor and breach_step is None:
            breach_step = step
        next_reserve = max(0.0, reserve + (cfg.replenish_rate - cfg.total_draw) * dt)
        if step < 3 or step == horizon - 1:
            sample.append(
                {
                    "step": step,
                    "t": t,
                    "pre_reserve": reserve,
                    "post_draw_reserve": post_draw,
                    "next_reserve": next_reserve,
                }
            )
        reserve = next_reserve

    holds_floor = breach_step is None and min_post_draw >= cfg.floor
    return {
        "regime": cfg.regime,
        "horizon": horizon,
        "dt": dt,
        "t_end": horizon * dt,
        "floor": cfg.floor,
        "initial_reserve": cfg.initial_reserve,
        "headroom": headroom,
        "walls": {
            "coarse_draw": cfg.coarse_draw,
            "iface_draw": cfg.iface_draw,
            "lag_duration": cfg.lag_duration,
            "lag_rate": cfg.lag_rate,
            "lag_draw": cfg.lag_draw,
            "pooled_deficit": cfg.pooled_deficit,
            "total_draw": cfg.total_draw,
            "replenish_rate": cfg.replenish_rate,
        },
        "individual_wall_fit": {
            "coarse": coarse_fits,
            "interface": iface_fits,
            "lag": lag_fits,
            "pooled": pooled_fits,
        },
        "other_three_fit_individually": other_three_fit_individually,
        "other_three_fit_jointly": other_three_fit_jointly,
        "unified_headroom_lhs_holds": unified_headroom_lhs,
        "unified_headroom_rhs_holds": unified_headroom_rhs,
        "unified_headroom_holds": unified_headroom_holds,
        "min_post_draw_reserve": min_post_draw,
        "final_reserve": reserve,
        "breach_step": breach_step,
        "holds_floor_over_horizon": holds_floor,
        "trajectory_sample": sample,
        "config": asdict(cfg),
    }


def small_gain_weight2(gamma1: float, gamma2: float) -> float:
    """Exact OperationalSpace.Willems.smallGainWeight2."""
    return (1.0 + gamma1 * gamma1) / (1.0 + gamma2 * gamma2)


def small_gain_storage(gamma1: float, gamma2: float, x1: float, x2: float) -> float:
    """Exact OperationalSpace.Willems.smallGainStorage for gainComp."""
    return x1 * x1 + small_gain_weight2(gamma1, gamma2) * (x2 * x2)


def simulate_small_gain_branch(
    *,
    gamma1: float,
    gamma2: float,
    x0: tuple[float, float],
    horizon: int,
) -> dict[str, Any]:
    w2 = small_gain_weight2(gamma1, gamma2)
    r_bound = small_gain_storage(gamma1, gamma2, x0[0], x0[1])
    x1, x2 = x0
    max_storage = r_bound
    min_storage = r_bound
    max_step_delta = float("-inf")
    first_escape_step: int | None = None
    step2_storage: float | None = None
    prev_v = r_bound

    for step in range(1, horizon + 1):
        x1, x2 = gamma1 * x2, gamma2 * x1
        v = small_gain_storage(gamma1, gamma2, x1, x2)
        delta = v - prev_v
        if delta > max_step_delta:
            max_step_delta = delta
        if v > max_storage:
            max_storage = v
        if v < min_storage:
            min_storage = v
        if v > r_bound and first_escape_step is None:
            first_escape_step = step
        if step == 2:
            step2_storage = v
        prev_v = v

    return {
        "gamma1": gamma1,
        "gamma2": gamma2,
        "gain_product": gamma1 * gamma2,
        "small_gain_weight2": w2,
        "x0": list(x0),
        "sublevel_R": r_bound,
        "initial_storage": r_bound,
        "step2_storage": step2_storage,
        "final_storage": prev_v,
        "max_storage": max_storage,
        "min_storage": min_storage,
        "max_step_delta": max_step_delta,
        "monotone_nonincreasing": max_step_delta <= 1e-12,
        "stays_in_sublevel": first_escape_step is None and max_storage <= r_bound + 1e-12,
        "first_escape_step": first_escape_step,
    }


def evaluate_willems_small_gain(horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    x0 = (3.0, 2.0)
    stable = simulate_small_gain_branch(gamma1=0.8, gamma2=1.0, x0=x0, horizon=horizon)
    runaway = simulate_small_gain_branch(gamma1=1.25, gamma2=1.0, x0=x0, horizon=horizon)
    return {
        "regime": "willems_small_gain_stable_vs_runaway",
        "horizon": horizon,
        "stable_branch": stable,
        "runaway_branch": runaway,
    }


def gronwall_bound(v0: float, k_coef: float, eps: float, elapsed: float) -> float:
    """Mathlib gronwallBound formula used by OperationalSpace.ContinuousDissipative."""
    if k_coef == 0.0:
        return v0 + eps * elapsed
    return v0 * math.exp(k_coef * elapsed) + (eps / k_coef) * (math.exp(k_coef * elapsed) - 1.0)


def evaluate_continuous_gronwall() -> dict[str, Any]:
    a = 0.0
    b = 4.0
    sample_dt = 0.25
    n_samples = round((b - a) / sample_dt) + 1
    substeps_per_sample = 16
    fine_dt = sample_dt / substeps_per_sample

    v0 = 1.0
    k_coef = 0.5
    eps = 0.25

    def sub_rhs(t: float, v: float) -> float:
        return k_coef * v + eps * 0.5 * (1.0 + math.cos(t))

    v_rk4 = v0
    t_curr = a
    max_sat_error = 0.0
    max_rk4_excess = float("-inf")
    min_rk4_margin = float("inf")
    max_antitone_error = 0.0
    antitone_monotone = True
    prev_antitone = 2.0

    grid: list[dict[str, float]] = []
    for idx in range(n_samples):
        t = a + idx * sample_dt
        bound = gronwall_bound(v0, k_coef, eps, t - a)
        v_sat = 1.5 * math.exp(0.5 * t) - 0.5
        sat_err = abs(v_sat - bound)
        if sat_err > max_sat_error:
            max_sat_error = sat_err

        rk4_excess = v_rk4 - bound
        if rk4_excess > max_rk4_excess:
            max_rk4_excess = rk4_excess
        if idx > 0 and (bound - v_rk4) < min_rk4_margin:
            min_rk4_margin = bound - v_rk4

        v_anti = 2.0 * math.exp(-0.5 * t)
        anti_bound = gronwall_bound(2.0, -0.5, 0.0, t - a)
        anti_err = abs(v_anti - anti_bound)
        if anti_err > max_antitone_error:
            max_antitone_error = anti_err
        if v_anti > prev_antitone + 1e-12:
            antitone_monotone = False
        prev_antitone = v_anti

        if idx in (0, 4, 8, 12, 16):
            grid.append(
                {
                    "t": t,
                    "v_sat": v_sat,
                    "v_rk4_sub": v_rk4,
                    "gronwall_bound": bound,
                    "v_antitone": v_anti,
                }
            )

        if idx < n_samples - 1:
            for _ in range(substeps_per_sample):
                k1 = sub_rhs(t_curr, v_rk4)
                k2 = sub_rhs(t_curr + 0.5 * fine_dt, v_rk4 + 0.5 * fine_dt * k1)
                k3 = sub_rhs(t_curr + 0.5 * fine_dt, v_rk4 + 0.5 * fine_dt * k2)
                k4 = sub_rhs(t_curr + fine_dt, v_rk4 + fine_dt * k3)
                v_rk4 = v_rk4 + (fine_dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
                t_curr += fine_dt

    return {
        "regime": "continuous_gronwall_bound_vs_ode",
        "interval": [a, b],
        "sample_dt": sample_dt,
        "sample_count": n_samples,
        "k_coef": k_coef,
        "eps": eps,
        "v0": v0,
        "max_saturation_abs_error": max_sat_error,
        "max_rk4_minus_gronwall": max_rk4_excess,
        "min_positive_rk4_margin": min_rk4_margin,
        "rk4_within_gronwall_all_grid": max_rk4_excess <= 1e-12,
        "antitone_monotone_nonincreasing": antitone_monotone,
        "max_antitone_bound_error": max_antitone_error,
        "grid_samples": grid,
    }


def simplex_base_dist(p: tuple[float, float, float], q: tuple[float, float, float]) -> float:
    """Exact OperationalSpace.SimplexBase baseDist: (1/2) * sum |p_i - q_i|."""
    return 0.5 * sum(abs(a - b) for a, b in zip(p, q))


def perm_channel(p: tuple[float, float, float]) -> tuple[float, float, float]:
    return (p[1], p[2], p[0])


def perm_inverse(p: tuple[float, float, float]) -> tuple[float, float, float]:
    return (p[2], p[0], p[1])


def mix_state(
    lam: float,
    rho: tuple[float, float, float],
    anchor: tuple[float, float, float],
) -> tuple[float, float, float]:
    return (
        (1.0 - lam) * rho[0] + lam * anchor[0],
        (1.0 - lam) * rho[1] + lam * anchor[1],
        (1.0 - lam) * rho[2] + lam * anchor[2],
    )


def evaluate_base_dist_isometry_vs_mixing(horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    rho = (0.5, 0.5, 0.0)
    sigma = (0.0, 0.25, 0.75)
    anchor = (0.25, 0.25, 0.5)
    lam = 0.25

    d0 = simplex_base_dist(rho, sigma)
    p_rho, p_sigma = rho, sigma
    max_iso_delta = 0.0
    inverse_exact = True
    for _ in range(horizon):
        nxt_rho = perm_channel(p_rho)
        nxt_sigma = perm_channel(p_sigma)
        if perm_inverse(nxt_rho) != p_rho or perm_inverse(nxt_sigma) != p_sigma:
            inverse_exact = False
        delta = abs(simplex_base_dist(nxt_rho, nxt_sigma) - d0)
        if delta > max_iso_delta:
            max_iso_delta = delta
        p_rho, p_sigma = nxt_rho, nxt_sigma

    m1_rho = mix_state(lam, rho, anchor)
    m1_sigma = mix_state(lam, sigma, anchor)
    d1_mix = simplex_base_dist(m1_rho, m1_sigma)
    delta_d_step1 = d0 - d1_mix
    expected_d1 = (1.0 - lam) * d0

    m_rho, m_sigma = rho, sigma
    max_mix_formula_error = 0.0
    strictly_contracting = True
    prev_d = d0
    for step in range(1, horizon + 1):
        m_rho = mix_state(lam, m_rho, anchor)
        m_sigma = mix_state(lam, m_sigma, anchor)
        d_step = simplex_base_dist(m_rho, m_sigma)
        if not (d_step < prev_d):
            strictly_contracting = False
        err = abs(d_step - ((1.0 - lam) ** step) * d0)
        if err > max_mix_formula_error:
            max_mix_formula_error = err
        prev_d = d_step

    return {
        "regime": "baseDist_isometry_vs_mixing_contraction",
        "horizon": horizon,
        "rho": list(rho),
        "sigma": list(sigma),
        "anchor": list(anchor),
        "lam": lam,
        "initial_baseDist": d0,
        "isometry_branch": {
            "channel": "cyclic_permutation_3",
            "final_baseDist": simplex_base_dist(p_rho, p_sigma),
            "step1_delta_d": d0 - simplex_base_dist(perm_channel(rho), perm_channel(sigma)),
            "max_isometry_abs_delta": max_iso_delta,
            "two_sided_inverse_exact": inverse_exact,
        },
        "mixing_branch": {
            "step1_baseDist": d1_mix,
            "expected_step1_baseDist": expected_d1,
            "step1_delta_d": delta_d_step1,
            "final_baseDist": prev_d,
            "strictly_contracting_all_steps": strictly_contracting,
            "max_scaling_formula_error": max_mix_formula_error,
            "left_inverse_blocked_by_dpi": d1_mix < d0,
        },
    }


def evaluate_seat_tube_branch(
    *,
    alpha: float,
    radius: float,
    eps: float,
    horizon: int,
) -> dict[str, Any]:
    threshold = (1.0 - alpha) * radius
    lhs_holds = alpha * radius + eps <= radius + 1e-12
    rhs_holds = eps <= threshold + 1e-12

    def run_from(r0: float) -> dict[str, Any]:
        r = r0
        max_r = r0
        escape_step: int | None = None
        escape_val: float | None = None
        for step in range(1, horizon + 1):
            r = round(alpha * r + eps, 12)
            if r > max_r:
                max_r = r
            if r > radius and escape_step is None:
                escape_step = step
                escape_val = r
        return {
            "r0": r0,
            "max_excursion": max_r,
            "final_excursion": r,
            "stays_within_radius": escape_step is None and max_r <= radius + 1e-12,
            "escape_step": escape_step,
            "excursion_at_escape": escape_val,
        }

    return {
        "alpha": alpha,
        "radius": radius,
        "eps": eps,
        "absorbing_threshold": threshold,
        "alpha_R_plus_eps": alpha * radius + eps,
        "absorbing_lhs_holds": lhs_holds,
        "absorbing_rhs_holds": rhs_holds,
        "iff_consistent": lhs_holds == rhs_holds,
        "from_boundary": run_from(radius),
        "from_origin": run_from(0.0),
    }


def evaluate_operational_seat_tube(horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    alpha = 0.6
    radius = 1.0
    absorbing = evaluate_seat_tube_branch(alpha=alpha, radius=radius, eps=0.2, horizon=horizon)
    supercritical = evaluate_seat_tube_branch(alpha=alpha, radius=radius, eps=0.5, horizon=horizon)
    return {
        "regime": "operational_seat_tube_absorbing_vs_supercritical",
        "horizon": horizon,
        "absorbing_branch": absorbing,
        "supercritical_branch": supercritical,
    }


def run_all(*, horizon: int = DEFAULT_HORIZON, dt: float = DEFAULT_DT) -> dict[str, Any]:
    """Execute all 8 pre-registered deterministic BOT2 regimes."""
    four_wall_configs = [
        ContinuousFourWallConfig(
            regime="continuous_viable_four_wall_cone",
            floor=10.0,
            initial_reserve=30.0,
            coarse_draw=3.0,
            iface_draw=2.0,
            lag_duration=1.5,
            lag_rate=2.0,
            pooled_deficit=4.0,
            replenish_rate=12.0,
        ),
        ContinuousFourWallConfig(
            regime="real_breach_coarse_only",
            floor=10.0,
            initial_reserve=25.0,
            coarse_draw=16.0,
            iface_draw=2.0,
            lag_duration=1.5,
            lag_rate=2.0,
            pooled_deficit=2.5,
            replenish_rate=0.0,
        ),
        ContinuousFourWallConfig(
            regime="real_breach_interface_only",
            floor=10.0,
            initial_reserve=25.0,
            coarse_draw=2.5,
            iface_draw=16.0,
            lag_duration=1.5,
            lag_rate=2.0,
            pooled_deficit=2.0,
            replenish_rate=0.0,
        ),
        ContinuousFourWallConfig(
            regime="real_breach_lag_only",
            floor=10.0,
            initial_reserve=25.0,
            coarse_draw=2.5,
            iface_draw=2.0,
            lag_duration=5.5,
            lag_rate=3.0,
            pooled_deficit=2.5,
            replenish_rate=0.0,
        ),
    ]

    outcomes: dict[str, Any] = {}
    for cfg in four_wall_configs:
        outcomes[cfg.regime] = evaluate_continuous_four_wall(cfg, horizon=horizon, dt=dt)

    outcomes["willems_small_gain_stable_vs_runaway"] = evaluate_willems_small_gain(horizon=horizon)
    outcomes["continuous_gronwall_bound_vs_ode"] = evaluate_continuous_gronwall()
    outcomes["baseDist_isometry_vs_mixing_contraction"] = evaluate_base_dist_isometry_vs_mixing(
        horizon=horizon
    )
    outcomes["operational_seat_tube_absorbing_vs_supercritical"] = evaluate_operational_seat_tube(
        horizon=horizon
    )

    h1 = outcomes["continuous_viable_four_wall_cone"]
    h2 = outcomes["real_breach_coarse_only"]
    h3 = outcomes["real_breach_interface_only"]
    h4 = outcomes["real_breach_lag_only"]
    h5 = outcomes["willems_small_gain_stable_vs_runaway"]
    h6 = outcomes["continuous_gronwall_bound_vs_ode"]
    h7 = outcomes["baseDist_isometry_vs_mixing_contraction"]
    h8 = outcomes["operational_seat_tube_absorbing_vs_supercritical"]

    checks = {
        "H1_continuous_viable_cone_holds": (
            h1["unified_headroom_holds"] and h1["holds_floor_over_horizon"] and h1["breach_step"] is None
        ),
        "H2_real_breach_coarse_only_surgical": (
            h2["other_three_fit_individually"]
            and h2["other_three_fit_jointly"]
            and (not h2["individual_wall_fit"]["coarse"])
            and (not h2["unified_headroom_holds"])
            and h2["breach_step"] == 0
        ),
        "H3_real_breach_interface_only_surgical": (
            h3["other_three_fit_individually"]
            and h3["other_three_fit_jointly"]
            and (not h3["individual_wall_fit"]["interface"])
            and (not h3["unified_headroom_holds"])
            and h3["breach_step"] == 0
        ),
        "H4_real_breach_lag_only_surgical": (
            h4["other_three_fit_individually"]
            and h4["other_three_fit_jointly"]
            and (not h4["individual_wall_fit"]["lag"])
            and (not h4["unified_headroom_holds"])
            and h4["breach_step"] == 0
        ),
        "H5_willems_small_gain_dichotomy": (
            h5["stable_branch"]["gain_product"] <= 1.0
            and h5["stable_branch"]["monotone_nonincreasing"]
            and h5["stable_branch"]["stays_in_sublevel"]
            and h5["runaway_branch"]["gain_product"] > 1.0
            and (not h5["runaway_branch"]["stays_in_sublevel"])
            and h5["runaway_branch"]["first_escape_step"] is not None
        ),
        "H6_continuous_gronwall_bound_vs_ode": (
            h6["max_saturation_abs_error"] < 1e-12
            and h6["rk4_within_gronwall_all_grid"]
            and h6["min_positive_rk4_margin"] > 0.0
            and h6["antitone_monotone_nonincreasing"]
            and h6["max_antitone_bound_error"] < 1e-12
        ),
        "H7_baseDist_isometry_vs_mixing_contraction": (
            h7["isometry_branch"]["step1_delta_d"] == 0.0
            and h7["isometry_branch"]["max_isometry_abs_delta"] < 1e-12
            and h7["isometry_branch"]["two_sided_inverse_exact"]
            and h7["mixing_branch"]["step1_delta_d"] > 0.0
            and h7["mixing_branch"]["strictly_contracting_all_steps"]
            and h7["mixing_branch"]["max_scaling_formula_error"] < 1e-12
            and h7["mixing_branch"]["left_inverse_blocked_by_dpi"]
        ),
        "H8_operational_seat_tube_absorbing_vs_supercritical": (
            h8["absorbing_branch"]["iff_consistent"]
            and h8["absorbing_branch"]["absorbing_rhs_holds"]
            and h8["absorbing_branch"]["from_boundary"]["stays_within_radius"]
            and h8["absorbing_branch"]["from_origin"]["stays_within_radius"]
            and h8["supercritical_branch"]["iff_consistent"]
            and (not h8["supercritical_branch"]["absorbing_rhs_holds"])
            and (not h8["supercritical_branch"]["from_boundary"]["stays_within_radius"])
            and h8["supercritical_branch"]["from_boundary"]["escape_step"] == 1
            and (not h8["supercritical_branch"]["from_origin"]["stays_within_radius"])
            and h8["supercritical_branch"]["from_origin"]["escape_step"] == 4
        ),
    }

    return {
        "trial_id": TRIAL_ID,
        "horizon": horizon,
        "dt": dt,
        "regime_count": len(outcomes),
        "never_certified_by_finite_logs": True,
        "eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "dynamics_entails_external_stance": False,
        "orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN",
        "pre_registered_checks": checks,
        "all_checks_passed": all(checks.values()),
        "outcomes": outcomes,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run BOT2 BipolarOpenTowerContinuous trial.")
    parser.add_argument(
        "--output",
        default=str(Path(__file__).resolve().parent / "RESULTS.json"),
        help="Path to write JSON results.",
    )
    args = parser.parse_args(argv)
    results = run_all()
    out_path = Path(args.output)
    out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if results["all_checks_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
