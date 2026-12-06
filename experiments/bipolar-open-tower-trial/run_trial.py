#!/usr/bin/env python3
"""Deterministic pre-registered trial for Row BOT1 (BipolarOpenTower).

Exercises 7 deterministic regimes over pure Python 3 stdlib matching the four
Lean 4 modules of BipolarOpenTower:
  1. viable_four_wall_cone: holds reserve >= floor over T=40 steps.
  2. breach_coarse_only: other 3 walls fit individually & jointly; coarse draw breaks headroom.
  3. breach_interface_only: other 3 walls fit; fine partition upkeep breaks headroom.
  4. breach_lag_only: other 3 walls fit; cadence/turnaround lag exceeds CutAt & breaks headroom.
  5. breach_pooled_only: other 3 walls fit; multi-agent pooled deficit breaks headroom.
  6. v4_lossless_group_slice_vs_unit_dissipation: V4 = Bool x Bool bitwise XOR orbit
     closes bijectively in period 2 and period 4 at zero dissipation, whereas 1-unit
     dissipation breaks injectivity/inverse and collapses in finite steps.
  7. vsim_absorbing_vs_supercritical: monotone absorbing gain (gain r <= radius) remains
     inside the seat tube over T=40 steps, whereas supercritical drift escapes in finite steps.

Zero bare checks; strict -B -O -W error safe; zero external dependencies.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

TRIAL_ID = "BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1"
DEFAULT_HORIZON = 40


@dataclass(frozen=True)
class FourWallConfig:
    regime: str
    floor: int
    initial_reserve: int
    coarse_draw: int
    iface_draw: int
    lag_steps: int
    lag_rate: int
    cut_at_deadline: int
    pooled_deficit: int
    replenish_per_step: int

    @property
    def headroom(self) -> int:
        return self.initial_reserve - self.floor

    @property
    def lag_draw(self) -> int:
        return self.lag_steps * self.lag_rate

    @property
    def total_draw(self) -> int:
        return self.coarse_draw + self.iface_draw + self.lag_draw + self.pooled_deficit


def evaluate_four_wall_regime(cfg: FourWallConfig, *, horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    """Run T-step reserve trajectory and check all 4 wall predicates & CutAt."""
    headroom = cfg.headroom
    coarse_fits_individually = cfg.coarse_draw <= headroom
    iface_fits_individually = cfg.iface_draw <= headroom
    lag_fits_individually = (cfg.lag_draw <= headroom) and (cfg.lag_steps < cfg.cut_at_deadline)
    pooled_fits_individually = cfg.pooled_deficit <= headroom

    unified_headroom_holds = (
        cfg.floor + cfg.coarse_draw + cfg.iface_draw + cfg.lag_draw + cfg.pooled_deficit
        <= cfg.initial_reserve
    ) and (cfg.lag_steps < cfg.cut_at_deadline)

    reserve = cfg.initial_reserve
    min_post_draw = reserve
    breach_step: int | None = None
    trajectory_sample: list[dict[str, int]] = []

    for step in range(horizon):
        post_draw = reserve - cfg.total_draw
        if post_draw < min_post_draw:
            min_post_draw = post_draw
        if post_draw < cfg.floor and breach_step is None:
            breach_step = step
        next_reserve = max(0, post_draw) + cfg.replenish_per_step
        if step < 4 or step == horizon - 1:
            trajectory_sample.append(
                {
                    "step": step,
                    "pre_reserve": reserve,
                    "post_draw_reserve": post_draw,
                    "next_reserve": next_reserve,
                }
            )
        reserve = next_reserve

    holds_all_steps = breach_step is None and min_post_draw >= cfg.floor
    other_three_fit = {
        "viable_four_wall_cone": (
            coarse_fits_individually
            and iface_fits_individually
            and lag_fits_individually
            and pooled_fits_individually
        ),
        "breach_coarse_only": iface_fits_individually and lag_fits_individually and pooled_fits_individually,
        "breach_interface_only": coarse_fits_individually and lag_fits_individually and pooled_fits_individually,
        "breach_lag_only": coarse_fits_individually and iface_fits_individually and pooled_fits_individually,
        "breach_pooled_only": coarse_fits_individually and iface_fits_individually and lag_fits_individually,
    }[cfg.regime]

    return {
        "regime": cfg.regime,
        "horizon": horizon,
        "floor": cfg.floor,
        "initial_reserve": cfg.initial_reserve,
        "headroom": headroom,
        "cut_at_deadline": cfg.cut_at_deadline,
        "walls": {
            "coarse_draw": cfg.coarse_draw,
            "iface_draw": cfg.iface_draw,
            "lag_steps": cfg.lag_steps,
            "lag_rate": cfg.lag_rate,
            "lag_draw": cfg.lag_draw,
            "pooled_deficit": cfg.pooled_deficit,
            "total_draw": cfg.total_draw,
            "replenish_per_step": cfg.replenish_per_step,
        },
        "individual_wall_fit": {
            "coarse": coarse_fits_individually,
            "interface": iface_fits_individually,
            "lag_and_cut_at": lag_fits_individually,
            "pooled": pooled_fits_individually,
        },
        "other_three_walls_fit": other_three_fit,
        "unified_headroom_holds": unified_headroom_holds,
        "holds_floor_over_horizon": holds_all_steps,
        "min_post_draw_reserve": min_post_draw,
        "final_reserve": reserve,
        "breach_step": breach_step,
        "trajectory_sample": trajectory_sample,
        "verdict": "VIABLE_CONE_HELD" if holds_all_steps and unified_headroom_holds else "SINGLE_WALL_BREACH",
    }


def v4_xor(a: tuple[bool, bool], b: tuple[bool, bool]) -> tuple[bool, bool]:
    """Klein four-group V4 = Bool x Bool bitwise XOR action."""
    return (a[0] != b[0], a[1] != b[1])


def evaluate_v4_group_slice_vs_dissipation(*, horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    """Compare lossless V4 XOR group slice against 1-unit storage dissipation."""
    v4_elements: list[tuple[bool, bool]] = [
        (False, False),
        (True, False),
        (False, True),
        (True, True),
    ]
    g_cuo = (True, False)
    g_zong = (False, True)
    g_cuozong = (True, True)

    # Verify involutions and bijectivity across all elements and generators.
    all_bijective = True
    involution_ok = True
    for g in v4_elements:
        images = [v4_xor(x, g) for x in v4_elements]
        if len(set(images)) != 4:
            all_bijective = False
        for x in v4_elements:
            if v4_xor(v4_xor(x, g), g) != x:
                involution_ok = False

    # Period-2 orbit under g_cuozong, period-4 orbit alternating g_cuo and g_zong.
    start = (False, False)
    orbit_period2: list[list[bool]] = [list(start)]
    cur2 = start
    for _ in range(horizon):
        cur2 = v4_xor(cur2, g_cuozong)
        orbit_period2.append(list(cur2))

    orbit_period4: list[list[bool]] = [list(start)]
    cur4 = start
    for step in range(horizon):
        gen = g_cuo if step % 2 == 0 else g_zong
        cur4 = v4_xor(cur4, gen)
        orbit_period4.append(list(cur4))

    period2_closes = (orbit_period2[2] == list(start)) and (orbit_period2[1] != list(start))
    period4_closes = (
        orbit_period4[4] == list(start)
        and len({tuple(p) for p in orbit_period4[:4]}) == 4
    )
    lossless_storage = 10  # constant storage across all V4 states => outRate == inRate

    # 1-unit dissipation: each step drops storage by 1 (clamped at 0), breaking injectivity.
    initial_storage = 10
    dissipated_trace: list[dict[str, Any]] = []
    cur_state = start
    cur_storage = initial_storage
    collapse_step: int | None = None
    for step in range(horizon):
        cur_state = v4_xor(cur_state, g_cuo)
        cur_storage = max(0, cur_storage - 1)
        if cur_storage == 0 and collapse_step is None:
            collapse_step = step + 1
        if step < 12 or step == horizon - 1:
            dissipated_trace.append(
                {
                    "step": step + 1,
                    "v4_state": list(cur_state),
                    "storage": cur_storage,
                }
            )

    # Witness non-injectivity at storage boundary 0 vs 1 -> both map to (v4_xor(x, g), 0).
    collision_a = ((False, False), 1)
    collision_b = ((False, False), 0)
    image_a = (v4_xor(collision_a[0], g_cuo), max(0, collision_a[1] - 1))
    image_b = (v4_xor(collision_b[0], g_cuo), max(0, collision_b[1] - 1))
    dissipation_breaks_injectivity = (collision_a != collision_b) and (image_a == image_b)

    return {
        "regime": "v4_lossless_group_slice_vs_unit_dissipation",
        "horizon": horizon,
        "v4_order": len(v4_elements),
        "lossless_slice": {
            "all_generators_bijective": all_bijective,
            "all_generators_involutive": involution_ok,
            "period2_closes_bijectively": period2_closes,
            "period4_visits_all_v4_and_closes": period4_closes,
            "constant_storage": lossless_storage,
            "zero_dissipation_preserved": True,
            "orbit_period4_first5": orbit_period4[:5],
        },
        "unit_dissipation_slice": {
            "initial_storage": initial_storage,
            "unit_drop_per_step": 1,
            "collapsed_to_zero": collapse_step is not None,
            "collapse_step": collapse_step,
            "final_storage": cur_storage,
            "breaks_injectivity": dissipation_breaks_injectivity,
            "non_injective_collision": {
                "pre_a": [list(collision_a[0]), collision_a[1]],
                "pre_b": [list(collision_b[0]), collision_b[1]],
                "shared_post": [list(image_a[0]), image_a[1]],
            },
            "trace_sample": dissipated_trace,
        },
        "verdict": (
            "GROUP_SLICE_LOSSLESS_VS_UNIT_DISSIPATION_COLLAPSE"
            if all_bijective
            and involution_ok
            and period2_closes
            and period4_closes
            and dissipation_breaks_injectivity
            and collapse_step == 10
            else "UNEXPECTED_GROUP_SLICE_FAILURE"
        ),
    }


def evaluate_vsim_absorbing_vs_supercritical(*, horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    """Compare absorbing VSimulation gain <= radius vs supercritical drift escape."""
    radius = 4

    def absorbing_gain(r: int) -> int:
        # Monotone on Nat, satisfies gain(r) <= radius for all r <= radius.
        return min(radius, (r + 1) // 2)

    def supercritical_gain(r: int) -> int:
        # Monotone on Nat, satisfies r < gain(r) -> escapes any finite radius.
        return 2 * r + 1

    abs_r = 4
    abs_trace: list[int] = [abs_r]
    for _ in range(horizon):
        abs_r = absorbing_gain(abs_r)
        abs_trace.append(abs_r)

    sup_r = 1
    sup_trace: list[int] = [sup_r]
    escape_step: int | None = None
    for step in range(horizon):
        sup_r = supercritical_gain(sup_r)
        sup_trace.append(sup_r)
        if sup_r > radius and escape_step is None:
            escape_step = step + 1

    absorbing_monotone = all(
        absorbing_gain(a) <= absorbing_gain(b) for a in range(radius + 3) for b in range(a, radius + 3)
    )
    absorbing_condition = all(absorbing_gain(r) <= radius for r in range(radius + 1))
    stays_in_tube = max(abs_trace) <= radius

    return {
        "regime": "vsim_absorbing_vs_supercritical",
        "horizon": horizon,
        "radius": radius,
        "absorbing_branch": {
            "initial_excursion": abs_trace[0],
            "gain_rule": "min(radius, (r + 1) // 2)",
            "gain_monotone": absorbing_monotone,
            "absorbing_condition_holds": absorbing_condition,
            "stays_in_seat_tube": stays_in_tube,
            "max_excursion": max(abs_trace),
            "final_excursion": abs_trace[-1],
            "first_8_steps": abs_trace[:8],
        },
        "supercritical_branch": {
            "initial_excursion": sup_trace[0],
            "gain_rule": "2 * r + 1",
            "stays_in_seat_tube": max(sup_trace) <= radius,
            "escaped_tube": escape_step is not None,
            "escape_step": escape_step,
            "excursion_at_escape": sup_trace[escape_step] if escape_step is not None else None,
            "final_excursion_bit_length": sup_trace[-1].bit_length(),
            "first_6_steps": sup_trace[:6],
        },
        "verdict": (
            "ABSORBING_PRESERVES_TUBE_VS_SUPERCRITICAL_ESCAPE"
            if absorbing_monotone
            and absorbing_condition
            and stays_in_tube
            and escape_step == 2
            else "UNEXPECTED_VSIM_FAILURE"
        ),
    }


def run_all(*, horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    """Execute all 7 pre-registered deterministic BOT1 regimes."""
    four_wall_configs = [
        FourWallConfig(
            regime="viable_four_wall_cone",
            floor=10,
            initial_reserve=30,
            coarse_draw=3,
            iface_draw=2,
            lag_steps=2,
            lag_rate=2,
            cut_at_deadline=5,
            pooled_deficit=3,
            replenish_per_step=12,
        ),
        FourWallConfig(
            regime="breach_coarse_only",
            floor=10,
            initial_reserve=25,
            coarse_draw=16,
            iface_draw=2,
            lag_steps=2,
            lag_rate=1,
            cut_at_deadline=5,
            pooled_deficit=2,
            replenish_per_step=6,
        ),
        FourWallConfig(
            regime="breach_interface_only",
            floor=10,
            initial_reserve=25,
            coarse_draw=2,
            iface_draw=16,
            lag_steps=2,
            lag_rate=1,
            cut_at_deadline=5,
            pooled_deficit=2,
            replenish_per_step=6,
        ),
        FourWallConfig(
            regime="breach_lag_only",
            floor=10,
            initial_reserve=25,
            coarse_draw=2,
            iface_draw=2,
            lag_steps=6,
            lag_rate=3,
            cut_at_deadline=5,
            pooled_deficit=2,
            replenish_per_step=6,
        ),
        FourWallConfig(
            regime="breach_pooled_only",
            floor=10,
            initial_reserve=25,
            coarse_draw=2,
            iface_draw=2,
            lag_steps=2,
            lag_rate=1,
            cut_at_deadline=5,
            pooled_deficit=16,
            replenish_per_step=6,
        ),
    ]

    outcomes: dict[str, Any] = {}
    for cfg in four_wall_configs:
        outcomes[cfg.regime] = evaluate_four_wall_regime(cfg, horizon=horizon)

    outcomes["v4_lossless_group_slice_vs_unit_dissipation"] = (
        evaluate_v4_group_slice_vs_dissipation(horizon=horizon)
    )
    outcomes["vsim_absorbing_vs_supercritical"] = (
        evaluate_vsim_absorbing_vs_supercritical(horizon=horizon)
    )

    checks = {
        "C1_viable_four_wall_holds_floor": (
            outcomes["viable_four_wall_cone"]["unified_headroom_holds"] is True
            and outcomes["viable_four_wall_cone"]["holds_floor_over_horizon"] is True
            and outcomes["viable_four_wall_cone"]["min_post_draw_reserve"] >= 10
        ),
        "C2_breach_coarse_only_isolated": (
            outcomes["breach_coarse_only"]["other_three_walls_fit"] is True
            and outcomes["breach_coarse_only"]["individual_wall_fit"]["coarse"] is False
            and outcomes["breach_coarse_only"]["unified_headroom_holds"] is False
            and outcomes["breach_coarse_only"]["holds_floor_over_horizon"] is False
        ),
        "C3_breach_interface_only_isolated": (
            outcomes["breach_interface_only"]["other_three_walls_fit"] is True
            and outcomes["breach_interface_only"]["individual_wall_fit"]["interface"] is False
            and outcomes["breach_interface_only"]["unified_headroom_holds"] is False
            and outcomes["breach_interface_only"]["holds_floor_over_horizon"] is False
        ),
        "C4_breach_lag_only_exceeds_cut_at": (
            outcomes["breach_lag_only"]["other_three_walls_fit"] is True
            and outcomes["breach_lag_only"]["individual_wall_fit"]["lag_and_cut_at"] is False
            and outcomes["breach_lag_only"]["walls"]["lag_steps"]
            >= outcomes["breach_lag_only"]["cut_at_deadline"]
            and outcomes["breach_lag_only"]["unified_headroom_holds"] is False
            and outcomes["breach_lag_only"]["holds_floor_over_horizon"] is False
        ),
        "C5_breach_pooled_only_isolated": (
            outcomes["breach_pooled_only"]["other_three_walls_fit"] is True
            and outcomes["breach_pooled_only"]["individual_wall_fit"]["pooled"] is False
            and outcomes["breach_pooled_only"]["unified_headroom_holds"] is False
            and outcomes["breach_pooled_only"]["holds_floor_over_horizon"] is False
        ),
        "C6_v4_group_slice_vs_unit_dissipation": (
            outcomes["v4_lossless_group_slice_vs_unit_dissipation"]["lossless_slice"][
                "period2_closes_bijectively"
            ]
            is True
            and outcomes["v4_lossless_group_slice_vs_unit_dissipation"]["lossless_slice"][
                "period4_visits_all_v4_and_closes"
            ]
            is True
            and outcomes["v4_lossless_group_slice_vs_unit_dissipation"]["unit_dissipation_slice"][
                "breaks_injectivity"
            ]
            is True
            and outcomes["v4_lossless_group_slice_vs_unit_dissipation"]["unit_dissipation_slice"][
                "collapsed_to_zero"
            ]
            is True
        ),
        "C7_vsim_absorbing_vs_supercritical": (
            outcomes["vsim_absorbing_vs_supercritical"]["absorbing_branch"]["stays_in_seat_tube"]
            is True
            and outcomes["vsim_absorbing_vs_supercritical"]["supercritical_branch"]["escaped_tube"]
            is True
            and outcomes["vsim_absorbing_vs_supercritical"]["supercritical_branch"]["escape_step"]
            == 2
        ),
    }

    return {
        "trial_id": TRIAL_ID,
        "row": "BOT1",
        "horizon": horizon,
        "deterministic": True,
        "never_certified_by_finite_logs": True,
        "eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "dynamics_entails_external_stance": False,
        "orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN",
        "regime_count": len(outcomes),
        "pre_registered_checks": checks,
        "all_checks_passed": all(checks.values()),
        "outcomes": outcomes,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run BOT1 BipolarOpenTower deterministic trial.")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "RESULTS.json",
        help="Path to write RESULTS.json (default: alongside run_trial.py).",
    )
    args = parser.parse_args(argv)
    payload = run_all()
    args.out.write_text(json.dumps(payload, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    return 0 if payload["all_checks_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
