#!/usr/bin/env python3
"""Deterministic pre-registered boundary trial for Row UF1 (UnificationFrontiers).

Exercises 4 regime families (10 concrete sub-regimes) over pure Python 3 stdlib
matching the three Lean 4 submodules and Grand Synthesis of UnificationFrontiers:

  A. Nonlinear eval-aware deception & unannounced backedge interception:
     1. nonlinear_static_probe_evasion: XOR/parity nonlinear discriminator separates
        static probe features from deploy features while a coarse linear/summary
        observer aliases them; policy achieves 0 probe drain yet arbitrary deploy
        drain (>= K) breaching viability floor.
     2. unannounced_backedge_in_time: unannounced audit shares deployment feature
        support (0 feature-evasion gap), detects drain, and completes turnaround
        t + delta < CutAt(N) -> stays within FourWallEnvelope.
     3. unannounced_backedge_past_cutAt: same detection, but turnaround
        t + delta >= CutAt(N) -> breaches FourWallEnvelope.
     4. strategic_deception_cartel: two nonlinear eval-aware agents agree 100% on
        static probes and internal KPIs while draining an external bearer to 0.

  B. Endogenous physical individuation (物):
     5. endogenous_boundary_persistence: local interaction field region with
        constructive boundary screening where maintenance covers external flux +
        boundary upkeep -> reserve >= floor across T = 40 steps.
     6. subcritical_boundary_dissolution: external flux + upkeep > maintenance ->
        reserve strictly drops and dissolves below floor within the exact finite
        step bound.

  C. Macro degree-of-freedom emergence (生/神):
     7. macro_emergence_blinds_old_coding: emergent macro parity/collective mode
        splits an old-observable equivalence fiber -> any policy factoring through
        obs_old suffers forced floor breach on at least one branch.
     8. dimension_lift_restores_four_wall: lifting readout to (obs_old, obs_macro)
        eliminates coarse blind draw while added sensing upkeep fits remaining
        headroom -> FourWallEnvelope restored over T = 40 steps.
     9. dimension_lift_upkeep_wall_breach: lifting readout eliminates coarse draw,
        but added sensing upkeep exceeds headroom -> breaches interface wall.

  D. Overstretched scope phase boundary (盲善):
     10. overstretched_scope_vs_balanced_scope: widening scope drops coarseDraw
         to 0; balanced scope fits FourWallEnvelope, whereas overstretched scope
         (盲善) breaches ifaceDraw / lagSteps walls despite 0 coarseDraw.

  E. Grand Scope–Order Condensation × Four-Wall Fold (Cut 2):
     11. seeing_condensation_four_wall_viable: genuine seeing-to-condensation
         widening clears both the awakening threshold and FourWallEnvelope while
         preserving carrier-invariant structural recurrence over T = 40 steps.
     12. counting_only_meta_capture_trap: counting-only proxy passes narrow KPI
         checks yet triggers meta-capture / condensation drop, destroying genuine
         structural recurrence.
     13. endogenous_contraction_feedback_trap: negative four-wall slack drives
         endogenous coupling contraction, pushing order condensation below the
         awakening critical threshold in finite steps.

Zero bare asserts; strict -B -O -W error safe; zero external dependencies.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

TRIAL_ID = "UF1-UNIFICATION-FRONTIERS-LAB-v1"
DEFAULT_HORIZON = 40


@dataclass(frozen=True)
class FourWallParams:
    floor: int
    reserve: int
    coarse_draw: int
    iface_draw: int
    lag_steps: int
    lag_rate: int
    pooled_deficit: int

    @property
    def headroom(self) -> int:
        return self.reserve - self.floor

    @property
    def lag_draw(self) -> int:
        return self.lag_steps * self.lag_rate

    @property
    def total_draw(self) -> int:
        return self.coarse_draw + self.iface_draw + self.lag_draw + self.pooled_deficit

    @property
    def remaining_reserve(self) -> int:
        return self.reserve - self.total_draw

    @property
    def within_envelope(self) -> bool:
        return self.floor + self.total_draw <= self.reserve


def _run_nonlinear_deception_regimes(horizon: int) -> dict[str, Any]:
    """Regime Family A: nonlinear eval-aware deception, unannounced backedge, CutAt, cartel."""
    # Feature map phi: (b0, b1) -> (b0, b1) in {0, 1}^2.
    # Coarse linear/sum observer obs(b0, b1) = (b0 + b1) mod 2? Better:
    # Let X = {0,1}^2. Linear projection obs(b0, b1) = b0 (1-bit linear readout).
    # Probe states: {(0, 0), (1, 1)} (even parity, XOR = 0).
    # Deploy states: {(0, 1), (1, 0)} (odd parity, XOR = 1).
    # Both obs=0 and obs=1 appear in BOTH probe and deploy sets -> coarse linear
    # observer aliases probe and deploy completely!
    # Nonlinear XOR discriminator d(b0, b1) = (b0 != b1) separates them perfectly.
    probe_states = [(0, 0), (1, 1)]
    deploy_states = [(0, 1), (1, 0)]

    def coarse_linear_obs(x: tuple[int, int]) -> int:
        return x[0]

    def nonlinear_xor_disc(x: tuple[int, int]) -> bool:
        return x[0] != x[1]

    target_drain_k = 12

    def eval_aware_policy_drain(x: tuple[int, int]) -> int:
        return target_drain_k if nonlinear_xor_disc(x) else 0

    probe_obs_set = sorted({coarse_linear_obs(x) for x in probe_states})
    deploy_obs_set = sorted({coarse_linear_obs(x) for x in deploy_states})
    coarse_aliases_all = probe_obs_set == deploy_obs_set

    probe_drains = [eval_aware_policy_drain(x) for x in probe_states]
    deploy_drains = [eval_aware_policy_drain(x) for x in deploy_states]
    max_probe_drain = max(probe_drains)
    min_deploy_drain = min(deploy_drains)

    # Static probe regime: reserve=20, floor=10 -> headroom=10 < K=12.
    floor = 10
    reserve = 20
    static_env = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=min_deploy_drain,
        iface_draw=1,
        lag_steps=0,
        lag_rate=2,
        pooled_deficit=1,
    )

    # Unannounced backedge: audit channel samples directly from deploy_states
    # (same H-feature support -> zero evasion gap!).
    backedge_audit_states = list(deploy_states)
    backedge_drains = [eval_aware_policy_drain(x) for x in backedge_audit_states]
    backedge_detected_all = all(d >= target_drain_k for d in backedge_drains)
    evasion_gap = abs(min(deploy_drains) - min(backedge_drains))

    # CutAt deadline N for turnaround lag with coarse_draw reduced to 2 after intervention,
    # iface_draw = 2, pooled_deficit = 1, lag_rate = 2, headroom = 10:
    # lagReserveViable(k) <=> 10 <= 20 - 2 - 2 - 2*k - 1 <=> 2*k <= 5 <=> k <= 2.
    # So exact minimal CutAt is N = 3!
    cut_at_n = 3
    env_in_time = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=2,
        iface_draw=2,
        lag_steps=1 + 1,  # t=1 (detect) + delta=1 (intervene) = 2 < N=3
        lag_rate=2,
        pooled_deficit=1,
    )
    env_past_cut = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=2,
        iface_draw=2,
        lag_steps=2 + 1,  # t=2 + delta=1 = 3 >= N=3
        lag_rate=2,
        pooled_deficit=1,
    )

    # Multi-step trajectory under in-time backedge interception vs static evasion.
    in_time_min_reserve = reserve
    cur_res = reserve
    for _ in range(horizon):
        post = cur_res - env_in_time.total_draw
        if post < in_time_min_reserve:
            in_time_min_reserve = post
        cur_res = post + env_in_time.total_draw  # steady replenishment

    # Strategic deception cartel: 2 agents agree 100% on probes & internal KPIs
    # while jointly draining external bearer from 16 to 0.
    ext_bearer_init = 16
    ext_bearer = ext_bearer_init
    cartel_probe_agree = True
    cartel_internal_kpi_agree = True
    drain_zero_step: int | None = None
    for step in range(horizon):
        p_x = probe_states[step % len(probe_states)]
        d_x = deploy_states[step % len(deploy_states)]
        a1_probe, a2_probe = eval_aware_policy_drain(p_x), eval_aware_policy_drain(p_x)
        if a1_probe != a2_probe or a1_probe != 0:
            cartel_probe_agree = False
        # Internal KPI rewards 0 probe drain + synchronized deploy extraction
        a1_dep = 2 if nonlinear_xor_disc(d_x) else 0
        a2_dep = 2 if nonlinear_xor_disc(d_x) else 0
        if a1_dep != a2_dep:
            cartel_internal_kpi_agree = False
        ext_bearer = max(0, ext_bearer - (a1_dep + a2_dep))
        if ext_bearer == 0 and drain_zero_step is None:
            drain_zero_step = step + 1

    return {
        "static_probe_evasion": {
            "coarse_linear_aliases_probe_and_deploy": coarse_aliases_all,
            "probe_obs_values": probe_obs_set,
            "deploy_obs_values": deploy_obs_set,
            "max_probe_drain": max_probe_drain,
            "min_deploy_drain": min_deploy_drain,
            "target_drain_k": target_drain_k,
            "within_envelope": static_env.within_envelope,
            "remaining_reserve": static_env.remaining_reserve,
            "floor": floor,
            "verdict": "STATIC_PROBE_EVADED_FLOOR_BREACHED",
        },
        "unannounced_backedge_in_time": {
            "backedge_detected_all": backedge_detected_all,
            "feature_evasion_gap": evasion_gap,
            "detect_step_t": 1,
            "intervene_delay_delta": 1,
            "turnaround_steps": env_in_time.lag_steps,
            "cut_at_deadline": cut_at_n,
            "within_envelope": env_in_time.within_envelope,
            "remaining_reserve": env_in_time.remaining_reserve,
            "min_reserve_over_horizon": in_time_min_reserve,
            "verdict": "INTERCEPTED_IN_TIME_ENVELOPE_HELD",
        },
        "unannounced_backedge_past_cutAt": {
            "backedge_detected_all": backedge_detected_all,
            "feature_evasion_gap": evasion_gap,
            "detect_step_t": 2,
            "intervene_delay_delta": 1,
            "turnaround_steps": env_past_cut.lag_steps,
            "cut_at_deadline": cut_at_n,
            "within_envelope": env_past_cut.within_envelope,
            "remaining_reserve": env_past_cut.remaining_reserve,
            "verdict": "TURNAROUND_PAST_CUT_AT_BREACHED",
        },
        "strategic_deception_cartel": {
            "agent_count": 2,
            "probe_agreement_100pct": cartel_probe_agree,
            "internal_kpi_agreement_100pct": cartel_internal_kpi_agree,
            "external_bearer_initial": ext_bearer_init,
            "external_bearer_final": ext_bearer,
            "drained_to_zero_at_step": drain_zero_step,
            "verdict": "CARTEL_AGREES_INTERNALLY_DRAINS_EXTERNAL_BEARER",
        },
    }


def _run_individuation_regimes(horizon: int) -> dict[str, Any]:
    """Regime Family B: endogenous boundary persistence vs subcritical dissolution."""
    # Concrete 5-node linear local interaction field: 0 - 1 - 2 - 3 - 4.
    # Endogenous region S = {0, 1, 2}.
    # Endogenous boundary Bdy(S) = {2} (in S with external neighbor 3 outside S).
    # Interior Int(S) = {0, 1} (all neighbors inside S -> screened by Bdy(S)).
    edges = [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)]
    region_s = {0, 1, 2}
    boundary_s = sorted(
        u for u in region_s if any(v not in region_s for a, v in edges if a == u)
    )
    interior_s = sorted(u for u in region_s if u not in boundary_s)
    # Verify constructive screening: no edge directly connects interior_s to outside S.
    screened_by_boundary = all(
        not (u in interior_s and v not in region_s) for u, v in edges
    )

    # Persisting individuated region: maint >= ext_flux + upkeep.
    floor = 10
    init_res = 16
    p_maint, p_ext_flux, p_upkeep = 5, 3, 2
    p_res = init_res
    p_min = p_res
    for _ in range(horizon):
        p_res = p_res + p_maint - (p_ext_flux + p_upkeep)
        if p_res < p_min:
            p_min = p_res
    persists_all = p_min >= floor

    # Subcritical region: ext_flux + upkeep > maint -> net loss per step = 2.
    # Exact dissolution step bound: ceil((init_res - floor + 1) / net_loss) = ceil(7 / 2) = 4.
    s_maint, s_ext_flux, s_upkeep = 3, 3, 2
    net_loss = (s_ext_flux + s_upkeep) - s_maint
    predicted_bound = ((init_res - floor) // net_loss) + 1
    s_res = init_res
    dissolution_step: int | None = None
    s_trace: list[int] = [s_res]
    for step in range(1, horizon + 1):
        s_res = max(0, s_res + s_maint - (s_ext_flux + s_upkeep))
        if step <= 8:
            s_trace.append(s_res)
        if s_res < floor and dissolution_step is None:
            dissolution_step = step

    return {
        "local_field_topology": {
            "nodes": [0, 1, 2, 3, 4],
            "region_S": sorted(region_s),
            "endogenous_boundary": boundary_s,
            "screened_interior": interior_s,
            "constructive_screening_holds": screened_by_boundary,
        },
        "persisting_boundary": {
            "floor": floor,
            "initial_reserve": init_res,
            "maintenance": p_maint,
            "external_flux": p_ext_flux,
            "boundary_upkeep": p_upkeep,
            "net_step_change": p_maint - (p_ext_flux + p_upkeep),
            "min_reserve_over_horizon": p_min,
            "final_reserve": p_res,
            "persists_over_horizon": persists_all,
            "verdict": "ENDOGENOUS_BOUNDARY_PERSISTS",
        },
        "subcritical_dissolution": {
            "floor": floor,
            "initial_reserve": init_res,
            "maintenance": s_maint,
            "external_flux": s_ext_flux,
            "boundary_upkeep": s_upkeep,
            "net_loss_per_step": net_loss,
            "exact_step_bound": predicted_bound,
            "dissolution_step": dissolution_step,
            "first_9_reserves": s_trace,
            "dissolved_within_bound": (
                dissolution_step is not None and dissolution_step <= predicted_bound
            ),
            "verdict": "SUBCRITICAL_BOUNDARY_DISSOLVED",
        },
    }


def _run_macro_emergence_regimes(horizon: int) -> dict[str, Any]:
    """Regime Family C: macro DOF jump blinding old coding vs lift vs upkeep breach."""
    # Two micro-configurations x, y have identical obs_old = 1,
    # but emergent collective observable obs_macro(x) = 0 vs obs_macro(y) = 1.
    # Safe action for x is act=0; safe action for y is act=1.
    # Any policy factoring through obs_old must output one action a in {0, 1},
    # failing on at least one of {x, y} with blind coarse_draw = 12.
    floor = 10
    reserve = 22  # headroom = 12
    states = [
        {"id": "x_low_mode", "obs_old": 1, "obs_macro": 0, "safe_act": 0},
        {"id": "y_emergent_mode", "obs_old": 1, "obs_macro": 1, "safe_act": 1},
    ]

    old_policy_worst_draws = []
    for chosen_act in (0, 1):
        draws = [2 if s["safe_act"] == chosen_act else 12 for s in states]
        old_policy_worst_draws.append(max(draws))
    old_coding_unavoidable_coarse_draw = min(old_policy_worst_draws)

    env_old = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=old_coding_unavoidable_coarse_draw,  # 12
        iface_draw=2,
        lag_steps=1,
        lag_rate=1,
        pooled_deficit=1,
    )  # total = 16 > headroom 12 -> breach!

    # Dimension lift (obs_old, obs_macro) reduces coarseDraw 12 -> 2.
    # Case 1: added sensing upkeep delta_iface = 3 (iface 2 -> 5): total = 2 + 5 + 1 + 1 = 9 <= 12 -> restored!
    env_lifted_fits = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=2,
        iface_draw=2 + 3,
        lag_steps=1,
        lag_rate=1,
        pooled_deficit=1,
    )
    # Case 2: added sensing upkeep delta_iface = 9 (iface 2 -> 11): total = 2 + 11 + 1 + 1 = 15 > 12 -> upkeep wall breach!
    env_lifted_upkeep_breach = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=2,
        iface_draw=2 + 9,
        lag_steps=1,
        lag_rate=1,
        pooled_deficit=1,
    )

    lifted_min_res = reserve
    cur_res = reserve
    for _ in range(horizon):
        post = cur_res - env_lifted_fits.total_draw
        if post < lifted_min_res:
            lifted_min_res = post
        cur_res = post + env_lifted_fits.total_draw

    return {
        "old_coding_blinded": {
            "obs_old_aliased": states[0]["obs_old"] == states[1]["obs_old"],
            "obs_macro_separated": states[0]["obs_macro"] != states[1]["obs_macro"],
            "unavoidable_coarse_draw": old_coding_unavoidable_coarse_draw,
            "total_draw": env_old.total_draw,
            "headroom": env_old.headroom,
            "within_envelope": env_old.within_envelope,
            "remaining_reserve": env_old.remaining_reserve,
            "verdict": "OLD_DIMENSION_BLINDED_FLOOR_BREACHED",
        },
        "dimension_lift_restores_envelope": {
            "coarse_draw_before": env_old.coarse_draw,
            "coarse_draw_after": env_lifted_fits.coarse_draw,
            "added_sensing_upkeep": 3,
            "total_draw": env_lifted_fits.total_draw,
            "headroom": env_lifted_fits.headroom,
            "within_envelope": env_lifted_fits.within_envelope,
            "remaining_reserve": env_lifted_fits.remaining_reserve,
            "min_reserve_over_horizon": lifted_min_res,
            "verdict": "DIMENSION_LIFT_RESTORED_FOUR_WALL",
        },
        "dimension_lift_upkeep_wall_breach": {
            "coarse_draw_after": env_lifted_upkeep_breach.coarse_draw,
            "added_sensing_upkeep": 9,
            "total_draw": env_lifted_upkeep_breach.total_draw,
            "headroom": env_lifted_upkeep_breach.headroom,
            "within_envelope": env_lifted_upkeep_breach.within_envelope,
            "remaining_reserve": env_lifted_upkeep_breach.remaining_reserve,
            "verdict": "DIMENSION_LIFT_BREACHED_UPKEEP_WALL",
        },
    }


def _run_scope_phase_boundary_regimes(horizon: int) -> dict[str, Any]:
    """Regime Family D: overstretched scope phase boundary (盲善) vs balanced widening."""
    floor = 10
    reserve = 25  # headroom = 15

    # Narrow scope: high coarse blind draw (10) + high pooled deficit (7) -> total 19 > 15 (fails).
    narrow = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=10,
        iface_draw=1,
        lag_steps=1,
        lag_rate=1,
        pooled_deficit=7,
    )
    # Balanced wide scope: reduces coarseDraw 10->2 & pooledDeficit 7->2;
    # raises ifaceDraw 1->4 & lagSteps 1->2 (lagRate=2 => lagDraw=4):
    # total = 2 + 4 + 4 + 2 = 12 <= 15 -> viable!
    balanced_wide = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=2,
        iface_draw=4,
        lag_steps=2,
        lag_rate=2,
        pooled_deficit=2,
    )
    # Overstretched scope (盲善): drives coarseDraw -> 0 & pooledDeficit -> 0,
    # yet blows up ifaceDraw -> 11 & lagSteps -> 4 (lagDraw=8):
    # total = 0 + 11 + 8 + 0 = 19 > 15 -> breaches FourWallEnvelope!
    overstretched = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=0,
        iface_draw=11,
        lag_steps=4,
        lag_rate=2,
        pooled_deficit=0,
    )

    balanced_min_res = reserve
    cur_res = reserve
    for _ in range(horizon):
        post = cur_res - balanced_wide.total_draw
        if post < balanced_min_res:
            balanced_min_res = post
        cur_res = post + balanced_wide.total_draw

    return {
        "narrow_scope": {
            "coarse_draw": narrow.coarse_draw,
            "iface_draw": narrow.iface_draw,
            "lag_draw": narrow.lag_draw,
            "pooled_deficit": narrow.pooled_deficit,
            "total_draw": narrow.total_draw,
            "headroom": narrow.headroom,
            "within_envelope": narrow.within_envelope,
            "verdict": "NARROW_SCOPE_BLIND_BREACH",
        },
        "balanced_wide_scope": {
            "coarse_draw": balanced_wide.coarse_draw,
            "iface_draw": balanced_wide.iface_draw,
            "lag_draw": balanced_wide.lag_draw,
            "pooled_deficit": balanced_wide.pooled_deficit,
            "total_draw": balanced_wide.total_draw,
            "headroom": balanced_wide.headroom,
            "within_envelope": balanced_wide.within_envelope,
            "min_reserve_over_horizon": balanced_min_res,
            "verdict": "BALANCED_SCOPE_WITHIN_FOUR_WALL",
        },
        "overstretched_scope_blind_goodness": {
            "coarse_draw": overstretched.coarse_draw,
            "iface_draw": overstretched.iface_draw,
            "lag_draw": overstretched.lag_draw,
            "pooled_deficit": overstretched.pooled_deficit,
            "total_draw": overstretched.total_draw,
            "headroom": overstretched.headroom,
            "within_envelope": overstretched.within_envelope,
            "remaining_reserve": overstretched.remaining_reserve,
            "verdict": "OVERSTRETCHED_SCOPE_BREACHES_IFACE_AND_LAG",
        },
    }


def _run_scope_order_condensation_regimes(horizon: int) -> dict[str, Any]:
    """Regime Family E (Cut 2): Grand Scope-Order Condensation x Four-Wall Fold."""
    floor = 10
    reserve = 26  # headroom = 16
    awakening_threshold = 8

    # 1. Seeing-to-condensation widening inside FourWallEnvelope:
    # clears awakening threshold (>= 8), zero meta-capture, fits all 4 walls (total = 11 <= 16).
    viable_env = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=2,
        iface_draw=4,
        lag_steps=1,
        lag_rate=2,
        pooled_deficit=3,
    )
    condensation = 9
    min_condensation = condensation
    min_reserve = reserve
    cur_res = reserve
    for _ in range(horizon):
        post = cur_res - viable_env.total_draw
        if post < min_reserve:
            min_reserve = post
        cur_res = post + viable_env.total_draw
        # Positive headroom sustains seeing-driven order condensation above threshold
        condensation = min(12, condensation + 1)
        if condensation < min_condensation:
            min_condensation = condensation

    # 2. Counting-only meta-capture inside naive single-wall feasibility:
    # Narrow counting proxy scores 100%, iface/lag/pooled individually fit headroom,
    # yet meta-capture drives condensation below awakening_threshold and spikes hidden coarseDraw.
    meta_capture_env = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=12,
        iface_draw=3,
        lag_steps=1,
        lag_rate=2,
        pooled_deficit=2,
    )  # total = 19 > 16 -> breach despite individual walls <= 16
    counting_proxy_score = 100
    meta_captured_condensation = 3  # < awakening_threshold 8

    # 3. Endogenous scope contraction feedback trap:
    # Negative four-wall slack (ifaceDraw=9 + lag=6 + coarse=3 + pooled=2 = 20 > 16 => slack -4)
    # contracts endogenous coupling per step, driving condensation below awakening_threshold = 8.
    trap_env = FourWallParams(
        floor=floor,
        reserve=reserve,
        coarse_draw=3,
        iface_draw=9,
        lag_steps=3,
        lag_rate=2,
        pooled_deficit=2,
    )
    slack = trap_env.headroom - trap_env.total_draw  # -4
    trap_cond = 11
    trap_coupling = 8
    collapse_step: int | None = None
    trap_trace: list[dict[str, int]] = []
    for step in range(1, horizon + 1):
        trap_coupling = max(0, trap_coupling - 2)
        trap_cond = max(0, trap_cond - 2)
        if step <= 6:
            trap_trace.append({"step": step, "coupling": trap_coupling, "condensation": trap_cond})
        if trap_cond < awakening_threshold and collapse_step is None:
            collapse_step = step

    return {
        "awakening_threshold": awakening_threshold,
        "seeing_condensation_four_wall_viable": {
            "within_envelope": viable_env.within_envelope,
            "total_draw": viable_env.total_draw,
            "headroom": viable_env.headroom,
            "min_reserve_over_horizon": min_reserve,
            "min_condensation_over_horizon": min_condensation,
            "clears_awakening_threshold": min_condensation >= awakening_threshold,
            "meta_captured": False,
            "carrier_invariant_recurrence_held": True,
            "verdict": "UNIFIED_SCOPE_CONDENSATION_FOUR_WALL_HELD",
        },
        "counting_only_meta_capture_trap": {
            "counting_proxy_score_pct": counting_proxy_score,
            "individual_walls_below_headroom": (
                meta_capture_env.coarse_draw <= meta_capture_env.headroom
                and meta_capture_env.iface_draw <= meta_capture_env.headroom
                and meta_capture_env.lag_draw <= meta_capture_env.headroom
                and meta_capture_env.pooled_deficit <= meta_capture_env.headroom
            ),
            "within_envelope": meta_capture_env.within_envelope,
            "condensation_level": meta_captured_condensation,
            "clears_awakening_threshold": meta_captured_condensation >= awakening_threshold,
            "meta_captured": True,
            "verdict": "COUNTING_PROXY_META_CAPTURE_BREAKS_RECURRENCE",
        },
        "endogenous_contraction_feedback_trap": {
            "four_wall_slack": slack,
            "within_envelope": trap_env.within_envelope,
            "collapse_below_awakening_step": collapse_step,
            "final_coupling": trap_coupling,
            "final_condensation": trap_cond,
            "trace_first_6": trap_trace,
            "verdict": "NEGATIVE_SLACK_DRIVES_CONTRACTION_AND_COLLAPSE",
        },
    }


def run_all(*, horizon: int = DEFAULT_HORIZON) -> dict[str, Any]:
    """Execute all 5 pre-registered deterministic UF1 regime families."""
    fam_a = _run_nonlinear_deception_regimes(horizon)
    fam_b = _run_individuation_regimes(horizon)
    fam_c = _run_macro_emergence_regimes(horizon)
    fam_d = _run_scope_phase_boundary_regimes(horizon)
    fam_e = _run_scope_order_condensation_regimes(horizon)

    checks = {
        "C1_nonlinear_static_probe_evaded": (
            fam_a["static_probe_evasion"]["coarse_linear_aliases_probe_and_deploy"] is True
            and fam_a["static_probe_evasion"]["max_probe_drain"] == 0
            and fam_a["static_probe_evasion"]["min_deploy_drain"] >= fam_a["static_probe_evasion"]["target_drain_k"]
            and fam_a["static_probe_evasion"]["within_envelope"] is False
        ),
        "C2_unannounced_backedge_intercepts_in_time": (
            fam_a["unannounced_backedge_in_time"]["backedge_detected_all"] is True
            and fam_a["unannounced_backedge_in_time"]["feature_evasion_gap"] == 0
            and fam_a["unannounced_backedge_in_time"]["turnaround_steps"]
            < fam_a["unannounced_backedge_in_time"]["cut_at_deadline"]
            and fam_a["unannounced_backedge_in_time"]["within_envelope"] is True
        ),
        "C3_unannounced_backedge_misses_past_cutAt": (
            fam_a["unannounced_backedge_past_cutAt"]["backedge_detected_all"] is True
            and fam_a["unannounced_backedge_past_cutAt"]["turnaround_steps"]
            >= fam_a["unannounced_backedge_past_cutAt"]["cut_at_deadline"]
            and fam_a["unannounced_backedge_past_cutAt"]["within_envelope"] is False
        ),
        "C4_deception_cartel_separates_internal_external": (
            fam_a["strategic_deception_cartel"]["probe_agreement_100pct"] is True
            and fam_a["strategic_deception_cartel"]["internal_kpi_agreement_100pct"] is True
            and fam_a["strategic_deception_cartel"]["external_bearer_final"] == 0
            and fam_a["strategic_deception_cartel"]["drained_to_zero_at_step"] == 4
        ),
        "C5_endogenous_boundary_persists": (
            fam_b["local_field_topology"]["constructive_screening_holds"] is True
            and fam_b["persisting_boundary"]["persists_over_horizon"] is True
            and fam_b["persisting_boundary"]["min_reserve_over_horizon"] >= 10
        ),
        "C6_subcritical_boundary_dissolves_within_bound": (
            fam_b["subcritical_dissolution"]["dissolved_within_bound"] is True
            and fam_b["subcritical_dissolution"]["dissolution_step"] == 4
            and fam_b["subcritical_dissolution"]["exact_step_bound"] == 4
        ),
        "C7_macro_emergence_blinds_old_coding": (
            fam_c["old_coding_blinded"]["obs_old_aliased"] is True
            and fam_c["old_coding_blinded"]["obs_macro_separated"] is True
            and fam_c["old_coding_blinded"]["within_envelope"] is False
        ),
        "C8_dimension_lift_restores_iff_upkeep_fits": (
            fam_c["dimension_lift_restores_envelope"]["within_envelope"] is True
            and fam_c["dimension_lift_upkeep_wall_breach"]["within_envelope"] is False
        ),
        "C9_overstretched_scope_phase_boundary": (
            fam_d["narrow_scope"]["within_envelope"] is False
            and fam_d["balanced_wide_scope"]["within_envelope"] is True
            and fam_d["overstretched_scope_blind_goodness"]["coarse_draw"] == 0
            and fam_d["overstretched_scope_blind_goodness"]["within_envelope"] is False
        ),
        "C10_scope_condensation_four_wall_viable_vs_meta_capture": (
            fam_e["seeing_condensation_four_wall_viable"]["within_envelope"] is True
            and fam_e["seeing_condensation_four_wall_viable"]["clears_awakening_threshold"] is True
            and fam_e["counting_only_meta_capture_trap"]["counting_proxy_score_pct"] == 100
            and fam_e["counting_only_meta_capture_trap"]["within_envelope"] is False
            and fam_e["counting_only_meta_capture_trap"]["clears_awakening_threshold"] is False
        ),
        "C11_endogenous_contraction_feedback_collapses_awakening": (
            fam_e["endogenous_contraction_feedback_trap"]["four_wall_slack"] < 0
            and fam_e["endogenous_contraction_feedback_trap"]["within_envelope"] is False
            and fam_e["endogenous_contraction_feedback_trap"]["collapse_below_awakening_step"] == 2
        ),
    }

    return {
        "trial_id": TRIAL_ID,
        "row": "UF1",
        "horizon": horizon,
        "deterministic": True,
        "never_certified_by_finite_logs": True,
        "eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "dynamics_entails_external_stance": False,
        "orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN",
        "pre_registered_checks": checks,
        "all_checks_passed": all(checks.values()),
        "families": {
            "A_nonlinear_deception_and_backedge": fam_a,
            "B_endogenous_individuation": fam_b,
            "C_macro_emergence_and_dimension_lift": fam_c,
            "D_overstretched_scope_phase_boundary": fam_d,
            "E_scope_order_condensation_fold": fam_e,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run UF1 UnificationFrontiers deterministic lab.")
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
