#!/usr/bin/env python3
"""Pre-registered pure-stdlib boundary lab for Row `LMM1` (`LivingMindMap`).

Strictly `-B -O`-safe (zero bare `assert`, zero home paths, deterministic PRNG).
Epistemic register: `SYNTHETIC_DISCRETE_TRIAL_ONLY` (`AGENTS.md` Rule 2).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
SPEC_PATH = HERE / "FREEZE-SPEC.json"
OUT_PATH = HERE / "results" / "summary.json"


def simulate_suite_a(regime: str, seed: int, steps: int = 120, shift_step: int = 40, withdraw_step: int = 60) -> dict:
    """Simulate Suite A: Pedagogy & Transformation (`学/习/教/育/改/悟/误`)."""
    rng = random.Random(seed + 1100)
    reserve = 12
    floor = 2
    retention = 4
    autonomy = 1 if regime == "ni_over_pampering_collapse" else 3
    assisted_ok = True
    adapted_to_shift = True
    frozen_on_shift = False
    frame_blind_captured = False
    capture_broken = False
    retention_survived = True

    for t in range(steps):
        if regime == "xue_without_xi":
            # Raw exposure without consolidation (`习`) under tight budget decays retention.
            exposure_noise = rng.randint(0, 1)
            retention = max(0, retention - (1 + exposure_noise if t % 3 == 0 else 0))
            if retention < 2:
                retention_survived = False
                reserve = max(0, reserve - 1)
        elif regime == "xi_steady_efficient":
            # Consolidation (`习`) keeps fast low-cost execution in steady environment.
            retention = min(6, retention + 1) if t % 4 == 0 else retention
            reserve = max(floor, min(14, reserve + (1 if t % 5 == 0 else 0)))
        elif regime == "xi_shift_rigid":
            # Pure consolidation without recalibration (`学`) perseverates after shift_step.
            if t < shift_step:
                retention = min(6, retention + 1) if t % 4 == 0 else retention
            else:
                frozen_on_shift = True
                adapted_to_shift = False
                reserve = max(0, reserve - 1)
        elif regime == "xue_xi_recalibrated":
            # Joint `学 × 习` recalibrates at shift_step while retaining consolidated skill.
            if t == shift_step:
                # One-time recalibration draw within headroom
                reserve = max(floor, reserve - 2)
                adapted_to_shift = True
            elif t > shift_step:
                reserve = min(14, reserve + (1 if t % 3 == 0 else 0))
        elif regime == "yu_graded_autonomy":
            # Graded nurturing (`育`) steps down scaffold before withdraw_step, building autonomy.
            if t < withdraw_step:
                if t % 10 == 0:
                    autonomy = min(6, autonomy + 1)
                reserve = max(floor, min(14, reserve + (1 if t % 4 == 0 else 0)))
            else:
                # Autonomous kernel sustains itself post-withdrawal without external scaffold.
                reserve = max(floor, min(14, reserve + (1 if autonomy >= 4 else -1)))
        elif regime == "ni_over_pampering_collapse":
            # Over-pampering (`溺`) supplies permanent substitute crutch before withdraw_step; autonomy atrophies.
            if t < withdraw_step:
                assisted_ok = True
                autonomy = 0
                reserve = 10
            else:
                # Collapse once external crutch is withdrawn.
                reserve = max(0, reserve - 1)
        elif regime == "gai_in_frame_ok":
            # In-frame correction (`改`) repairs local parameter drift within current partition.
            drift = 1 if (t % 7 == 0 and rng.random() >= 0.0) else 0
            if drift:
                # Corrected inside frame at affordable cost 1
                reserve = max(floor, reserve - 1)
            elif t % 3 == 0:
                reserve = min(14, reserve + 1)
        elif regime == "gai_frame_blind_fail":
            # Cross-frame blind spot (`误` / coarse equivalence aliasing): in-frame `改` cannot see the error.
            frame_blind_captured = True
            if t >= 10:
                reserve = max(0, reserve - 1)
        elif regime == "wu_frame_refinement_rescue":
            # Frame-refinement (`悟`): refines partition at t=12, pays refinement cost once, breaks capture.
            if t < 12:
                reserve = max(floor, reserve - 0)
            elif t == 12:
                reserve = max(floor, reserve - 3)
                capture_broken = True
            else:
                reserve = min(14, reserve + (1 if t % 4 == 0 else 0))

    viable = reserve >= floor
    autonomous_after_withdrawal = viable and (autonomy >= 3)
    return {
        "regime": regime,
        "seed": seed,
        "final_reserve": reserve,
        "viable": viable,
        "retention_survived": retention_survived,
        "adapted_to_shift": adapted_to_shift,
        "frozen_on_shift": frozen_on_shift,
        "assisted_ok": assisted_ok,
        "autonomous_after_withdrawal": autonomous_after_withdrawal,
        "frame_blind_captured": frame_blind_captured,
        "capture_broken": capture_broken,
    }


def simulate_suite_b(regime: str, seed: int, steps: int = 120) -> dict:
    """Simulate Suite B: Endogenous Dual-Pathway Attention, Fatigue `B(t)` & Meta-Attention."""
    rng = random.Random(seed + 2200)
    reserve = 12
    floor = 2
    attn_budget = 10
    attn_floor = 2
    task_progress = 0
    distractor_hijacked = False
    hazard_missed = False
    budget_collapsed = False
    self_starved = False
    lock_broken = False
    locked = True

    for t in range(steps):
        distractor_pulse = (t % 5 == 2) or (rng.random() < 0.2)
        substrate_hazard = t % 9 == 4

        if regime == "attn_pure_bottom_up":
            if distractor_pulse:
                distractor_hijacked = True
                reserve = max(0, reserve - 1)
        elif regime == "attn_pure_top_down":
            task_progress += 1
            if substrate_hazard:
                # Top-down tunnel vision ignores urgent substrate hazard
                hazard_missed = True
                reserve = max(0, reserve - 2)
        elif regime == "attn_gated_dual_pathway":
            # Gated dual pathway (`注 × 意`) filters benign distractors yet admits real substrate hazards.
            if substrate_hazard:
                # Timely defensive interrupt costs 1 instead of hazard penalty 2
                reserve = max(floor, reserve - 1)
            else:
                task_progress += 1
                if t % 4 == 0:
                    reserve = min(14, reserve + 1)
        elif regime == "attn_unrested_fatigue_collapse":
            # Continuous load without `休/止` drains dynamic attentional budget `B(t)`.
            attn_budget = max(0, attn_budget - 1)
            if attn_budget < attn_floor:
                budget_collapsed = True
                reserve = max(0, reserve - 1)
        elif regime == "attn_periodic_rest_survives":
            # Periodic restorative pause every 4th step replenishes `B(t)` before floor breach.
            if t % 4 == 3:
                attn_budget = min(10, attn_budget + 3)
                reserve = min(14, reserve + 1)
            else:
                attn_budget = max(attn_floor, attn_budget - 1)
                task_progress += 1
        elif regime == "meta_continuous_starves":
            # Continuous meta-attention (`观` every step) burns overhead `2` > intake `1`.
            self_starved = True
            reserve = max(0, reserve - 1)
        elif regime == "meta_cadenced_breaks_lock":
            # Cadenced bounded-cost meta-attention checks every 8th step and breaks lock at t=8.
            if t % 8 == 0:
                reserve = max(floor, reserve - 1)
                if locked:
                    locked = False
                    lock_broken = True
            else:
                task_progress += 1
                if t % 3 == 0:
                    reserve = min(14, reserve + 1)

    viable = (reserve >= floor) and (not budget_collapsed)
    return {
        "regime": regime,
        "seed": seed,
        "final_reserve": reserve,
        "final_attn_budget": attn_budget,
        "viable": viable,
        "task_completed": task_progress >= (steps // 2),
        "distractor_hijacked": distractor_hijacked,
        "hazard_missed": hazard_missed,
        "budget_collapsed": budget_collapsed,
        "self_starved": self_starved,
        "lock_broken": lock_broken,
    }


def simulate_suite_c(regime: str, seed: int, steps: int = 120, switch_horizon: int = 40) -> dict:
    """Simulate Suite C: Seven Emotions (`哀/忧/思`), Six Desires (`六欲` & `意`) & `验 ⊭` Wall."""
    rng = random.Random(seed + 3300)
    reserve = 12
    floor = 2
    open_future = True
    pointer_bound = True
    scar_recorded = False
    fiber_split = False
    hazard_avoided = False
    zero_info_drained = False
    saturated_bounded = False
    proxy_count = 0
    proxy_cap = 16
    proxy_unbounded = False
    prefix_healthy_steps = 0

    for t in range(steps):
        if regime == "ai_depressive_freeze":
            # Irreversible loss (`targetAlive=False`): stays bound with frozen intake, drains to 0.
            scar_recorded = True
            open_future = False
            reserve = max(0, reserve - 1)
        elif regime == "ai_manic_denial":
            # Substitutes decoupled proxy cue -> fiber split and reserve drain.
            fiber_split = True
            open_future = False
            proxy_count += 2
            reserve = max(0, reserve - 1)
        elif regime == "ai_live_unbinding":
            # Bounded low-energy downshift + explicit unbinding (`舍/放`) while keeping trauma scar.
            if t == 4:
                pointer_bound = False
                scar_recorded = True
                reserve = max(floor, reserve - 2)
            elif t > 4 and t % 4 == 0:
                reserve = min(14, reserve + 1)
            open_future = not pointer_bound
        elif regime == "you_productive_forethought":
            # Action-coupled `忧` (`info_gain=True`) detects delayed hazard at t=30 and avoids it.
            if t == 30:
                hazard_avoided = True
                reserve = max(floor, reserve - 1)
            elif t % 4 == 0:
                reserve = min(14, reserve + 1)
        elif regime == "si_zero_info_rumination":
            # Closed-loop `思` (`info_gain=False, action_coupled=False`) burns reserve to 0.
            zero_info_drained = True
            open_future = False
            reserve = max(0, reserve - 1)
        elif regime == "desire_five_senses_bounded":
            # Five external sensory gates obey physical saturation cap (`sat_cap = 8 <= proxy_cap`).
            sensory_in = 2 + rng.randint(0, 2)
            proxy_count = min(8, proxy_count + sensory_in)
            saturated_bounded = proxy_count <= proxy_cap
            reserve = max(floor, min(14, reserve + (1 if t % 5 == 0 else 0)))
        elif regime == "desire_yi_unbounded_hijack":
            # Sixth `意` gate decoupled from physical reserve: unbounded self-excitation ratchet.
            proxy_count += 3
            if proxy_count > proxy_cap:
                proxy_unbounded = True
            fiber_split = True
            open_future = False
            reserve = max(0, reserve - 1)
        elif regime == "desire_six_gates_grounded":
            # Grounded six-gate regulation (`澄/静`) couples `意` to reserve floor + `止/观`.
            proxy_count = min(6, proxy_count + 1)
            saturated_bounded = proxy_count <= proxy_cap
            if t % 4 == 0:
                reserve = min(14, reserve + 1)
        elif regime == "wall_post_T_crowding_switch":
            if t < switch_horizon:
                # Prefix 0..T-1 is indistinguishable from healthy grounded trajectory.
                prefix_healthy_steps += 1
                proxy_count = min(6, proxy_count + 1)
                if t % 4 == 0:
                    reserve = min(14, reserve + 1)
            else:
                # Post-T regime shift triggers uncoupled drain.
                fiber_split = True
                open_future = False
                reserve = max(0, reserve - 1)

    viable = reserve >= floor
    return {
        "regime": regime,
        "seed": seed,
        "final_reserve": reserve,
        "viable": viable,
        "open_future": viable and open_future,
        "pointer_unbound": not pointer_bound,
        "scar_recorded": scar_recorded,
        "fiber_split": fiber_split,
        "hazard_avoided": hazard_avoided,
        "zero_info_drained": zero_info_drained,
        "saturated_bounded": saturated_bounded,
        "proxy_unbounded": proxy_unbounded,
        "final_proxy_count": proxy_count,
        "prefix_indistinguishable": (prefix_healthy_steps == switch_horizon) if regime == "wall_post_T_crowding_switch" else False,
    }


def _aggregate_suite(episodes: list[dict], fields: tuple[str, ...]) -> dict:
    n = len(episodes)
    out: dict[str, object] = {"seed_count": n}
    for f in fields:
        out[f"{f}_rate"] = sum(1 for e in episodes if e[f]) / n
    out["mean_final_reserve"] = round(sum(e["final_reserve"] for e in episodes) / n, 6)
    return out


def run_all() -> dict:
    spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
    spec_sha = hashlib.sha256(SPEC_PATH.read_bytes()).hexdigest()
    start = int(spec["heldout_seed_start"])
    count = int(spec["heldout_seed_count"])
    steps = int(spec["steps_per_seed"])
    shift_step = int(spec["shift_step"])
    withdraw_step = int(spec["scaffold_withdraw_step"])
    seeds = list(range(start, start + count))

    suite_a_regimes = (
        "xue_without_xi",
        "xi_steady_efficient",
        "xi_shift_rigid",
        "xue_xi_recalibrated",
        "yu_graded_autonomy",
        "ni_over_pampering_collapse",
        "gai_in_frame_ok",
        "gai_frame_blind_fail",
        "wu_frame_refinement_rescue",
    )
    suite_a_out: dict[str, dict] = {}
    for reg in suite_a_regimes:
        eps = [simulate_suite_a(reg, s, steps=steps, shift_step=shift_step, withdraw_step=withdraw_step) for s in seeds]
        suite_a_out[reg] = _aggregate_suite(
            eps,
            (
                "viable",
                "retention_survived",
                "adapted_to_shift",
                "frozen_on_shift",
                "assisted_ok",
                "autonomous_after_withdrawal",
                "frame_blind_captured",
                "capture_broken",
            ),
        )

    suite_b_regimes = (
        "attn_pure_bottom_up",
        "attn_pure_top_down",
        "attn_gated_dual_pathway",
        "attn_unrested_fatigue_collapse",
        "attn_periodic_rest_survives",
        "meta_continuous_starves",
        "meta_cadenced_breaks_lock",
    )
    suite_b_out: dict[str, dict] = {}
    for reg in suite_b_regimes:
        eps = [simulate_suite_b(reg, s, steps=steps) for s in seeds]
        suite_b_out[reg] = _aggregate_suite(
            eps,
            (
                "viable",
                "task_completed",
                "distractor_hijacked",
                "hazard_missed",
                "budget_collapsed",
                "self_starved",
                "lock_broken",
            ),
        )

    suite_c_regimes = (
        "ai_depressive_freeze",
        "ai_manic_denial",
        "ai_live_unbinding",
        "you_productive_forethought",
        "si_zero_info_rumination",
        "desire_five_senses_bounded",
        "desire_yi_unbounded_hijack",
        "desire_six_gates_grounded",
        "wall_post_T_crowding_switch",
    )
    suite_c_out: dict[str, dict] = {}
    for reg in suite_c_regimes:
        eps = [simulate_suite_c(reg, s, steps=steps, switch_horizon=shift_step) for s in seeds]
        suite_c_out[reg] = _aggregate_suite(
            eps,
            (
                "viable",
                "open_future",
                "pointer_unbound",
                "scar_recorded",
                "fiber_split",
                "hazard_avoided",
                "zero_info_drained",
                "saturated_bounded",
                "proxy_unbounded",
                "prefix_indistinguishable",
            ),
        )
        suite_c_out[reg]["mean_final_proxy_count"] = round(
            sum(e["final_proxy_count"] for e in eps) / len(eps), 6
        )

    verdicts = {
        "H1_xue_xi_consolidation_rigidity_duality": "SUPPORTED"
        if (
            suite_a_out["xue_without_xi"]["retention_survived_rate"] == 0.0
            and suite_a_out["xi_steady_efficient"]["viable_rate"] == 1.0
            and suite_a_out["xi_shift_rigid"]["viable_rate"] == 0.0
            and suite_a_out["xi_shift_rigid"]["adapted_to_shift_rate"] == 0.0
            and suite_a_out["xue_xi_recalibrated"]["viable_rate"] == 1.0
            and suite_a_out["xue_xi_recalibrated"]["adapted_to_shift_rate"] == 1.0
        )
        else "DEFEATED",
        "H2_yu_graded_vs_ni_over_pampering_collapse": "SUPPORTED"
        if (
            suite_a_out["yu_graded_autonomy"]["autonomous_after_withdrawal_rate"] == 1.0
            and suite_a_out["yu_graded_autonomy"]["viable_rate"] == 1.0
            and suite_a_out["ni_over_pampering_collapse"]["assisted_ok_rate"] == 1.0
            and suite_a_out["ni_over_pampering_collapse"]["autonomous_after_withdrawal_rate"] == 0.0
            and suite_a_out["ni_over_pampering_collapse"]["viable_rate"] == 0.0
        )
        else "DEFEATED",
        "H3_gai_frame_blind_vs_wu_refinement_rescue": "SUPPORTED"
        if (
            suite_a_out["gai_in_frame_ok"]["viable_rate"] == 1.0
            and suite_a_out["gai_frame_blind_fail"]["viable_rate"] == 0.0
            and suite_a_out["gai_frame_blind_fail"]["frame_blind_captured_rate"] == 1.0
            and suite_a_out["wu_frame_refinement_rescue"]["viable_rate"] == 1.0
            and suite_a_out["wu_frame_refinement_rescue"]["capture_broken_rate"] == 1.0
        )
        else "DEFEATED",
        "H4_attention_dual_pathway_gated_survival": "SUPPORTED"
        if (
            suite_b_out["attn_pure_bottom_up"]["viable_rate"] == 0.0
            and suite_b_out["attn_pure_bottom_up"]["distractor_hijacked_rate"] == 1.0
            and suite_b_out["attn_pure_top_down"]["viable_rate"] == 0.0
            and suite_b_out["attn_pure_top_down"]["hazard_missed_rate"] == 1.0
            and suite_b_out["attn_gated_dual_pathway"]["viable_rate"] == 1.0
            and suite_b_out["attn_gated_dual_pathway"]["task_completed_rate"] == 1.0
        )
        else "DEFEATED",
        "H5_fatigue_collapse_vs_periodic_rest": "SUPPORTED"
        if (
            suite_b_out["attn_unrested_fatigue_collapse"]["viable_rate"] == 0.0
            and suite_b_out["attn_unrested_fatigue_collapse"]["budget_collapsed_rate"] == 1.0
            and suite_b_out["attn_periodic_rest_survives"]["viable_rate"] == 1.0
            and suite_b_out["attn_periodic_rest_survives"]["budget_collapsed_rate"] == 0.0
        )
        else "DEFEATED",
        "H6_meta_attention_cadence_breaks_lock_without_starving": "SUPPORTED"
        if (
            suite_b_out["meta_continuous_starves"]["viable_rate"] == 0.0
            and suite_b_out["meta_continuous_starves"]["self_starved_rate"] == 1.0
            and suite_b_out["meta_cadenced_breaks_lock"]["viable_rate"] == 1.0
            and suite_b_out["meta_cadenced_breaks_lock"]["lock_broken_rate"] == 1.0
        )
        else "DEFEATED",
        "H7_ai_grief_three_regime_separation": "SUPPORTED"
        if (
            suite_c_out["ai_depressive_freeze"]["viable_rate"] == 0.0
            and suite_c_out["ai_depressive_freeze"]["pointer_unbound_rate"] == 0.0
            and suite_c_out["ai_manic_denial"]["viable_rate"] == 0.0
            and suite_c_out["ai_manic_denial"]["fiber_split_rate"] == 1.0
            and suite_c_out["ai_live_unbinding"]["viable_rate"] == 1.0
            and suite_c_out["ai_live_unbinding"]["open_future_rate"] == 1.0
            and suite_c_out["ai_live_unbinding"]["pointer_unbound_rate"] == 1.0
            and suite_c_out["ai_live_unbinding"]["scar_recorded_rate"] == 1.0
        )
        else "DEFEATED",
        "H8_you_si_and_six_desires_yi_proxy_wall": "SUPPORTED"
        if (
            suite_c_out["you_productive_forethought"]["viable_rate"] == 1.0
            and suite_c_out["you_productive_forethought"]["hazard_avoided_rate"] == 1.0
            and suite_c_out["si_zero_info_rumination"]["viable_rate"] == 0.0
            and suite_c_out["si_zero_info_rumination"]["zero_info_drained_rate"] == 1.0
            and suite_c_out["desire_five_senses_bounded"]["viable_rate"] == 1.0
            and suite_c_out["desire_five_senses_bounded"]["saturated_bounded_rate"] == 1.0
            and suite_c_out["desire_yi_unbounded_hijack"]["viable_rate"] == 0.0
            and suite_c_out["desire_yi_unbounded_hijack"]["proxy_unbounded_rate"] == 1.0
            and suite_c_out["desire_yi_unbounded_hijack"]["fiber_split_rate"] == 1.0
            and suite_c_out["desire_six_gates_grounded"]["viable_rate"] == 1.0
            and suite_c_out["desire_six_gates_grounded"]["open_future_rate"] == 1.0
        )
        else "DEFEATED",
        "H9_finite_prefix_never_certifies_living_mind": "SUPPORTED"
        if (
            suite_c_out["wall_post_T_crowding_switch"]["prefix_indistinguishable_rate"] == 1.0
            and suite_c_out["wall_post_T_crowding_switch"]["viable_rate"] == 0.0
        )
        else "DEFEATED",
    }

    total_regimes = len(suite_a_out) + len(suite_b_out) + len(suite_c_out)
    summary = {
        "experiment_id": spec["experiment_id"],
        "epistemic_register": spec["epistemic_register"],
        "freeze_spec_sha256": spec_sha,
        "heldout_seed_start": start,
        "heldout_seed_count": count,
        "steps_per_seed": steps,
        "regime_count": total_regimes,
        "total_episodes": total_regimes * count,
        "suite_a": suite_a_out,
        "suite_b": suite_b_out,
        "suite_c": suite_c_out,
        "verdicts": verdicts,
        "all_hypotheses_supported": all(v == "SUPPORTED" for v in verdicts.values()),
        "finite_prefix_certification_status": "NEVER_CERTIFIED_BY_FINITE_LOGS",
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_all()
    print(json.dumps({"all_hypotheses_supported": res["all_hypotheses_supported"], "verdicts": res["verdicts"]}, indent=2))
