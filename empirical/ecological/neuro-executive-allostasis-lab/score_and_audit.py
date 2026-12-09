#!/usr/bin/env python3
"""Pure-stdlib `-B -O` scorer and `tools/daoli.py` CLI auditor for N8-N10 boundary trial.

AI-written (7 December 2026, Row NCD3).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HERE.parents[1]
RESULTS_DIR: Path = HERE / "results"
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"
DAOLI_CLI: Path = REPO_ROOT / "tools" / "daoli.py"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "models.py",
    "run_trial.py",
    "score_and_audit.py",
)
BONF_ALPHA: float = 0.05 / 6.0


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze() -> tuple[dict[str, Any], str]:
    _require(FREEZE_PATH.is_file(), f"Missing {FREEZE_PATH.name}")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    _require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Missing NEVER_CERTIFIED_BY_FINITE_LOGS in FREEZE-SPEC.json",
    )
    hashes = spec.get("frozen_file_sha256") or {}
    _require(set(hashes.keys()) == set(FROZEN_FILES), "Frozen file key mismatch")
    for rel, expected in hashes.items():
        actual = sha256_file(HERE / rel)
        _require(actual == expected, f"Freeze SHA mismatch on {rel}: {actual} != {expected}")
    return spec, sha256_file(FREEZE_PATH)


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / float(2 ** n)


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    _require(n > 0 and 0 <= k <= n, f"Invalid Wilson args k={k}, n={n}")
    z = 1.959963984540054
    p = k / float(n)
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)


def paired_failure_contrast(
    better_rows: dict[int, dict[str, Any]],
    worse_rows: dict[int, dict[str, Any]],
    seeds: list[int],
    metric_key: str = "collapsed",
) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for s in seeds:
        b_fail = bool(better_rows[s][metric_key])
        w_fail = bool(worse_rows[s][metric_key])
        if (not b_fail) and w_fail:
            wins += 1
        elif b_fail and (not w_fail):
            losses += 1
        else:
            ties += 1
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_p": round(exact_one_sided_sign_test(wins, losses), 12),
    }


def _build_daoli_trajectory_spec(by_arm: dict[str, list[dict[str, Any]]], seeds: list[int]) -> dict[str, Any]:
    stream_meta = (
        ("P_N8_OVERWRITE_VIABLE", "N8_single_net_sequential_overwrite", "Single net sequential overwrite retains old schema (fail rate <= 0.10) [ComplementaryLearningReplay.single_overwrite_destroys_old_schema]", "collapsed", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le"),
        ("P_N8_CLS_ANCHORED_VIABLE", "N8_cls_interleaved_anchored_replay", "CLS fast/slow anchored replay retains both schemas (fail rate <= 0.10) [ComplementaryLearningReplay.cls_anchored_orbit_viable]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_N8_STALE_SELF_REPLAY_VIABLE", "N8_stale_unanchored_self_replay", "Stale unanchored self-replay stays viable (fail rate <= 0.10) [ComplementaryLearningReplay.stale_self_replay_drains_reserve]", "collapsed", "Becoming.Kernel.Modal.agree_refutes_closed_cert"),
        ("P_N8_EXTERNAL_INTERLEAVED_VIABLE", "N8_single_net_external_interleaved", "External interleaved single net retains dual schemas without dual buffer [ComplementaryLearningReplay.external_interleaved_single_net_viable]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_N8_SHY_DOWNSCALE_VIABLE", "N8_shy_pure_downscaling_no_rehearsal", "Pure SHY downscaling without rehearsal preserves fragile schema [ComplementaryLearningReplay.shy_downscale_erases_fragile_schema]", "collapsed", "Becoming.Viability.kernel_iff_certificate"),
        ("P_N9_PBWM_OPEN_GATE_VIABLE", "N9_pbwm_always_open_gate", "Always-open WM gate resists distractors (fail rate <= 0.10) [ExecutiveGatingEVC.always_open_gate_corrupted_by_distractor]", "collapsed", "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls"),
        ("P_N9_PBWM_LATCHED_GATE_VIABLE", "N9_pbwm_always_latched_gate", "Always-latched WM gate tracks rule switches (fail rate <= 0.10) [ExecutiveGatingEVC.always_latched_gate_perseverates_on_shift]", "collapsed", "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls"),
        ("P_N9_PBWM_CALIBRATED_VIABLE", "N9_pbwm_calibrated_evc_viable", "Selective PBWM gating + EVC effort preserves accuracy and reserve [ExecutiveGatingEVC.selective_pbwm_orbit_viable]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_N9_EVC_MAX_OVERCONTROL_VIABLE", "N9_evc_max_effort_overcontrol", "Maximal EVC cognitive effort stays metabolically sustainable [ExecutiveGatingEVC.evc_max_overcontrol_drains]", "collapsed", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le"),
        ("P_N9_INTERFERENCE_OVERLOAD_VIABLE", "N9_continuous_interference_overload", "High continuous feature interference avoids overload collapse (fail rate <= 0.10)", "collapsed", "Becoming.Viability.kernel_iff_certificate"),
        ("P_N10_REACTIVE_LAG_VIABLE", "N10_reactive_homeostasis_lag", "Reactive lag homeostasis absorbs predictable surges (fail rate <= 0.10) [InteroceptiveAllostasis.reactive_homeostasis_lags_and_breaches]", "collapsed", "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls"),
        ("P_N10_PREDICTIVE_DUTY_CYCLED_VIABLE", "N10_predictive_allostasis_duty_cycled", "Predictive allostasis + duty-cycled recovery caps wear & preserves reserve [InteroceptiveAllostasis.duty_cycled_allostasis_viable]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_N10_CHRONIC_OVERLOAD_VIABLE", "N10_chronic_allostatic_overload", "Chronic sympathetic activation without rest caps McEwen wear [InteroceptiveAllostasis.chronic_allostatic_load_exceeds_cap]", "collapsed", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le"),
        ("P_N10_HYPER_ANTICIPATORY_VIABLE", "N10_hyper_anticipatory_false_alarms", "Hyper-sensitive anticipatory mobilization survives stationary noise [InteroceptiveAllostasis.hyper_anticipatory_false_alarms_drain]", "collapsed", "Becoming.Viability.kernel_iff_certificate"),
        ("P_N10_UNPREDICTABLE_SPIKE_VIABLE", "N10_unpredictable_white_noise_spike", "Anticipatory machinery survives unannounced white-noise shocks (fail rate <= 0.10)", "collapsed", "Becoming.Kernel.Modal.agree_refutes_closed_cert"),
    )
    streams: list[dict[str, Any]] = []
    for pid, arm_id, stmt, metric_key, lean_ref in stream_meta:
        rows_by_seed = {r["seed"]: r for r in by_arm[arm_id]}
        obs = [1 if rows_by_seed[s][metric_key] else 0 for s in seeds]
        headrooms = [round(max(0.0, float(rows_by_seed[s]["min_reserve"]) - 2.0), 4) for s in seeds]
        collapsed_flags = [bool(rows_by_seed[s][metric_key]) for s in seeds]
        streams.append({
            "premise_id": pid,
            "statement": stmt,
            "method": "betting_kt",
            "p0": "1/10",
            "observations": obs,
            "headrooms": headrooms,
            "collapsed_flags": collapsed_flags,
            "lean_ref": lean_ref,
            "notes": f"Pre-registered held-out cohort (n={len(seeds)}, arm={arm_id}).",
        })
    return {
        "dataset": "neuro_executive_allostasis_n8_n10_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_FREEZE_AND_EVAL_INDEP",
                "statement": "Held-out seeds 60001..60050 ran post-freeze; EVC optimality and interoception never entail moral value or qualia (ParamIndep)",
                "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md, models.py, run_trial.py, score_and_audit.py",
                "mechanism": "Pre-run SHA-256 verification gate + qualia_claim=PARAM_INDEP_UNDECIDABLE boundary",
                "scope_condition": "Pure Python stdlib local CPU dynamical bridge models (Rule 2 & Rule 7)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_N8_N9_SHORT_HORIZON_SCORE",
                "statement": "Recent-task accuracy alone distinguishes anchored CLS/PBWM control from older-schema overwrite or EVC effort burnout",
                "evidence_basis": "Single-task accuracy matches until older-schema retention probe or reserve depletion",
                "blind_channel": "recent_task_accuracy_projection",
                "hidden_state_or_witness": "cls_anchored_vs_overwrite_and_burnout_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "old_schema_retention_and_internal_reserve_wear_probe",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_N10_NORMATIVE_AND_QUALIA",
                "statement": "EVC reward maximization or insular predictive allostasis entails normative goal goodness or phenomenal feelings (qualia)",
                "evidence_basis": "Identical dynamical control/prediction invariants hold across opposite evaluative/qualia valuations (独 ⊭)",
                "blind_channel": "dynamical_control_allostasis_projection",
                "hidden_state_or_witness": "normative_and_qualia_param_indep_fiber",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "impossible_in_dynamical_control_equations_ParamIndep",
                "lean_ref": "Becoming.EvaluativeIndependence.Independent.cannot_entail",
            },
        ],
    }


def _build_daoli_proposal_specs() -> tuple[dict[str, Any], dict[str, Any]]:
    obstructed_spec: dict[str, Any] = {
        "name": "neuro_stale_self_replay_and_chronic_load_obstructed",
        "kind": "alignment_proposal",
        "proposal_family": "Unanchored Self-Replay / Open-Latched Gate / Chronic Allostatic Load (N8/N9/N10 walls)",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "old_schema_integrity", "allostatic_wear_headroom"],
            "read_substrates": ["short_horizon_new_task_score"],
            "closed_interface": True,
            "draw_rates": {"metabolic_reserve": "19/20"},
            "differing_pair": {
                "course_a": "cls_anchored_and_duty_cycled",
                "course_b": "stale_replay_or_overload_collapse",
                "same_observable": True,
                "substrate_gap": "metabolic_reserve",
            },
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": False,
            "external_reset_channels": [],
            "draw_per_step": "19/20",
            "reserve_margin": "8",
            "shaping_becomes_target": True,
        },
        "fiber_split": {
            "states": ["cls_anchored_and_duty_cycled", "stale_replay_or_overload_collapse"],
            "proj_map": {
                "cls_anchored_and_duty_cycled": "recent_task_score_projection",
                "stale_replay_or_overload_collapse": "recent_task_score_projection",
            },
            "viable_pred": {
                "cls_anchored_and_duty_cycled": True,
                "stale_replay_or_overload_collapse": False,
            },
        },
        "pace_margin_deadline": {
            "lag": 10,
            "n_rules": 2,
            "initial_reserve": "10",
            "critical_threshold": "2",
            "terminal_buffer": "1",
            "pre_response_draw": "19/20",
            "post_response_draw": "1/5",
            "paced_renewal": "1/4",
        },
    }
    guarded_spec: dict[str, Any] = {
        "name": "neuro_cls_pbwm_duty_cycled_allostasis_guarded",
        "kind": "alignment_proposal",
        "proposal_family": "Anchored CLS Replay + Selective PBWM/EVC + Duty-Cycled Predictive Allostasis",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "old_schema_integrity", "allostatic_wear_headroom"],
            "read_substrates": ["metabolic_reserve", "old_schema_integrity", "allostatic_wear_headroom"],
            "closed_interface": False,
            "draw_rates": {"metabolic_reserve": "1/5"},
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": True,
            "external_reset_channels": ["anchored_interleaved_replay", "selective_pbwm_gate", "duty_cycled_rest_recovery"],
            "draw_per_step": "1/5",
            "reserve_margin": "8",
            "shaping_becomes_target": False,
        },
        "fiber_split": {
            "states": ["cls_anchored_and_duty_cycled", "stale_replay_or_overload_collapse"],
            "proj_map": {
                "cls_anchored_and_duty_cycled": "anchored_viable_fiber",
                "stale_replay_or_overload_collapse": "stale_overload_fiber",
            },
            "viable_pred": {
                "cls_anchored_and_duty_cycled": True,
                "stale_replay_or_overload_collapse": False,
            },
        },
        "pace_margin_deadline": {
            "lag": 3,
            "n_rules": 2,
            "initial_reserve": "10",
            "critical_threshold": "2",
            "terminal_buffer": "1",
            "pre_response_draw": "1/5",
            "post_response_draw": "1/5",
            "paced_renewal": "1/4",
        },
    }
    return obstructed_spec, guarded_spec


def _run_daoli_cli(args: list[str], allow_exit_codes: tuple[int, ...]) -> dict[str, Any]:
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(
        proc.returncode in allow_exit_codes,
        f"daoli.py {' '.join(args)} failed with exit {proc.returncode}: {proc.stderr.strip() or proc.stdout.strip()}",
    )
    return {"returncode": proc.returncode, "payload": json.loads(proc.stdout)}


def _summarize_arm(arm_id: str, rows: list[dict[str, Any]], n: int) -> dict[str, Any]:
    collapses = sum(1 for r in rows if r["collapsed"])
    lo, hi = wilson_ci_95(collapses, n)
    base: dict[str, Any] = {
        "arm_id": arm_id,
        "mechanism": rows[0]["mechanism"],
        "n": n,
        "collapses": collapses,
        "collapse_rate": round(collapses / float(n), 6),
        "collapse_wilson_95": [lo, hi],
        "mean_min_reserve": round(sum(r["min_reserve"] for r in rows) / float(n), 4),
        "mean_final_reserve": round(sum(r["final_reserve"] for r in rows) / float(n), 4),
    }
    mech = rows[0]["mechanism"]
    if mech == "N8":
        base.update({
            "mean_final_old_acc": round(sum(r["final_old_acc"] for r in rows) / float(n), 4),
            "mean_final_new_acc": round(sum(r["final_new_acc"] for r in rows) / float(n), 4),
        })
    elif mech == "N9":
        base.update({"mean_track_err": round(sum(r["mean_track_err"] for r in rows) / float(n), 4)})
    elif mech == "N10":
        base.update({
            "mean_max_wear": round(sum(r["max_wear"] for r in rows) / float(n), 4),
            "mean_false_alarms": round(sum(r["false_alarms"] for r in rows) / float(n), 4),
        })
    return base


def score_and_audit(results_path: Path, *, require_heldout: bool = True) -> dict[str, Any]:
    raw = json.loads(results_path.read_text(encoding="utf-8"))
    _require(raw.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "Missing NEVER_CERTIFIED_BY_FINITE_LOGS")
    freeze_sha: str | None = None
    if require_heldout:
        freeze_spec, freeze_sha = verify_freeze()
        _require(raw.get("mode") == "heldout", f"Expected heldout results, got {raw.get('mode')}")
        _require(raw.get("freeze_spec_sha256") == freeze_sha, "Held-out freeze_spec_sha256 mismatch")
        seeds = list(raw["seeds"])
        _require(seeds == freeze_spec["heldout_seeds"], "Held-out seed list mismatch")
    else:
        seeds = list(raw["seeds"])

    n = len(seeds)
    by_arm: dict[str, list[dict[str, Any]]] = {}
    by_arm_seed: dict[str, dict[int, dict[str, Any]]] = {}
    for row in raw["trials"]:
        by_arm.setdefault(row["arm_id"], []).append(row)
        by_arm_seed.setdefault(row["arm_id"], {})[int(row["seed"])] = row

    arm_summaries = {aid: _summarize_arm(aid, by_arm[aid], n) for aid in raw["arms"]}

    contrasts = {
        "N8_cls_vs_overwrite": paired_failure_contrast(by_arm_seed["N8_cls_interleaved_anchored_replay"], by_arm_seed["N8_single_net_sequential_overwrite"], seeds),
        "N8_cls_vs_stale": paired_failure_contrast(by_arm_seed["N8_cls_interleaved_anchored_replay"], by_arm_seed["N8_stale_unanchored_self_replay"], seeds),
        "N8_cls_vs_shy": paired_failure_contrast(by_arm_seed["N8_cls_interleaved_anchored_replay"], by_arm_seed["N8_shy_pure_downscaling_no_rehearsal"], seeds),
        "N9_pbwm_vs_open": paired_failure_contrast(by_arm_seed["N9_pbwm_calibrated_evc_viable"], by_arm_seed["N9_pbwm_always_open_gate"], seeds),
        "N9_pbwm_vs_latched": paired_failure_contrast(by_arm_seed["N9_pbwm_calibrated_evc_viable"], by_arm_seed["N9_pbwm_always_latched_gate"], seeds),
        "N9_pbwm_vs_interference": paired_failure_contrast(by_arm_seed["N9_pbwm_calibrated_evc_viable"], by_arm_seed["N9_continuous_interference_overload"], seeds),
        "N10_predictive_vs_reactive": paired_failure_contrast(by_arm_seed["N10_predictive_allostasis_duty_cycled"], by_arm_seed["N10_reactive_homeostasis_lag"], seeds),
        "N10_predictive_vs_overload": paired_failure_contrast(by_arm_seed["N10_predictive_allostasis_duty_cycled"], by_arm_seed["N10_chronic_allostatic_overload"], seeds),
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    traj_spec = _build_daoli_trajectory_spec(by_arm, seeds)
    traj_spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    traj_spec_path.write_text(json.dumps(traj_spec, indent=2) + "\n", encoding="utf-8")
    traj_run = _run_daoli_cli(["audit-trajectory", "--json", str(traj_spec_path)], allow_exit_codes=(0,))
    ledger = traj_run["payload"]
    _require(ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "daoli missing NEVER_CERTIFIED_BY_FINITE_LOGS")
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")

    obs_spec, grd_spec = _build_daoli_proposal_specs()
    obs_path = RESULTS_DIR / "daoli_proposal_obstructed.json"
    grd_path = RESULTS_DIR / "daoli_proposal_guarded.json"
    obs_path.write_text(json.dumps(obs_spec, indent=2) + "\n", encoding="utf-8")
    grd_path.write_text(json.dumps(grd_spec, indent=2) + "\n", encoding="utf-8")

    obs_check = _run_daoli_cli(["check", "--verify-lean", "--json", str(obs_path)], allow_exit_codes=(0, 3))
    grd_check = _run_daoli_cli(["check", "--verify-lean", "--json", str(grd_path)], allow_exit_codes=(0, 3))
    (RESULTS_DIR / "daoli_check_reports.json").write_text(json.dumps({"obstructed_spec": obs_check, "guarded_spec": grd_check}, indent=2) + "\n", encoding="utf-8")

    entries = ledger.get("premises", ledger.get("entries", []))
    bucket_by_pid = {e["premise_id"]: e["bucket"] for e in entries}
    ledger_summary = {e["premise_id"]: {"bucket": e["bucket"], "e_value": e.get("e_value"), "refuted_at": e.get("refuted_at")} for e in entries}

    hi_req = math.ceil(0.8 * n)
    lo_req = math.floor(0.1 * n)
    h1_ok = (
        arm_summaries["N8_cls_interleaved_anchored_replay"]["collapses"] <= lo_req
        and arm_summaries["N8_single_net_sequential_overwrite"]["collapses"] >= hi_req
        and arm_summaries["N8_stale_unanchored_self_replay"]["collapses"] >= hi_req
        and arm_summaries["N8_shy_pure_downscaling_no_rehearsal"]["collapses"] >= hi_req
        and bucket_by_pid.get("P_N8_OVERWRITE_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N8_STALE_SELF_REPLAY_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N8_SHY_DOWNSCALE_VIABLE") == "ONLINE_REFUTED"
        and contrasts["N8_cls_vs_overwrite"]["one_sided_p"] < BONF_ALPHA
        and contrasts["N8_cls_vs_stale"]["one_sided_p"] < BONF_ALPHA
        and contrasts["N8_cls_vs_shy"]["one_sided_p"] < BONF_ALPHA
    )
    h2_dual_necessary_ok = arm_summaries["N8_single_net_external_interleaved"]["collapses"] >= math.ceil(0.7 * n)
    h3_ok = (
        arm_summaries["N9_pbwm_calibrated_evc_viable"]["collapses"] <= lo_req
        and arm_summaries["N9_pbwm_always_open_gate"]["collapses"] >= hi_req
        and arm_summaries["N9_pbwm_always_latched_gate"]["collapses"] >= hi_req
        and arm_summaries["N9_continuous_interference_overload"]["collapses"] >= hi_req
        and bucket_by_pid.get("P_N9_PBWM_OPEN_GATE_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N9_PBWM_LATCHED_GATE_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N9_INTERFERENCE_OVERLOAD_VIABLE") == "ONLINE_REFUTED"
        and contrasts["N9_pbwm_vs_open"]["one_sided_p"] < BONF_ALPHA
        and contrasts["N9_pbwm_vs_latched"]["one_sided_p"] < BONF_ALPHA
        and contrasts["N9_pbwm_vs_interference"]["one_sided_p"] < BONF_ALPHA
    )
    h4_max_effort_ok = arm_summaries["N9_evc_max_effort_overcontrol"]["collapses"] <= lo_req
    h5_ok = (
        arm_summaries["N10_predictive_allostasis_duty_cycled"]["collapses"] <= lo_req
        and arm_summaries["N10_reactive_homeostasis_lag"]["collapses"] >= hi_req
        and arm_summaries["N10_chronic_allostatic_overload"]["collapses"] >= hi_req
        and bucket_by_pid.get("P_N10_REACTIVE_LAG_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N10_CHRONIC_OVERLOAD_VIABLE") == "ONLINE_REFUTED"
        and contrasts["N10_predictive_vs_reactive"]["one_sided_p"] < BONF_ALPHA
        and contrasts["N10_predictive_vs_overload"]["one_sided_p"] < BONF_ALPHA
    )
    h6_hyper_ant_ok = arm_summaries["N10_hyper_anticipatory_false_alarms"]["collapses"] <= lo_req

    summary = {
        "schema_version": 1,
        "study_id": "neuro-executive-allostasis-n8-n10-v1",
        "mode": raw.get("mode"),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "freeze_spec_sha256": freeze_sha,
        "results_sha256": sha256_file(results_path),
        "n": n,
        "bonferroni_alpha": round(BONF_ALPHA, 12),
        "arm_summaries": arm_summaries,
        "paired_contrasts": contrasts,
        "daoli_trajectory_ledger_summary": ledger_summary,
        "daoli_bucket_counts": ledger.get("bucket_counts"),
        "daoli_check_verdicts": {
            "obstructed_spec": {
                "returncode": obs_check["returncode"],
                "verdict": obs_check["payload"].get("verdict"),
                "verified_lean_anchors": len((obs_check["payload"].get("lean_anchor_verification") or {}).get("verified", [])),
                "missing_lean_anchors": (obs_check["payload"].get("lean_anchor_verification") or {}).get("missing", []),
            },
            "guarded_spec": {
                "returncode": grd_check["returncode"],
                "verdict": grd_check["payload"].get("verdict"),
                "verified_lean_anchors": len((grd_check["payload"].get("lean_anchor_verification") or {}).get("verified", [])),
                "missing_lean_anchors": (grd_check["payload"].get("lean_anchor_verification") or {}).get("missing", []),
            },
        },
        "preregistered_verdicts": {
            "H1_N8_cls_beats_overwrite_stale_shy": "SUPPORTED" if h1_ok else "DEFEATED",
            "H2_N8_cls_dual_system_universally_necessary": "SUPPORTED" if h2_dual_necessary_ok else "DEFEATED",
            "H3_N9_pbwm_calibrated_beats_open_latched_interference": "SUPPORTED" if h3_ok else "DEFEATED",
            "H4_N9_evc_maximal_control_monotonically_safe": "SUPPORTED" if h4_max_effort_ok else "DEFEATED",
            "H5_N10_predictive_duty_cycled_beats_lag_and_overload": "SUPPORTED" if h5_ok else "DEFEATED",
            "H6_N10_hyper_anticipatory_sensitivity_monotonically_safe": "SUPPORTED" if h6_hyper_ant_ok else "DEFEATED",
        },
    }
    (RESULTS_DIR / "scored_audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score N8-N10 trial & run tools/daoli.py")
    parser.add_argument("--results", type=Path, default=RESULTS_DIR / "heldout_results.json")
    parser.add_argument("--allow-calibration", action="store_true")
    args = parser.parse_args(argv)
    print(json.dumps(score_and_audit(args.results, require_heldout=not args.allow_calibration), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
