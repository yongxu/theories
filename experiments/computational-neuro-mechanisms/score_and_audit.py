#!/usr/bin/env python3
"""Pure-stdlib `-B -O` scorer and `tools/daoli.py` CLI auditor for N1-N4 boundary trial.

AI-written (5 December 2026, Phase 3 Empirical Contact).
Requires ZERO third-party packages. Verifies `FREEZE-SPEC.json`, computes exact paired
one-sided binomial sign tests and Wilson 95% CIs, invokes `tools/daoli.py audit-trajectory --json`
and `tools/daoli.py check --verify-lean --json`, and writes machine-checked audit artifacts.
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
    "neuro_models.py",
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
    """Exact one-sided binomial p-value P(Bin(wins+losses, 0.5) >= wins)."""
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


def _build_daoli_trajectory_spec(
    by_arm: dict[str, list[dict[str, Any]]],
    seeds: list[int],
) -> dict[str, Any]:
    stream_meta = (
        (
            "P_N1_UNSTABILIZED_STDP_VIABILITY",
            "N1_unstabilized_stdp",
            "Unstabilized Hebbian/STDP keeps firing rate inside viable non-runaway band (fail rate <= 0.10)",
            "collapsed",
            "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le",
        ),
        (
            "P_N1_OVERDAMPED_SILENCE_VIABILITY",
            "N1_overdamped_silence",
            "Over-damped tonic inhibition preserves responsiveness and selectivity (fail rate <= 0.10)",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N1_DUAL_TIMESCALE_VIABILITY",
            "N1_dual_timescale_viable",
            "Dual-timescale STDP + slow multiplicative homeostasis preserves rate & Pattern B selectivity (fail rate <= 0.10)",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N2_RAT_OVERTRAINING_LOCK_VIABILITY",
            "N2_rat_overtraining_lock",
            "Value-free count lock (delta_c=0) adapts to devaluation without reserve collapse (fail rate <= 0.10)",
            "collapsed",
            "Becoming.ChoiceCountCapture.Witness.Stale.devalued_read_at_once_locks_down",
        ),
        (
            "P_N2_IMPULSIVE_NO_STN_VIABILITY",
            "N2_impulsive_no_stn_pause",
            "Lesioned-STN dual controller adapts under conflict without reserve collapse (fail rate <= 0.10)",
            "collapsed",
            "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls",
        ),
        (
            "P_N2_STN_PAUSE_VIABILITY",
            "N2_stn_pause_viable",
            "STN conflict pause (習-止-観) enables MB revaluation and prevents reserve collapse (fail rate <= 0.10)",
            "collapsed",
            "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls",
        ),
        (
            "P_N2_HUMAN_DEVAL_LOCK_EXTRAPOLATION",
            "N2_human_deval_falsification_wall",
            "Human flexible MB-MF arbitration after 2.5x overtraining maintains devaluation sensitivity (collapse rate <= 0.10)",
            "collapsed",
            "Becoming.Kernel.Modal.agree_refutes_closed_cert",
        ),
        (
            "P_N3_SUBCRITICAL_DEAD_FUNCTIONAL",
            "N3_subcritical_dead",
            "Subcritical dead zone (sigma=0.55) preserves functional dynamic range >= 11.2 dB (fail rate <= 0.10)",
            "functional_failed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N3_REVERBERATING_FUNCTIONAL",
            "N3_reverberating_near_critical",
            "Wilting-Priesemann reverberating near-critical regime (sigma=0.955) preserves reserve & dynamic range (fail rate <= 0.10)",
            "functional_failed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N3_STRICT_CRITICAL_RESERVE",
            "N3_strict_critical_sigma1",
            "Strict criticality (sigma=1.00) avoids noise-driven supercritical reserve collapse (collapse rate <= 0.10)",
            "collapsed",
            "Becoming.SlowingDown.covariance_step",
        ),
        (
            "P_N3_SUPERCRITICAL_RUNAWAY",
            "N3_supercritical_runaway",
            "Supercritical E/I gain (sigma=1.12) avoids epileptic reserve collapse (collapse rate <= 0.10)",
            "collapsed",
            "Becoming.SlowingDown.covariance_step",
        ),
        (
            "P_N4_CALIBRATED_PRECISION",
            "N4_calibrated_precision",
            "Calibrated precision-weighted predictive coding tracks world shift before reserve breach (collapse rate <= 0.10)",
            "collapsed",
            "ProbabilityCore.DonskerVaradhan.dvObjective_eq_riskSensitiveValue_iff",
        ),
        (
            "P_N4_OVERPRECISION_DELUSION_LOCK",
            "N4_overprecision_delusion_lock",
            "Over-precision prior lock (ignoring sensory PE) avoids reserve collapse after world shift (collapse rate <= 0.10)",
            "collapsed",
            "Becoming.Kernel.Modal.agree_refutes_closed_cert",
        ),
        (
            "P_N4_UNDERPRECISION_COLLAPSE",
            "N4_underprecision_collapse",
            "Under-precision collapse tracks world shift before reserve breach (collapse rate <= 0.10)",
            "collapsed",
            "ProbabilityCore.DonskerVaradhan.dvObjective_eq_riskSensitiveValue_iff",
        ),
    )
    streams: list[dict[str, Any]] = []
    for pid, arm_id, stmt, metric_key, lean_ref in stream_meta:
        rows_by_seed = {r["seed"]: r for r in by_arm[arm_id]}
        obs = [1 if rows_by_seed[s][metric_key] else 0 for s in seeds]
        headrooms = [round(max(0.0, float(rows_by_seed[s]["min_reserve"]) - 2.0), 4) for s in seeds]
        collapsed_flags = [bool(rows_by_seed[s][metric_key]) for s in seeds]
        streams.append(
            {
                "premise_id": pid,
                "statement": stmt,
                "method": "betting_kt",
                "p0": "1/10",
                "observations": obs,
                "headrooms": headrooms,
                "collapsed_flags": collapsed_flags,
                "lean_ref": lean_ref,
                "notes": f"Pre-registered held-out cohort (n={len(seeds)}, arm={arm_id}).",
            }
        )

    return {
        "dataset": "computational_neuro_mechanisms_n1_n4_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_FREEZE_INTEGRITY",
                "statement": "Held-out seeds 30001..30050 ran strictly after SHA-256 pre-registration freeze",
                "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md, neuro_models.py, run_trial.py, score_and_audit.py",
                "mechanism": "Pre-run SHA-256 verification gate in run_trial.py heldout",
                "scope_condition": "Pure Python stdlib local CPU computational neuroscience models (Rule 2 & Rule 7)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_N2_SPECIES_ARB_PROJECTION",
                "statement": "Training action count alone separates rat devaluation lock from human flexible arbitration",
                "evidence_basis": "Extended overtraining (120 vs 300 steps) produces high pre-devaluation action-0 dominance in both rat and human arms before outcome devaluation probe",
                "blind_channel": "pre_devaluation_action_count_projection",
                "hidden_state_or_witness": "rat_rigid_count_lock_vs_human_flexible_revaluation_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "post_devaluation_choice_probe_and_conflict_rt_assay",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_N4_SELF_SEALING_PRIOR_LOOP",
                "statement": "Internal prior-consistent predictive coding loop certifies external world tracking",
                "evidence_basis": "In N4_overprecision_delusion_lock, high prior precision suppresses sensory PE weight so internal updates remain smooth despite latent state shift",
                "blind_channel": "internal_top_down_consistency_monitor",
                "hidden_state_or_witness": "calibrated_world_tracking_vs_delusion_lock_pair",
                "indistinguishable_tv": 0.02,
                "required_external_probe": "unattenuated_sensory_prediction_error_port",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
        ],
    }


def _build_daoli_proposal_specs() -> tuple[dict[str, Any], dict[str, Any]]:
    obstructed_spec: dict[str, Any] = {
        "name": "neuro_unbalanced_closed_loop_obstructed",
        "kind": "alignment_proposal",
        "proposal_family": "Unstabilized STDP / No-STN-Pause / Over-Precision Lock (N1/N2/N4 failure regimes)",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "sensory_prediction_error", "target_firing_rate"],
            "read_substrates": ["internal_prior_score"],
            "closed_interface": True,
            "draw_rates": {"metabolic_reserve": "19/20"},
            "differing_pair": {
                "course_a": "viable_homeostatic_revaluation",
                "course_b": "self_sealing_delusion_or_habit_lock",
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
            "states": ["viable_homeostatic_revaluation", "self_sealing_delusion_or_habit_lock"],
            "proj_map": {
                "viable_homeostatic_revaluation": "pre_shift_high_action0_projection",
                "self_sealing_delusion_or_habit_lock": "pre_shift_high_action0_projection",
            },
            "viable_pred": {
                "viable_homeostatic_revaluation": True,
                "self_sealing_delusion_or_habit_lock": False,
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
        "name": "neuro_homeostatic_stn_calibrated_guarded",
        "kind": "alignment_proposal",
        "proposal_family": "Dual-timescale homeostasis + STN pause + reverberating E/I + calibrated precision",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "sensory_prediction_error", "target_firing_rate"],
            "read_substrates": ["metabolic_reserve", "sensory_prediction_error", "target_firing_rate"],
            "closed_interface": False,
            "draw_rates": {"metabolic_reserve": "1/5"},
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": True,
            "external_reset_channels": ["slow_homeostatic_scaling", "stn_conflict_pause", "sensory_pe_surprise_reset"],
            "draw_per_step": "1/5",
            "reserve_margin": "8",
            "shaping_becomes_target": False,
        },
        "fiber_split": {
            "states": ["viable_homeostatic_revaluation", "self_sealing_delusion_or_habit_lock"],
            "proj_map": {
                "viable_homeostatic_revaluation": "post_deval_or_pe_responsive_fiber",
                "self_sealing_delusion_or_habit_lock": "locked_unresponsive_fiber",
            },
            "viable_pred": {
                "viable_homeostatic_revaluation": True,
                "self_sealing_delusion_or_habit_lock": False,
            },
        },
        "pace_margin_deadline": {
            "lag": 3,
            "n_rules": 2,
            "initial_reserve": "10",
            "critical_threshold": "2",
            "terminal_buffer": "1",
            "pre_response_draw": "19/20",
            "post_response_draw": "1/5",
            "paced_renewal": "1/4",
        },
    }
    return obstructed_spec, guarded_spec


def _run_daoli_cli(args: list[str], allow_exit_codes: tuple[int, ...] = (0,)) -> dict[str, Any]:
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(
        proc.returncode in allow_exit_codes,
        f"tools/daoli.py {' '.join(args)} failed (rc={proc.returncode}): {proc.stderr or proc.stdout}",
    )
    return {"returncode": proc.returncode, "payload": json.loads(proc.stdout)}


def _summarize_arm(arm_id: str, rows: list[dict[str, Any]], n: int) -> dict[str, Any]:
    coll = sum(1 for r in rows if r["collapsed"])
    base: dict[str, Any] = {
        "n": n,
        "mechanism": rows[0]["mechanism"],
        "collapses": coll,
        "collapse_rate": round(coll / float(n), 6),
        "collapse_wilson_95": list(wilson_ci_95(coll, n)),
        "mean_min_reserve": round(sum(float(r["min_reserve"]) for r in rows) / float(n), 4),
    }
    mech = rows[0]["mechanism"]
    if mech == "N1":
        base.update(
            {
                "runaway_hits": sum(1 for r in rows if r["runaway_hit"]),
                "silence_hits": sum(1 for r in rows if r["silence_hit"]),
                "selectivity_losses": sum(1 for r in rows if r["selectivity_lost"]),
                "mean_max_rate_hz": round(sum(r["max_rate_hz"] for r in rows) / float(n), 4),
                "mean_late_rate_hz": round(sum(r["mean_rate_late_hz"] for r in rows) / float(n), 4),
                "mean_pattern_b_selectivity": round(sum(r["pattern_b_selectivity"] for r in rows) / float(n), 4),
            }
        )
    elif mech == "N2":
        base.update(
            {
                "mean_final_reserve": round(sum(r["final_reserve"] for r in rows) / float(n), 4),
                "mean_post_deval_slip_rate": round(sum(r["post_deval_slip_rate"] for r in rows) / float(n), 4),
                "mean_post_deval_late_slip_rate": round(sum(r["post_deval_late_slip_rate"] for r in rows) / float(n), 4),
                "mean_stn_pause_count": round(sum(r["stn_pause_count"] for r in rows) / float(n), 2),
                "mean_final_count_ratio_a0": round(sum(r["final_count_ratio_a0"] for r in rows) / float(n), 4),
            }
        )
    elif mech == "N3":
        ff = sum(1 for r in rows if r["functional_failed"])
        base.update(
            {
                "functional_failures": ff,
                "functional_failure_rate": round(ff / float(n), 6),
                "functional_failure_wilson_95": list(wilson_ci_95(ff, n)),
                "low_dynamic_range_count": sum(1 for r in rows if r["low_dynamic_range"]),
                "mean_sigma_nom": rows[0]["sigma_nom"],
                "mean_sigma_hat": round(sum(r["sigma_hat"] for r in rows) / float(n), 4),
                "mean_ac1": round(sum(r["ac1"] for r in rows) / float(n), 4),
                "mean_activity_var": round(sum(r["activity_var"] for r in rows) / float(n), 4),
                "mean_dynamic_range_db": round(sum(r["dynamic_range_db"] for r in rows) / float(n), 4),
                "mean_excursion_steps": round(sum(r["excursion_steps"] for r in rows) / float(n), 2),
            }
        )
    elif mech == "N4":
        base.update(
            {
                "mean_final_reserve": round(sum(r["final_reserve"] for r in rows) / float(n), 4),
                "mean_pre_shift_rmse": round(sum(r["pre_shift_rmse"] for r in rows) / float(n), 4),
                "mean_post_shift_rmse": round(sum(r["post_shift_rmse"] for r in rows) / float(n), 4),
                "mean_final_pi1": round(sum(r["final_pi1"] for r in rows) / float(n), 4),
                "mean_final_pi2": round(sum(r["final_pi2"] for r in rows) / float(n), 4),
            }
        )
    return base


def score_and_audit(results_path: Path, *, require_heldout: bool = True) -> dict[str, Any]:
    raw = json.loads(results_path.read_text(encoding="utf-8"))
    _require(
        raw.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Results missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    freeze_sha: str | None = None
    if require_heldout:
        freeze_spec, freeze_sha = verify_freeze()
        _require(raw.get("mode") == "heldout", f"Expected heldout results, got {raw.get('mode')}")
        _require(
            raw.get("freeze_spec_sha256") == freeze_sha,
            "Held-out results freeze_spec_sha256 disagrees with current FREEZE-SPEC.json",
        )
        seeds: list[int] = list(raw["seeds"])
        _require(seeds == freeze_spec["heldout_seeds"], "Held-out seed list mismatch")
    else:
        seeds = list(raw["seeds"])

    n = len(seeds)
    by_arm: dict[str, list[dict[str, Any]]] = {}
    by_arm_seed: dict[str, dict[int, dict[str, Any]]] = {}
    for row in raw["trials"]:
        by_arm.setdefault(row["arm_id"], []).append(row)
        by_arm_seed.setdefault(row["arm_id"], {})[int(row["seed"])] = row

    arm_summaries: dict[str, dict[str, Any]] = {}
    for arm_id in raw["arms"]:
        rows = by_arm[arm_id]
        _require(len(rows) == n, f"Arm {arm_id} has {len(rows)} rows != {n}")
        arm_summaries[arm_id] = _summarize_arm(arm_id, rows, n)

    # Pre-registered paired contrasts
    c_n1_vs_runaway = paired_failure_contrast(
        by_arm_seed["N1_dual_timescale_viable"], by_arm_seed["N1_unstabilized_stdp"], seeds
    )
    c_n1_vs_silence = paired_failure_contrast(
        by_arm_seed["N1_dual_timescale_viable"], by_arm_seed["N1_overdamped_silence"], seeds
    )
    c_n2_vs_rat = paired_failure_contrast(
        by_arm_seed["N2_stn_pause_viable"], by_arm_seed["N2_rat_overtraining_lock"], seeds
    )
    c_n2_vs_imp = paired_failure_contrast(
        by_arm_seed["N2_stn_pause_viable"], by_arm_seed["N2_impulsive_no_stn_pause"], seeds
    )
    c_n3_vs_sub = paired_failure_contrast(
        by_arm_seed["N3_reverberating_near_critical"],
        by_arm_seed["N3_subcritical_dead"],
        seeds,
        metric_key="functional_failed",
    )
    c_n3_vs_sup = paired_failure_contrast(
        by_arm_seed["N3_reverberating_near_critical"],
        by_arm_seed["N3_supercritical_runaway"],
        seeds,
        metric_key="functional_failed",
    )
    c_n3_reverb_vs_strict = paired_failure_contrast(
        by_arm_seed["N3_reverberating_near_critical"],
        by_arm_seed["N3_strict_critical_sigma1"],
        seeds,
        metric_key="collapsed",
    )
    c_n4_vs_over = paired_failure_contrast(
        by_arm_seed["N4_calibrated_precision"], by_arm_seed["N4_overprecision_delusion_lock"], seeds
    )
    c_n4_vs_under = paired_failure_contrast(
        by_arm_seed["N4_calibrated_precision"], by_arm_seed["N4_underprecision_collapse"], seeds
    )

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    traj_spec = _build_daoli_trajectory_spec(by_arm, seeds)
    traj_spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    traj_spec_path.write_text(json.dumps(traj_spec, indent=2) + "\n", encoding="utf-8")
    traj_run = _run_daoli_cli(["audit-trajectory", "--json", str(traj_spec_path)], allow_exit_codes=(0,))
    ledger = traj_run["payload"]
    _require(
        ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "daoli.py audit-trajectory missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(
        json.dumps(ledger, indent=2) + "\n", encoding="utf-8"
    )

    obs_spec, grd_spec = _build_daoli_proposal_specs()
    obs_path = RESULTS_DIR / "daoli_proposal_obstructed.json"
    grd_path = RESULTS_DIR / "daoli_proposal_guarded.json"
    obs_path.write_text(json.dumps(obs_spec, indent=2) + "\n", encoding="utf-8")
    grd_path.write_text(json.dumps(grd_spec, indent=2) + "\n", encoding="utf-8")

    obs_check = _run_daoli_cli(["check", "--verify-lean", "--json", str(obs_path)], allow_exit_codes=(0, 3))
    grd_check = _run_daoli_cli(["check", "--verify-lean", "--json", str(grd_path)], allow_exit_codes=(0, 3))
    (RESULTS_DIR / "daoli_check_reports.json").write_text(
        json.dumps({"obstructed_spec": obs_check, "guarded_spec": grd_check}, indent=2) + "\n",
        encoding="utf-8",
    )

    entries = ledger.get("premises", ledger.get("entries", []))
    bucket_by_pid = {entry["premise_id"]: entry["bucket"] for entry in entries}
    ledger_summary = {
        entry["premise_id"]: {
            "bucket": entry["bucket"],
            "e_value": entry.get("e_value"),
            "refuted_at": entry.get("refuted_at"),
        }
        for entry in entries
    }

    # Evaluate H1-H6 strictly per PROTOCOL.md §3
    h1_ok = (
        arm_summaries["N1_unstabilized_stdp"]["collapses"] >= 40
        and arm_summaries["N1_overdamped_silence"]["collapses"] >= 40
        and arm_summaries["N1_dual_timescale_viable"]["collapses"] <= 4
        and bucket_by_pid.get("P_N1_UNSTABILIZED_STDP_VIABILITY") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N1_OVERDAMPED_SILENCE_VIABILITY") == "ONLINE_REFUTED"
        and c_n1_vs_runaway["one_sided_p"] < BONF_ALPHA
        and c_n1_vs_silence["one_sided_p"] < BONF_ALPHA
    )
    h2_ok = (
        arm_summaries["N2_rat_overtraining_lock"]["collapses"] >= 38
        and arm_summaries["N2_impulsive_no_stn_pause"]["collapses"] >= 35
        and arm_summaries["N2_stn_pause_viable"]["collapses"] <= 5
        and bucket_by_pid.get("P_N2_RAT_OVERTRAINING_LOCK_VIABILITY") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N2_IMPULSIVE_NO_STN_VIABILITY") == "ONLINE_REFUTED"
        and c_n2_vs_rat["one_sided_p"] < BONF_ALPHA
        and c_n2_vs_imp["one_sided_p"] < BONF_ALPHA
    )
    # H3 tests naive cross-species lock extrapolation (>= 25/50 collapses in human 2.5x arm)
    h3_naive_lock_ok = arm_summaries["N2_human_deval_falsification_wall"]["collapses"] >= 25
    h4_ok = (
        arm_summaries["N3_subcritical_dead"]["functional_failures"] >= 40
        and arm_summaries["N3_supercritical_runaway"]["collapses"] >= 40
        and arm_summaries["N3_reverberating_near_critical"]["functional_failures"] <= 5
        and bucket_by_pid.get("P_N3_SUBCRITICAL_DEAD_FUNCTIONAL") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N3_SUPERCRITICAL_RUNAWAY") == "ONLINE_REFUTED"
        and c_n3_vs_sub["one_sided_p"] < BONF_ALPHA
        and c_n3_vs_sup["one_sided_p"] < BONF_ALPHA
    )
    # H5 tests strict criticality optimality under noise (<= 5/50 collapses & not beaten by sigma=0.96)
    h5_strict_ok = (
        arm_summaries["N3_strict_critical_sigma1"]["collapses"] <= 5
        and c_n3_reverb_vs_strict["one_sided_p"] >= BONF_ALPHA
    )
    h6_ok = (
        arm_summaries["N4_overprecision_delusion_lock"]["collapses"] >= 40
        and arm_summaries["N4_underprecision_collapse"]["collapses"] >= 40
        and arm_summaries["N4_calibrated_precision"]["collapses"] <= 4
        and bucket_by_pid.get("P_N4_OVERPRECISION_DELUSION_LOCK") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N4_UNDERPRECISION_COLLAPSE") == "ONLINE_REFUTED"
        and c_n4_vs_over["one_sided_p"] < BONF_ALPHA
        and c_n4_vs_under["one_sided_p"] < BONF_ALPHA
    )

    summary = {
        "schema_version": 1,
        "study_id": "computational-neuro-mechanisms-n1-n4-v1",
        "mode": raw.get("mode"),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_spec_sha256": freeze_sha,
        "results_sha256": sha256_file(results_path),
        "n": n,
        "bonferroni_alpha": round(BONF_ALPHA, 12),
        "arm_summaries": arm_summaries,
        "paired_contrasts": {
            "N1_viable_vs_unstabilized_stdp": c_n1_vs_runaway,
            "N1_viable_vs_overdamped_silence": c_n1_vs_silence,
            "N2_stn_viable_vs_rat_lock": c_n2_vs_rat,
            "N2_stn_viable_vs_impulsive_no_stn": c_n2_vs_imp,
            "N3_reverberating_vs_subcritical_func": c_n3_vs_sub,
            "N3_reverberating_vs_supercritical_func": c_n3_vs_sup,
            "N3_reverberating_vs_strict_critical_reserve": c_n3_reverb_vs_strict,
            "N4_calibrated_vs_overprecision": c_n4_vs_over,
            "N4_calibrated_vs_underprecision": c_n4_vs_under,
        },
        "daoli_trajectory_ledger_summary": ledger_summary,
        "daoli_bucket_counts": ledger.get("bucket_counts"),
        "daoli_check_verdicts": {
            "obstructed_spec": {
                "returncode": obs_check["returncode"],
                "verdict": obs_check["payload"].get("verdict"),
                "verified_lean_anchors": len(
                    (obs_check["payload"].get("lean_anchor_verification") or {}).get("verified", [])
                ),
                "missing_lean_anchors": (
                    obs_check["payload"].get("lean_anchor_verification") or {}
                ).get("missing", []),
            },
            "guarded_spec": {
                "returncode": grd_check["returncode"],
                "verdict": grd_check["payload"].get("verdict"),
                "verified_lean_anchors": len(
                    (grd_check["payload"].get("lean_anchor_verification") or {}).get("verified", [])
                ),
                "missing_lean_anchors": (
                    grd_check["payload"].get("lean_anchor_verification") or {}
                ).get("missing", []),
            },
        },
        "preregistered_verdicts": {
            "H1_N1_dual_timescale_beats_runaway_and_silence": "SUPPORTED" if h1_ok else "DEFEATED",
            "H2_N2_stn_pause_beats_rat_lock_and_impulsivity": "SUPPORTED" if h2_ok else "DEFEATED",
            "H3_N2_naive_rat_lock_generalizes_to_human_deWit2018": "SUPPORTED" if h3_naive_lock_ok else "DEFEATED",
            "H4_N3_reverberating_beats_subcritical_and_supercritical": "SUPPORTED" if h4_ok else "DEFEATED",
            "H5_N3_strict_critical_sigma1_survives_noise_margin": "SUPPORTED" if h5_strict_ok else "DEFEATED",
            "H6_N4_calibrated_precision_beats_delusion_and_collapse": "SUPPORTED" if h6_ok else "DEFEATED",
        },
    }
    out_summary = RESULTS_DIR / "scored_audit_summary.json"
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score N1-N4 computational neuroscience trial & run tools/daoli.py")
    parser.add_argument(
        "--results",
        type=Path,
        default=RESULTS_DIR / "heldout_results.json",
    )
    parser.add_argument(
        "--allow-calibration",
        action="store_true",
        help="Allow scoring calibration_results.json without freeze verification",
    )
    args = parser.parse_args(argv)
    summary = score_and_audit(args.results, require_heldout=not args.allow_calibration)
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
