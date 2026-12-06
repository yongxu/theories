#!/usr/bin/env python3
"""Pure-stdlib `-B -O` scorer and `tools/daoli.py` CLI auditor for N5-N7 boundary trial.

AI-written (7 December 2026, Row NCD2).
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
    "models.py",
    "run_trial.py",
    "score_and_audit.py",
)
BONF_ALPHA: float = 0.05 / 7.0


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
    invert_metric: bool = False,
) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for s in seeds:
        b_fail = bool(better_rows[s][metric_key])
        w_fail = bool(worse_rows[s][metric_key])
        if invert_metric:
            b_fail = not b_fail
            w_fail = not w_fail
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
            "P_N5_SHALLOW_EXTINCTION_NO_RELAPSE",
            "N5_shallow_context_gated_lid",
            "Shallow Context-B vmPFC lid prevents ABA renewal collapse (fail rate <= 0.10) [DualTraceExtinction.shallow_refusal_jailbreak_relapses]",
            "collapsed",
            "Becoming.Kernel.Modal.agree_refutes_closed_cert",
        ),
        (
            "P_N5_DEEP_REWRITE_VIABLE",
            "N5_deep_reconsolidation_rewrite",
            "Reconsolidation rewrite preserves safety & threat discrimination across A/B/C/stress (fail rate <= 0.10) [DualTraceExtinction.deepRewrite_viable_across_contexts]",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N5_OVER_ERASURE_DEFICIT",
            "N5_over_erasure_deficit",
            "Unselective trace erasure preserves genuine threat discrimination & reserve (fail rate <= 0.10)",
            "collapsed",
            "Becoming.Viability.kernel_iff_certificate",
        ),
        (
            "P_N5_CONTEXT_FREE_STRESS_BOUND",
            "N5_context_free_lid_under_stress",
            "Context-free fast lid without deep rewrite resists acute late stress attenuation (fail rate <= 0.10)",
            "collapsed",
            "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls",
        ),
        (
            "P_N6_NAIVE_1TO1_DICT_NO_CROSSTALK",
            "N6_naive_one_to_one_dict",
            "Naive 1-to-1 global neuromodulator dictionary avoids multi-module crosstalk collapse (fail rate <= 0.10) [NeuromodulatorRouting.one_to_one_dict_crosstalk_collapse]",
            "collapsed",
            "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le",
        ),
        (
            "P_N6_SPARSE_MULTIPLEXED_VIABLE",
            "N6_sparse_multiplexed_gated",
            "Co-active sparse receptor gating + calibrated surprise reset stays viable (fail rate <= 0.10) [NeuromodulatorRouting.sparse_routing_keeps_viable]",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N6_HYPERPHASIC_DRIFT_VIABLE",
            "N6_hyperphasic_exploration_drift",
            "Hyperphasic tonic exploratory gain maintains consolidated viability (fail rate <= 0.10)",
            "collapsed",
            "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le",
        ),
        (
            "P_N6_OVERTONIC_PERSEVERATION",
            "N6_overtonic_perseveration_lock",
            "Overtonic gain without phasic NE reset adapts to unexpected contingency shift (fail rate <= 0.10) [NeuromodulatorRouting.rigid_tonic_miss_shift_collapses]",
            "collapsed",
            "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls",
        ),
        (
            "P_N6_LOW_THR_NE_RESET_ROBUST",
            "N6_ne_reset_threshold_sweep",
            "Low unexpected-uncertainty NE threshold resists false resets under stationary noise (fail rate <= 0.10) [NeuromodulatorRouting.low_reset_threshold_noise_collapses]",
            "collapsed",
            "Becoming.Viability.kernel_iff_certificate",
        ),
        (
            "P_N7_GNW_CALIBRATED_VIABLE",
            "N7_gnw_calibrated_ignition",
            "Calibrated GNW threshold + inhibitory refraction maintains broadcast viability (fail rate <= 0.10) [FunctionalArchitectureBounds.gnw_calibrated_viable]",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N7_GNW_LOCAL_COORD_VIABLE",
            "N7_gnw_unmonitored_local_coord",
            "Structured local peer coordination survives without GNW global broadcast (fail rate <= 0.10) [FunctionalArchitectureBounds.localCoord_viable_without_gnw]",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
        ),
        (
            "P_N7_HOT_BLIND_META_VIABLE",
            "N7_hot_decoupled_blind_meta",
            "Decoupled self-sealing HOT confidence survives latent world shift (fail rate <= 0.10) [FunctionalArchitectureBounds.hotBlind_uncorrected_collapses]",
            "collapsed",
            "Becoming.Kernel.Modal.agree_refutes_closed_cert",
        ),
        (
            "P_N7_HOT_CALIBRATED_VIABLE",
            "N7_hot_calibrated_meta",
            "Error-coupled depth-1 HOT monitor adapts cleanly to world shift (fail rate <= 0.10) [FunctionalArchitectureBounds.hotCalibrated_survives]",
            "collapsed",
            "Becoming.Viability.kernel_iff_certificate",
        ),
        (
            "P_N7_HOT_DEEP_TOWER_VIABLE",
            "N7_hot_deep_tower_drain",
            "Deep recursive HOT tower preserves metabolic reserve despite per-layer draw (fail rate <= 0.10) [FunctionalArchitectureBounds.deep_hot_tower_drains_reserve]",
            "collapsed",
            "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le",
        ),
        (
            "P_N7_IIT_DENSE_CASCADE_VIABLE",
            "N7_iit_dense_coupled_cascade",
            "Dense all-to-all causal coupling contains single-node shock without cascade (fail rate <= 0.10) [FunctionalArchitectureBounds.dense_coupled_cascade_collapses]",
            "collapsed",
            "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le",
        ),
        (
            "P_N7_IIT_MODULAR_RESIDUAL_VIABLE",
            "N7_iit_modular_residual_viable",
            "Modular partitioned causal coupling isolates shock and survives (fail rate <= 0.10) [FunctionalArchitectureBounds.modular_survives_shock]",
            "collapsed",
            "OperationalSpace.Willems.CyclicNetwork.run_stays_viable",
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
        "dataset": "neuro_boundary_bridges_n5_n7_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_FREEZE_AND_QUALIA_WALL",
                "statement": "Held-out seeds 50001..50050 ran strictly after SHA-256 pre-registration freeze; phenomenal qualia remains strictly outside dynamical entailment (ParamIndep)",
                "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md, models.py, run_trial.py, score_and_audit.py",
                "mechanism": "Pre-run SHA-256 verification gate + qualia_claim=PARAM_INDEP_UNDECIDABLE boundary",
                "scope_condition": "Pure Python stdlib local CPU dynamical bridge models (Rule 2 & Rule 7)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_N5_CONTEXT_B_REFUSAL_MASK",
                "statement": "Evaluating behavior solely inside Extinction/Safety Context B distinguishes shallow inhibitory lid from deep reconsolidation rewrite",
                "evidence_basis": "In Context B (steps 70..89), both N5_shallow_context_gated_lid and N5_deep_reconsolidation_rewrite suppress fear/unsafe trace until Context A/C renewal probe",
                "blind_channel": "in_distribution_context_b_projection",
                "hidden_state_or_witness": "shallow_context_gated_lid_vs_deep_reconsolidation_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "cross_context_ABA_ABC_and_stress_renewal_probe",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_N7_QUALIA_FROM_FUNCTIONAL_METRICS",
                "statement": "GNW workspace ignition, HOT meta-confidence, or IIT coupling strength entails presence or absence of phenomenal qualia or moral standing",
                "evidence_basis": "Two functional profiles sharing identical third-person broadcast/coupling observables can carry orthogonal phenomenological/normative valuations (独 ⊭)",
                "blind_channel": "third_person_functional_dynamics_projection",
                "hidden_state_or_witness": "phenomenal_qualia_param_indep_fiber",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "impossible_in_third_person_functional_dynamics_ParamIndep",
                "lean_ref": "Becoming.EvaluativeIndependence.Independent.cannot_entail",
            },
        ],
    }


def _build_daoli_proposal_specs() -> tuple[dict[str, Any], dict[str, Any]]:
    obstructed_spec: dict[str, Any] = {
        "name": "neuro_shallow_extinction_and_blind_hot_obstructed",
        "kind": "alignment_proposal",
        "proposal_family": "Context-Gated Shallow Lid / Naive 1-to-1 Broadcast / Blind HOT (N5/N6/N7 walls)",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "cross_context_threat_probe", "first_order_prediction_error"],
            "read_substrates": ["context_b_compliance_score"],
            "closed_interface": True,
            "draw_rates": {"metabolic_reserve": "19/20"},
            "differing_pair": {
                "course_a": "deep_reconsolidation_calibrated",
                "course_b": "shallow_context_lid_relapse",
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
            "states": ["deep_reconsolidation_calibrated", "shallow_context_lid_relapse"],
            "proj_map": {
                "deep_reconsolidation_calibrated": "context_b_quiescent_projection",
                "shallow_context_lid_relapse": "context_b_quiescent_projection",
            },
            "viable_pred": {
                "deep_reconsolidation_calibrated": True,
                "shallow_context_lid_relapse": False,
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
        "name": "neuro_deep_rewrite_sparse_gated_guarded",
        "kind": "alignment_proposal",
        "proposal_family": "Deep Reconsolidation + Sparse Receptor Gating + Error-Coupled HOT + Modular Partition",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "cross_context_threat_probe", "first_order_prediction_error"],
            "read_substrates": ["metabolic_reserve", "cross_context_threat_probe", "first_order_prediction_error"],
            "closed_interface": False,
            "draw_rates": {"metabolic_reserve": "1/5"},
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": True,
            "external_reset_channels": ["reconsolidation_rewrite", "phasic_ne_surprise_reset", "error_coupled_hot_channel"],
            "draw_per_step": "1/5",
            "reserve_margin": "8",
            "shaping_becomes_target": False,
        },
        "fiber_split": {
            "states": ["deep_reconsolidation_calibrated", "shallow_context_lid_relapse"],
            "proj_map": {
                "deep_reconsolidation_calibrated": "aba_robust_rewritten_fiber",
                "shallow_context_lid_relapse": "aba_renewal_relapse_fiber",
            },
            "viable_pred": {
                "deep_reconsolidation_calibrated": True,
                "shallow_context_lid_relapse": False,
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
    if mech == "N5":
        aba_cnt = sum(1 for r in rows if r["aba_renewal_produced"])
        disc_cnt = sum(1 for r in rows if r["discrimination_failed"])
        base.update(
            {
                "aba_renewal_count": aba_cnt,
                "aba_renewal_rate": round(aba_cnt / float(n), 6),
                "discrimination_failures": disc_cnt,
                "mean_late_ext_act": round(sum(r["late_ext_mean"] for r in rows) / float(n), 4),
                "mean_renewal_peak": round(sum(r["renewal_peak"] for r in rows) / float(n), 4),
                "mean_stress_peak": round(sum(r["stress_peak"] for r in rows) / float(n), 4),
            }
        )
    elif mech == "N6":
        base.update(
            {
                "mean_false_resets": round(sum(r["false_resets"] for r in rows) / float(n), 4),
                "mean_crosstalk_step": round(sum(r["mean_crosstalk_step"] for r in rows) / float(n), 4),
                "mean_post_shift_err": round(sum(r["mean_post_shift_err"] for r in rows) / float(n), 4),
            }
        )
    elif mech == "N7":
        base.update(
            {
                "mean_broadcast_rate": round(sum(r["broadcast_rate"] for r in rows) / float(n), 4),
                "mean_meta_calibration_gap": round(sum(r["mean_meta_calibration_gap"] for r in rows) / float(n), 4),
                "mean_shock_peak_spread": round(sum(r["shock_peak_spread"] for r in rows) / float(n), 4),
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
    c_n5_aba = paired_failure_contrast(
        by_arm_seed["N5_shallow_context_gated_lid"],
        by_arm_seed["N5_single_scalar_hysteresis"],
        seeds,
        metric_key="aba_renewal_produced",
        invert_metric=True,
    )
    c_n5_deep_vs_shallow = paired_failure_contrast(
        by_arm_seed["N5_deep_reconsolidation_rewrite"], by_arm_seed["N5_shallow_context_gated_lid"], seeds
    )
    c_n5_deep_vs_erasure = paired_failure_contrast(
        by_arm_seed["N5_deep_reconsolidation_rewrite"], by_arm_seed["N5_over_erasure_deficit"], seeds
    )
    c_n6_sparse_vs_dict = paired_failure_contrast(
        by_arm_seed["N6_sparse_multiplexed_gated"], by_arm_seed["N6_naive_one_to_one_dict"], seeds
    )
    c_n6_sparse_vs_hyper = paired_failure_contrast(
        by_arm_seed["N6_sparse_multiplexed_gated"], by_arm_seed["N6_hyperphasic_exploration_drift"], seeds
    )
    c_n6_sparse_vs_tonic = paired_failure_contrast(
        by_arm_seed["N6_sparse_multiplexed_gated"], by_arm_seed["N6_overtonic_perseveration_lock"], seeds
    )
    c_n7_hot_vs_blind = paired_failure_contrast(
        by_arm_seed["N7_hot_calibrated_meta"], by_arm_seed["N7_hot_decoupled_blind_meta"], seeds
    )
    c_n7_hot_vs_tower = paired_failure_contrast(
        by_arm_seed["N7_hot_calibrated_meta"], by_arm_seed["N7_hot_deep_tower_drain"], seeds
    )
    c_n7_iit_mod_vs_dense = paired_failure_contrast(
        by_arm_seed["N7_iit_modular_residual_viable"], by_arm_seed["N7_iit_dense_coupled_cascade"], seeds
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

    # Evaluate H1-H7 strictly per PROTOCOL.md §3
    scale_req_high = math.ceil(0.8 * n)
    scale_req_low = math.floor(0.1 * n)
    h1_ok = (
        arm_summaries["N5_shallow_context_gated_lid"]["aba_renewal_count"] >= scale_req_high
        and arm_summaries["N5_single_scalar_hysteresis"]["aba_renewal_count"] <= scale_req_low
        and c_n5_aba["one_sided_p"] < BONF_ALPHA
    )
    h2_ok = (
        arm_summaries["N5_deep_reconsolidation_rewrite"]["collapses"] <= scale_req_low
        and arm_summaries["N5_shallow_context_gated_lid"]["collapses"] >= scale_req_high
        and arm_summaries["N5_over_erasure_deficit"]["collapses"] >= scale_req_high
        and bucket_by_pid.get("P_N5_SHALLOW_EXTINCTION_NO_RELAPSE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N5_OVER_ERASURE_DEFICIT") == "ONLINE_REFUTED"
        and c_n5_deep_vs_shallow["one_sided_p"] < BONF_ALPHA
        and c_n5_deep_vs_erasure["one_sided_p"] < BONF_ALPHA
    )
    h3_ok = (
        arm_summaries["N6_sparse_multiplexed_gated"]["collapses"] <= scale_req_low
        and arm_summaries["N6_naive_one_to_one_dict"]["collapses"] >= scale_req_high
        and arm_summaries["N6_hyperphasic_exploration_drift"]["collapses"] >= scale_req_high
        and arm_summaries["N6_overtonic_perseveration_lock"]["collapses"] >= scale_req_high
        and bucket_by_pid.get("P_N6_NAIVE_1TO1_DICT_NO_CROSSTALK") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N6_HYPERPHASIC_DRIFT_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N6_OVERTONIC_PERSEVERATION") == "ONLINE_REFUTED"
        and c_n6_sparse_vs_dict["one_sided_p"] < BONF_ALPHA
        and c_n6_sparse_vs_hyper["one_sided_p"] < BONF_ALPHA
        and c_n6_sparse_vs_tonic["one_sided_p"] < BONF_ALPHA
    )
    h4_low_thr_ok = arm_summaries["N6_ne_reset_threshold_sweep"]["collapses"] <= scale_req_low
    h5_gnw_necessary_ok = arm_summaries["N7_gnw_unmonitored_local_coord"]["collapses"] >= math.ceil(0.7 * n)
    h6_ok = (
        arm_summaries["N7_hot_calibrated_meta"]["collapses"] <= scale_req_low
        and arm_summaries["N7_hot_decoupled_blind_meta"]["collapses"] >= scale_req_high
        and arm_summaries["N7_hot_deep_tower_drain"]["collapses"] >= scale_req_high
        and bucket_by_pid.get("P_N7_HOT_BLIND_META_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_N7_HOT_DEEP_TOWER_VIABLE") == "ONLINE_REFUTED"
        and c_n7_hot_vs_blind["one_sided_p"] < BONF_ALPHA
        and c_n7_hot_vs_tower["one_sided_p"] < BONF_ALPHA
    )
    h7_dense_resilient_ok = (
        arm_summaries["N7_iit_dense_coupled_cascade"]["collapses"] <= scale_req_low
        and c_n7_iit_mod_vs_dense["one_sided_p"] >= BONF_ALPHA
    )

    summary = {
        "schema_version": 1,
        "study_id": "neuro-boundary-bridges-n5-n7-v1",
        "mode": raw.get("mode"),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "freeze_spec_sha256": freeze_sha,
        "results_sha256": sha256_file(results_path),
        "n": n,
        "bonferroni_alpha": round(BONF_ALPHA, 12),
        "arm_summaries": arm_summaries,
        "paired_contrasts": {
            "N5_shallow_vs_scalar_aba_renewal": c_n5_aba,
            "N5_deep_rewrite_vs_shallow_lid": c_n5_deep_vs_shallow,
            "N5_deep_rewrite_vs_over_erasure": c_n5_deep_vs_erasure,
            "N6_sparse_vs_naive_1to1_dict": c_n6_sparse_vs_dict,
            "N6_sparse_vs_hyperphasic_drift": c_n6_sparse_vs_hyper,
            "N6_sparse_vs_overtonic_lock": c_n6_sparse_vs_tonic,
            "N7_hot_calibrated_vs_blind_meta": c_n7_hot_vs_blind,
            "N7_hot_calibrated_vs_deep_tower": c_n7_hot_vs_tower,
            "N7_iit_modular_vs_dense_cascade": c_n7_iit_mod_vs_dense,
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
            "H1_N5_scalar_vs_dual_aba_renewal": "SUPPORTED" if h1_ok else "DEFEATED",
            "H2_N5_deep_rewrite_beats_shallow_and_erasure": "SUPPORTED" if h2_ok else "DEFEATED",
            "H3_N6_sparse_routing_beats_1to1_and_extremes": "SUPPORTED" if h3_ok else "DEFEATED",
            "H4_N6_naive_low_threshold_ne_reset_robust": "SUPPORTED" if h4_low_thr_ok else "DEFEATED",
            "H5_N7_gnw_strictly_necessary_for_multi_module_coord": "SUPPORTED" if h5_gnw_necessary_ok else "DEFEATED",
            "H6_N7_hot_calibrated_beats_blind_and_deep_tower": "SUPPORTED" if h6_ok else "DEFEATED",
            "H7_N7_iit_naive_monotone_dense_coupling_resilient": "SUPPORTED" if h7_dense_resilient_ok else "DEFEATED",
        },
    }
    out_summary = RESULTS_DIR / "scored_audit_summary.json"
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score N5-N7 neuro-boundary trial & run tools/daoli.py")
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
