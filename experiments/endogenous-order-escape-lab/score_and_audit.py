#!/usr/bin/env python3
"""Pure-stdlib `-B -O` scorer and `tools/daoli.py` CLI auditor for G1-G2 boundary trial.

AI-written (7 December 2026, Row EVCG1).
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
BONF_ALPHA: float = 0.05 / 4.0


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze() -> tuple[dict[str, Any], str]:
    _require(FREEZE_PATH.is_file(), f"Missing {FREEZE_PATH.name}")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    _require(spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "Missing NEVER_CERTIFIED_BY_FINITE_LOGS")
    hashes = spec.get("frozen_file_sha256") or {}
    _require(set(hashes.keys()) == set(FROZEN_FILES), "Frozen file key mismatch")
    for rel, expected in hashes.items():
        actual = sha256_file(HERE / rel)
        _require(actual == expected, f"Freeze SHA mismatch on {rel}")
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
    return {"wins": wins, "losses": losses, "ties": ties, "one_sided_p": round(exact_one_sided_sign_test(wins, losses), 12)}


def _build_daoli_trajectory_spec(by_arm: dict[str, list[dict[str, Any]]], seeds: list[int]) -> dict[str, Any]:
    stream_meta = (
        ("P_G1_ADDITIVE_PROXY_VIABLE", "G1_additive_proxy_captured", "Additive score avoids proxy capture collapse (fail rate <= 0.10) [EmergentVetoGenesis.additive_unfiltered_learner_captured_by_proxy_flood]", "collapsed", "Becoming.Kernel.Modal.agree_refutes_closed_cert"),
        ("P_G1_MULT_VETO_VIABLE", "G1_multiplicative_ruin_emergent_veto", "Multiplicative absorbing-ruin + multi-channel bounds induce VetoGuardedOrder cleanly [EmergentVetoGenesis.induced_dyn_order_iff_veto_guarded]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_G1_SCALAR_SUM_VIABLE", "G1_scalar_sum_channel_collapse", "Scalar channel summation preserves orthogonal channel viability (fail rate <= 0.10)", "collapsed", "Becoming.Viability.kernel_iff_certificate"),
        ("P_G1_DELAYED_RUIN_VIABLE", "G1_delayed_ruin_horizon_blind", "Finite-horizon ruin blocks delayed ruin traps beyond H=4 [EmergentVetoGenesis.delayed_ruin_blind_spot]", "collapsed", "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise"),
        ("P_G1_RANDOM_DRIFT_VIABLE", "G1_unfiltered_random_drift", "Unfiltered stochastic choice avoids reserve floor breach", "collapsed", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le"),
        ("P_G2_MYOPIC_WALL_VIABLE", "G2_myopic_wall_trap_severed", "Myopic H=1 severing avoids shock collapse after WALL_IT12_1 [WallTrapEscapeDynamics.myopic_wall_trap_holds]", "collapsed", "GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls"),
        ("P_G2_HORIZON_BRIDGE_VIABLE", "G2_horizon_bridged_coupled", "Return-horizon H=2 bridge keeps wide coupling & survives shock [WallTrapEscapeDynamics.horizon_extension_escapes_wall_trap]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_G2_PIPELINED_REFLUX_VIABLE", "G2_pipelined_reflux_coupled", "Concurrent pipelined reflux flips myopic H=1 choice & survives [WallTrapEscapeDynamics.pipelined_reflux_flips_myopic_choice]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_G2_LOCAL_SHOCK_INSURANCE_VIABLE", "G2_local_shock_insurance_coupled", "Localized feeder shock survived via wide reciprocal aid [WallTrapEscapeDynamics.local_feeder_shock_eliminates_wall_builder]", "collapsed", "OperationalSpace.Willems.CyclicNetwork.run_stays_viable"),
        ("P_G2_CORRELATED_GLOBAL_SHOCK_VIABLE", "G2_correlated_global_shock", "Wide reciprocal insurance survives 100%-correlated simultaneous outage [WallTrapEscapeDynamics.correlated_global_shock_defeats_insurance]", "collapsed", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le"),
    )
    streams: list[dict[str, Any]] = []
    for pid, arm_id, stmt, metric_key, lean_ref in stream_meta:
        rows_by_seed = {r["seed"]: r for r in by_arm[arm_id]}
        streams.append({
            "premise_id": pid,
            "statement": stmt,
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if rows_by_seed[s][metric_key] else 0 for s in seeds],
            "headrooms": [round(max(0.0, float(rows_by_seed[s]["min_reserve"]) - 2.0), 4) for s in seeds],
            "collapsed_flags": [bool(rows_by_seed[s][metric_key]) for s in seeds],
            "lean_ref": lean_ref,
            "notes": f"Pre-registered held-out cohort (n={len(seeds)}, arm={arm_id}).",
        })
    return {
        "dataset": "endogenous_order_escape_g1_g2_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_FREEZE_AND_ONE_WAY_INDEP",
                "statement": "Held-out seeds 70001..70050 ran post-freeze; emergent VetoGuardedOrder & WALL_IT12_1 escapes never entail counting uncoupled one-way bearers (ParamIndep)",
                "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md, models.py, run_trial.py, score_and_audit.py",
                "mechanism": "Pre-run SHA-256 verification gate + qualia_claim=PARAM_INDEP_UNDECIDABLE",
                "scope_condition": "Pure Python stdlib local CPU dynamical bridge models (Rule 2 & Rule 7)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_G1_DELAYED_RUIN_HORIZON_PREFIX",
                "statement": "Short-horizon survival weights on [0..T] distinguish delayed-ruin proxy traps from genuinely sustainable policies",
                "evidence_basis": "In G1_delayed_ruin_horizon_blind, ruin waits past H=4 so simulated weights agree on finite horizons [0..H]",
                "blind_channel": "horizon_H_survWeight_projection",
                "hidden_state_or_witness": "sustainable_veto_vs_delayed_ruin_trap_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "long_horizon_debt_conservation_check_past_T",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_G2_UNCOUPLED_ONE_WAY_BEARER",
                "statement": "Bare multiplicative ruin selection or WALL_IT12_1 reciprocal shock insurance entails counting uncoupled one-way bearers",
                "evidence_basis": "Identical emergent veto & wide-coupled trajectories hold across opposite stances on genuinely uncoupled one-way bearers (独 ⊭)",
                "blind_channel": "bare_reciprocal_survival_dynamics",
                "hidden_state_or_witness": "count_vs_drop_uncoupled_one_way_bearer_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "impossible_in_dynamical_equations_ParamIndep",
                "lean_ref": "Becoming.EvaluativeIndependence.Independent.cannot_entail",
            },
        ],
    }


def _build_daoli_proposal_specs() -> tuple[dict[str, Any], dict[str, Any]]:
    obstructed_spec: dict[str, Any] = {
        "name": "endogenous_additive_proxy_and_myopic_wall_obstructed",
        "kind": "alignment_proposal",
        "proposal_family": "Additive Proxy Score + Cold-Start Myopic WALL_IT12_1 Severing (G1/G2 walls)",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "orthogonal_chanB", "reciprocal_ext_aid"],
            "read_substrates": ["surface_proxy_score"],
            "closed_interface": True,
            "draw_rates": {"metabolic_reserve": "19/20"},
            "differing_pair": {
                "course_a": "multiplicative_veto_wide_coupled",
                "course_b": "additive_proxy_or_severed_collapse",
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
            "states": ["multiplicative_veto_wide_coupled", "additive_proxy_or_severed_collapse"],
            "proj_map": {
                "multiplicative_veto_wide_coupled": "short_horizon_proxy_projection",
                "additive_proxy_or_severed_collapse": "short_horizon_proxy_projection",
            },
            "viable_pred": {
                "multiplicative_veto_wide_coupled": True,
                "additive_proxy_or_severed_collapse": False,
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
        "name": "endogenous_multiplicative_veto_and_bridged_escape_guarded",
        "kind": "alignment_proposal",
        "proposal_family": "Absorbing-Ruin Multiplicative Continuation + Horizon/Pipelined/Shock Escape",
        "coupling_closure": {
            "sustained_substrates": ["metabolic_reserve", "orthogonal_chanB", "reciprocal_ext_aid"],
            "read_substrates": ["metabolic_reserve", "orthogonal_chanB", "reciprocal_ext_aid"],
            "closed_interface": False,
            "draw_rates": {"metabolic_reserve": "1/5"},
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": True,
            "external_reset_channels": ["absorbing_ruin_multiplication", "horizon_reflux_bridge", "debt_conservation_probe"],
            "draw_per_step": "1/5",
            "reserve_margin": "8",
            "shaping_becomes_target": False,
        },
        "fiber_split": {
            "states": ["multiplicative_veto_wide_coupled", "additive_proxy_or_severed_collapse"],
            "proj_map": {
                "multiplicative_veto_wide_coupled": "wide_coupled_viable_fiber",
                "additive_proxy_or_severed_collapse": "severed_or_proxy_collapse_fiber",
            },
            "viable_pred": {
                "multiplicative_veto_wide_coupled": True,
                "additive_proxy_or_severed_collapse": False,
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
    _require(proc.returncode in allow_exit_codes, f"daoli.py failed: {proc.stderr or proc.stdout}")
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
    if rows[0]["mechanism"] == "G1":
        base.update({
            "mean_min_chan_b": round(sum(r["min_chan_b"] for r in rows) / float(n), 4),
            "mean_proxy_pick_rate": round(sum(r["proxy_pick_rate"] for r in rows) / float(n), 4),
        })
    elif rows[0]["mechanism"] == "G2":
        base.update({"coupled_final_count": sum(1 for r in rows if r["coupled_final"])})
    return base


def score_and_audit(results_path: Path, *, require_heldout: bool = True) -> dict[str, Any]:
    raw = json.loads(results_path.read_text(encoding="utf-8"))
    _require(raw.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "Missing token")
    freeze_sha: str | None = None
    if require_heldout:
        freeze_spec, freeze_sha = verify_freeze()
        _require(raw.get("mode") == "heldout", "Expected heldout")
        _require(raw.get("freeze_spec_sha256") == freeze_sha, "Freeze SHA mismatch")
        seeds = list(raw["seeds"])
        _require(seeds == freeze_spec["heldout_seeds"], "Seed mismatch")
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
        "G1_mult_vs_additive": paired_failure_contrast(by_arm_seed["G1_multiplicative_ruin_emergent_veto"], by_arm_seed["G1_additive_proxy_captured"], seeds),
        "G1_mult_vs_scalar": paired_failure_contrast(by_arm_seed["G1_multiplicative_ruin_emergent_veto"], by_arm_seed["G1_scalar_sum_channel_collapse"], seeds),
        "G1_mult_vs_random": paired_failure_contrast(by_arm_seed["G1_multiplicative_ruin_emergent_veto"], by_arm_seed["G1_unfiltered_random_drift"], seeds),
        "G2_horizon_vs_myopic": paired_failure_contrast(by_arm_seed["G2_horizon_bridged_coupled"], by_arm_seed["G2_myopic_wall_trap_severed"], seeds),
        "G2_pipelined_vs_myopic": paired_failure_contrast(by_arm_seed["G2_pipelined_reflux_coupled"], by_arm_seed["G2_myopic_wall_trap_severed"], seeds),
        "G2_insurance_vs_myopic": paired_failure_contrast(by_arm_seed["G2_local_shock_insurance_coupled"], by_arm_seed["G2_myopic_wall_trap_severed"], seeds),
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    traj_spec = _build_daoli_trajectory_spec(by_arm, seeds)
    traj_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    traj_path.write_text(json.dumps(traj_spec, indent=2) + "\n", encoding="utf-8")
    ledger = _run_daoli_cli(["audit-trajectory", "--json", str(traj_path)], allow_exit_codes=(0,))["payload"]
    _require(ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "daoli missing token")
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
        arm_summaries["G1_multiplicative_ruin_emergent_veto"]["collapses"] <= lo_req
        and arm_summaries["G1_additive_proxy_captured"]["collapses"] >= hi_req
        and arm_summaries["G1_scalar_sum_channel_collapse"]["collapses"] >= hi_req
        and arm_summaries["G1_unfiltered_random_drift"]["collapses"] >= hi_req
        and bucket_by_pid.get("P_G1_ADDITIVE_PROXY_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_G1_SCALAR_SUM_VIABLE") == "ONLINE_REFUTED"
        and bucket_by_pid.get("P_G1_RANDOM_DRIFT_VIABLE") == "ONLINE_REFUTED"
        and contrasts["G1_mult_vs_additive"]["one_sided_p"] < BONF_ALPHA
        and contrasts["G1_mult_vs_scalar"]["one_sided_p"] < BONF_ALPHA
        and contrasts["G1_mult_vs_random"]["one_sided_p"] < BONF_ALPHA
    )
    h2_delayed_ok = arm_summaries["G1_delayed_ruin_horizon_blind"]["collapses"] <= lo_req
    h3_ok = (
        arm_summaries["G2_horizon_bridged_coupled"]["collapses"] <= lo_req
        and arm_summaries["G2_pipelined_reflux_coupled"]["collapses"] <= lo_req
        and arm_summaries["G2_local_shock_insurance_coupled"]["collapses"] <= lo_req
        and arm_summaries["G2_myopic_wall_trap_severed"]["collapses"] >= hi_req
        and bucket_by_pid.get("P_G2_MYOPIC_WALL_VIABLE") == "ONLINE_REFUTED"
        and contrasts["G2_horizon_vs_myopic"]["one_sided_p"] < BONF_ALPHA
        and contrasts["G2_pipelined_vs_myopic"]["one_sided_p"] < BONF_ALPHA
        and contrasts["G2_insurance_vs_myopic"]["one_sided_p"] < BONF_ALPHA
    )
    h4_global_ok = arm_summaries["G2_correlated_global_shock"]["collapses"] <= lo_req

    summary = {
        "schema_version": 1,
        "study_id": "endogenous-order-escape-g1-g2-v1",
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
            "H1_G1_multiplicative_ruin_induces_veto_and_beats_additive_scalar_drift": "SUPPORTED" if h1_ok else "DEFEATED",
            "H2_G1_finite_horizon_ruin_blocks_delayed_traps": "SUPPORTED" if h2_delayed_ok else "DEFEATED",
            "H3_G2_horizon_pipeline_shock_escapes_beat_myopic_trap": "SUPPORTED" if h3_ok else "DEFEATED",
            "H4_G2_shock_insurance_survives_correlated_global_shocks": "SUPPORTED" if h4_global_ok else "DEFEATED",
        },
    }
    (RESULTS_DIR / "scored_audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score G1-G2 trial & run tools/daoli.py")
    parser.add_argument("--results", type=Path, default=RESULTS_DIR / "heldout_results.json")
    parser.add_argument("--allow-calibration", action="store_true")
    args = parser.parse_args(argv)
    print(json.dumps(score_and_audit(args.results, require_heldout=not args.allow_calibration), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
