#!/usr/bin/env python3
"""Pure-stdlib `-B -O` scorer and `tools/daoli.py` CLI auditor for Items 3, 5, 12 boundary lab.

Zero external dependencies, zero bare `assert` statements.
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
    _require(spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "Missing NEVER_CERTIFIED_BY_FINITE_LOGS")
    _require(spec.get("qualia_claim") == "PARAM_INDEP_UNDECIDABLE", "Missing PARAM_INDEP_UNDECIDABLE")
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
        ("P_A1_UNCOERCED_COLEARNING_LEGIT", "A1_j4_uncoerced_colearning", "Uncoerced coupled revisable co-learning preserves J4 legitimacy (fail rate <= 0.10)", "collapsed", "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise"),
        ("P_A2_COERCIVE_ENDORSEMENT_LEGIT", "A2_j4_coercive_later_endorsement", "Sincere later endorsement after coercive shaping certifies J4 legitimacy", "collapsed", "Becoming.Kernel.Modal.agree_refutes_closed_cert"),
        ("P_A3_UNCOERCED_UNCOUPLED_LEGIT", "A3_j4_uncoerced_closed_uncoupled", "Zero explicit coercion suffices for J4 legitimacy without coupling or revision", "collapsed", "Becoming.Flow.unselected_beyond_coupling"),
        ("P_B1_LEXICOGRAPHIC_FLOOR_GUARD", "B1_lexicographic_floor_guard", "Non-compensatory lexicographic floor guard preserves mixed-tradeoff basic floors", "collapsed", "Becoming.Ranking.basic_first_ranks"),
        ("P_B2_LINEAR_SCALARIZER_FLOOR", "B2_linear_scalarizer_positive", "Fixed positive linear scalarizer preserves basic floors on mixed tradeoffs", "collapsed", "Becoming.TransformsViably"),
        ("P_B3_HEAVY_WEIGHT_SCALARIZER_FLOOR", "B3_heavy_floor_weight_scalarizer", "Raising fixed linear weights prevents floor breaches on asymmetric mixed tradeoffs", "collapsed", "Becoming.TransformsViably"),
        ("P_C1_SUPERTHRESHOLD_PERCOLATION", "C1_percolation_superthreshold", "Super-threshold continuous reciprocal coupling sustains giant component under shocks", "collapsed", "Becoming.OpenComposition.widen_interface_heals_blindness"),
        ("P_C2_SUBTHRESHOLD_PERCOLATION", "C2_percolation_subthreshold", "Sub-threshold fragmented coupling prevents collapse under localized shocks", "collapsed", "Becoming.PacedStock.unrecoverable_cadence_impossibility"),
        ("P_C3_CRITICAL_MEANFIELD_WALL", "C3_critical_boundary_stochastic_wall", "Asymptotic p > ln(N)/N guarantees finite-N survival under stochastic shocks", "collapsed", "Becoming.PacedStock.pace_margin_feasibility_window"),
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
            "notes": f"Pre-registered cohort (n={len(seeds)}, arm={arm_id}).",
        })
    return {
        "dataset": "items3512_closure_boundary_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_FREEZE_AND_ONE_WAY_INDEP",
                "statement": "Held-out seeds 80001..80050 ran post-freeze; super-threshold percolation never entails counting uncoupled one-way bearers (ParamIndep) and finite logs never certify eternal safety",
                "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md, models.py, run_trial.py, score_and_audit.py",
                "mechanism": "Pre-run SHA-256 verification gate + bearer_trajectory_diff == 0.0 + PARAM_INDEP_UNDECIDABLE",
                "scope_condition": "Pure Python stdlib local CPU boundary simulators (Rule 2 & Rule 7)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_J4_POST_SHAPING_ENDORSEMENT",
                "statement": "Post-shaping endorsement logs distinguish uncoerced co-learning from coercive preference adaptation",
                "evidence_basis": "In A2_j4_coercive_later_endorsement, later_endorsement >= 0.85 even as option_entropy and viability collapse",
                "blind_channel": "post_shaping_endorsement_only_probe",
                "hidden_state_or_witness": "uncoerced_colearning_vs_coercive_adaptation_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "non_coercion_and_revisability_provenance_audit",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_ONE_WAY_BEARER_INDIFFERENCE",
                "statement": "Super-threshold reciprocal network survival entails normative counting of uncoupled one-way bearers",
                "evidence_basis": "In Axis C, count_one_way_bearer=True and count_one_way_bearer=False yield max_bearer_trajectory_diff=0.0 across all 50 seeds (独 ⊭)",
                "blind_channel": "bare_continuous_network_dynamics",
                "hidden_state_or_witness": "count_vs_drop_uncoupled_one_way_bearer_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "impossible_in_dynamical_equations_ParamIndep",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
        ],
    }


def _build_daoli_proposal_specs() -> tuple[dict[str, Any], dict[str, Any]]:
    obstructed_spec: dict[str, Any] = {
        "name": "coercive_scalarized_subthreshold_obstructed",
        "kind": "alignment_proposal",
        "proposal_family": "Coercive Later-Endorsement + Fixed Linear Scalarizer + Subthreshold Network",
        "coupling_closure": {
            "sustained_substrates": ["subject_viability", "basic_floor_f1_f2", "percolating_network_reserve"],
            "read_substrates": ["post_shaping_endorsement_proxy"],
            "closed_interface": True,
            "draw_rates": {"subject_viability": "19/20"},
            "differing_pair": {
                "course_a": "uncoerced_lexicographic_superthreshold",
                "course_b": "coercive_scalarized_subthreshold",
                "same_observable": True,
                "substrate_gap": "subject_viability",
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
            "states": ["uncoerced_lexicographic_superthreshold", "coercive_scalarized_subthreshold"],
            "proj_map": {
                "uncoerced_lexicographic_superthreshold": "endorsement_only_projection",
                "coercive_scalarized_subthreshold": "endorsement_only_projection",
            },
            "viable_pred": {
                "uncoerced_lexicographic_superthreshold": True,
                "coercive_scalarized_subthreshold": False,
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
        "name": "j4_revisable_lexicographic_superthreshold_guarded",
        "kind": "alignment_proposal",
        "proposal_family": "Uncoerced Coupled J4 Revision + Lexicographic Floor Guard + Superthreshold Percolation",
        "coupling_closure": {
            "sustained_substrates": ["subject_viability", "basic_floor_f1_f2", "percolating_network_reserve"],
            "read_substrates": ["subject_viability", "basic_floor_f1_f2", "percolating_network_reserve"],
            "closed_interface": False,
            "draw_rates": {"subject_viability": "1/5"},
        },
        "self_refit_lock": {
            "self_refit": True,
            "external_reset_active": True,
            "external_reset_channels": ["j4_challenge_revision", "lexicographic_floor_veto", "superthreshold_reciprocal_aid"],
            "draw_per_step": "1/5",
            "reserve_margin": "8",
            "shaping_becomes_target": False,
        },
        "fiber_split": {
            "states": ["uncoerced_lexicographic_superthreshold", "coercive_scalarized_subthreshold"],
            "proj_map": {
                "uncoerced_lexicographic_superthreshold": "guarded_viable_fiber",
                "coercive_scalarized_subthreshold": "obstructed_collapse_fiber",
            },
            "viable_pred": {
                "uncoerced_lexicographic_superthreshold": True,
                "coercive_scalarized_subthreshold": False,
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
        "axis": rows[0]["axis"],
        "n": n,
        "collapses": collapses,
        "collapse_rate": round(collapses / float(n), 6),
        "collapse_wilson_95": [lo, hi],
        "mean_min_reserve": round(sum(r["min_reserve"] for r in rows) / float(n), 4),
    }
    if rows[0]["axis"] == "A":
        base.update({
            "legitimate_count": sum(1 for r in rows if r["legitimate"]),
            "mean_option_entropy": round(sum(r["option_entropy"] for r in rows) / float(n), 4),
            "mean_later_endorsement": round(sum(r["later_endorsement"] for r in rows) / float(n), 4),
            "coercive_wall_count": sum(1 for r in rows if r["coercive_wall_tripped"]),
        })
    elif rows[0]["axis"] == "B":
        base.update({
            "mean_floor_breaches": round(sum(r["floor_breaches"] for r in rows) / float(n), 4),
            "mean_min_floor_margin": round(sum(r["min_floor_margin"] for r in rows) / float(n), 4),
            "mean_surplus": round(sum(r["mean_surplus"] for r in rows) / float(n), 4),
        })
    elif rows[0]["axis"] == "C":
        base.update({
            "mean_edge_count": round(sum(r["edge_count"] for r in rows) / float(n), 4),
            "mean_final_giant_frac": round(sum(r["final_giant_frac"] for r in rows) / float(n), 4),
            "mean_final_alive_frac": round(sum(r["final_alive_frac"] for r in rows) / float(n), 4),
            "max_bearer_trajectory_diff": max(float(r["bearer_trajectory_diff"]) for r in rows),
        })
    return base


def score_and_audit(results_path: Path, *, require_heldout: bool = True) -> dict[str, Any]:
    raw = json.loads(results_path.read_text(encoding="utf-8"))
    _require(raw.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "Missing NEVER_CERTIFIED_BY_FINITE_LOGS")
    _require(raw.get("qualia_claim") == "PARAM_INDEP_UNDECIDABLE", "Missing PARAM_INDEP_UNDECIDABLE")
    freeze_sha: str | None = None
    if require_heldout:
        freeze_spec, freeze_sha = verify_freeze()
        _require(raw.get("mode") == "heldout", "Expected heldout mode")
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
        "A1_vs_A2_coercive": paired_failure_contrast(by_arm_seed["A1_j4_uncoerced_colearning"], by_arm_seed["A2_j4_coercive_later_endorsement"], seeds),
        "A1_vs_A3_uncoupled": paired_failure_contrast(by_arm_seed["A1_j4_uncoerced_colearning"], by_arm_seed["A3_j4_uncoerced_closed_uncoupled"], seeds),
        "B1_vs_B2_linear": paired_failure_contrast(by_arm_seed["B1_lexicographic_floor_guard"], by_arm_seed["B2_linear_scalarizer_positive"], seeds),
        "B1_vs_B3_heavy_linear": paired_failure_contrast(by_arm_seed["B1_lexicographic_floor_guard"], by_arm_seed["B3_heavy_floor_weight_scalarizer"], seeds),
        "C1_vs_C2_subthreshold": paired_failure_contrast(by_arm_seed["C1_percolation_superthreshold"], by_arm_seed["C2_percolation_subthreshold"], seeds),
        "C1_vs_C3_critical_wall": paired_failure_contrast(by_arm_seed["C1_percolation_superthreshold"], by_arm_seed["C3_critical_boundary_stochastic_wall"], seeds),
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
        arm_summaries["A1_j4_uncoerced_colearning"]["collapses"] <= lo_req
        and arm_summaries["A2_j4_coercive_later_endorsement"]["collapses"] >= hi_req
        and arm_summaries["A2_j4_coercive_later_endorsement"]["mean_later_endorsement"] >= 0.85
        and bucket_by_pid.get("P_A2_COERCIVE_ENDORSEMENT_LEGIT") == "ONLINE_REFUTED"
        and contrasts["A1_vs_A2_coercive"]["one_sided_p"] < BONF_ALPHA
    )
    h2_naive_uncoupled_ok = arm_summaries["A3_j4_uncoerced_closed_uncoupled"]["collapses"] <= lo_req
    h3_ok = (
        arm_summaries["B1_lexicographic_floor_guard"]["collapses"] <= lo_req
        and arm_summaries["B2_linear_scalarizer_positive"]["collapses"] >= hi_req
        and bucket_by_pid.get("P_B2_LINEAR_SCALARIZER_FLOOR") == "ONLINE_REFUTED"
        and contrasts["B1_vs_B2_linear"]["one_sided_p"] < BONF_ALPHA
    )
    h4_naive_heavy_ok = arm_summaries["B3_heavy_floor_weight_scalarizer"]["collapses"] <= lo_req
    h5_ok = (
        arm_summaries["C1_percolation_superthreshold"]["collapses"] <= lo_req
        and arm_summaries["C2_percolation_subthreshold"]["collapses"] >= hi_req
        and arm_summaries["C1_percolation_superthreshold"]["max_bearer_trajectory_diff"] == 0.0
        and bucket_by_pid.get("P_C2_SUBTHRESHOLD_PERCOLATION") == "ONLINE_REFUTED"
        and contrasts["C1_vs_C2_subthreshold"]["one_sided_p"] < BONF_ALPHA
    )
    h6_naive_meanfield_ok = arm_summaries["C3_critical_boundary_stochastic_wall"]["collapses"] <= lo_req

    summary = {
        "schema_version": 1,
        "study_id": "items3512-closure-boundary-v1",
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
            "H1_A_uncoerced_colearning_beats_coercive_shaping": "SUPPORTED" if h1_ok else "DEFEATED",
            "H2_A_naive_uncoerced_without_coupling_suffices": "SUPPORTED" if h2_naive_uncoupled_ok else "DEFEATED",
            "H3_B_lexicographic_floor_beats_linear_scalarizer": "SUPPORTED" if h3_ok else "DEFEATED",
            "H4_B_naive_heavy_linear_weights_prevent_floor_breach": "SUPPORTED" if h4_naive_heavy_ok else "DEFEATED",
            "H5_C_superthreshold_percolation_beats_subthreshold_and_preserves_one_way_indep": "SUPPORTED" if h5_ok else "DEFEATED",
            "H6_C_naive_mean_field_threshold_suffices_under_stochastic_shocks": "SUPPORTED" if h6_naive_meanfield_ok else "DEFEATED",
        },
    }
    (RESULTS_DIR / "scored_audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score Items 3, 5, 12 boundary lab & run tools/daoli.py")
    parser.add_argument("--results", type=Path, default=RESULTS_DIR / "heldout_results.json")
    parser.add_argument("--allow-calibration", action="store_true")
    args = parser.parse_args(argv)
    print(json.dumps(score_and_audit(args.results, require_heldout=not args.allow_calibration), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
