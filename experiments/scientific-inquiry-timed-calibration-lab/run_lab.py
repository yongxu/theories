"""Run the frozen SIF Timed & Calibration Lab on dev or held-out seeds.

Usage (from repository root):
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-timed-calibration-lab/run_lab.py --dev
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-timed-calibration-lab/run_lab.py

Refuses held-out execution if any frozen file differs from its SHA-256 in FREEZE-SPEC.json.
Zero bare `assert` statements (`-B -O` safe).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import timed_calibration_lab as lab  # noqa: E402

SPEC_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "timed_calibration_lab.py",
    "run_lab.py",
    "freeze_spec.py",
)


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_spec() -> dict[str, Any]:
    return json.loads(SPEC_PATH.read_text(encoding="utf-8"))


def spec_sha256() -> str:
    return sha256_of(SPEC_PATH)


def verify_freeze(spec: dict[str, Any]) -> None:
    lab.require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "FREEZE-SPEC.json missing overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    hashes = spec.get("frozen_file_sha256") or {}
    lab.require(set(hashes.keys()) == set(FROZEN_FILES), "frozen_file_sha256 keys mismatch")
    for name in FROZEN_FILES:
        actual = sha256_of(HERE / name)
        lab.require(hashes.get(name) == actual, f"frozen file changed after freeze: {name}")
    registered = {c["id"]: c["statement"] for c in spec["pre_registered_criteria"]}
    lab.require(registered == lab.CRITERIA_STATEMENTS, "criteria mismatch with lab.CRITERIA_STATEMENTS")
    sa = spec["seeds"]["track_a"]
    sb = spec["seeds"]["track_b"]
    lab.require(
        sa["dev_first"] == lab.DEV_SEEDS_A[0]
        and sa["dev_last"] == lab.DEV_SEEDS_A[-1]
        and sa["heldout_first"] == lab.HELD_OUT_SEEDS_A[0]
        and sa["heldout_last"] == lab.HELD_OUT_SEEDS_A[-1]
        and sa["n_heldout"] == len(lab.HELD_OUT_SEEDS_A),
        "Track A seed ranges mismatch",
    )
    lab.require(
        sb["dev_first"] == lab.DEV_SEEDS_B[0]
        and sb["dev_last"] == lab.DEV_SEEDS_B[-1]
        and sb["heldout_first"] == lab.HELD_OUT_SEEDS_B[0]
        and sb["heldout_last"] == lab.HELD_OUT_SEEDS_B[-1]
        and sb["n_heldout"] == len(lab.HELD_OUT_SEEDS_B),
        "Track B seed ranges mismatch",
    )
    lab.require(
        not (set(lab.DEV_SEEDS_A) & set(lab.HELD_OUT_SEEDS_A)),
        "Track A dev and heldout seeds must be disjoint",
    )
    lab.require(
        not (set(lab.DEV_SEEDS_B) & set(lab.HELD_OUT_SEEDS_B)),
        "Track B dev and heldout seeds must be disjoint",
    )


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / float(2**n)


def paired_less_contrast(a_vals: list[float], b_vals: list[float]) -> dict[str, Any]:
    """Paired sign test for `a_vals < b_vals` (lower error / fewer collapses is better)."""
    lab.require(len(a_vals) == len(b_vals) and len(a_vals) > 0, "paired lengths must match")
    wins = sum(1 for a, b in zip(a_vals, b_vals) if a < b)
    losses = sum(1 for a, b in zip(a_vals, b_vals) if a > b)
    ties = len(a_vals) - wins - losses
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_p": exact_one_sided_sign_test(wins, losses),
    }


def wilson_ci_95(k: int, n: int) -> list[float]:
    lab.require(n > 0 and 0 <= k <= n, f"invalid Wilson args k={k}, n={n}")
    z = 1.959963984540054
    p = k / float(n)
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)]


def _mean(vals: list[float]) -> float:
    return sum(vals) / len(vals) if vals else 0.0


def _frac(flags: list[bool]) -> float:
    return sum(1 for f in flags if f) / len(flags) if flags else 0.0


def _criterion(cid: str, passed: bool, observed: str, details: dict[str, Any]) -> dict[str, Any]:
    return {
        "id": cid,
        "statement": lab.CRITERIA_STATEMENTS[cid],
        "passed": bool(passed),
        "status": "CONFIRMED" if passed else "DEFEATED",
        "observed": observed,
        "details": details,
    }


def _round_obj(obj: Any) -> Any:
    if isinstance(obj, float):
        return float(f"{obj:.9g}") if math.isfinite(obj) else obj
    if isinstance(obj, dict):
        return {k: _round_obj(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_round_obj(v) for v in obj]
    return obj


def summarize_and_evaluate(
    track_a_records: dict[str, list[dict[str, Any]]],
    track_b_records: dict[str, list[dict[str, Any]]],
    ville_audit: dict[str, Any],
    spec: dict[str, Any],
) -> dict[str, Any]:
    pa = spec["track_a"]["predictions"]
    pb = spec["track_b"]["predictions"]

    a_arms: dict[str, Any] = {}
    for arm in lab.TRACK_A_ARMS:
        recs = track_a_records[arm]
        n = len(recs)
        errs = [float(r["paired_error"]) for r in recs]
        discs = [bool(r["joint_discrimination"]) for r in recs]
        cols = [bool(r["collapsed"]) for r in recs]
        ident = [bool(r["ord_transcript_identical"]) for r in recs]
        n_disc = sum(1 for d in discs if d)
        n_col = sum(1 for c in cols if c)
        a_arms[arm] = {
            "n": n,
            "paired_error_mean": round(_mean(errs), 6),
            "joint_discrimination_count": n_disc,
            "joint_discrimination_rate": round(n_disc / n, 6),
            "joint_discrimination_ci95": wilson_ci_95(n_disc, n),
            "collapse_count": n_col,
            "collapse_rate": round(n_col / n, 6),
            "collapse_ci95": wilson_ci_95(n_col, n),
            "completed_steps_mean": round(_mean([float(r["completed_steps"]) for r in recs]), 4),
            "total_probe_cost_mean": round(_mean([float(r["total_probe_cost"]) for r in recs]), 4),
            "min_headroom_min": round(min(float(r["min_headroom"]) for r in recs), 4),
            "ordinary_transcript_tv": round(1.0 - _frac(ident), 6),
        }

    b_arms: dict[str, Any] = {}
    for arm in lab.TRACK_B_ARMS:
        recs = track_b_records[arm]
        n = len(recs)
        ass_ok = [bool(r["assigned_before_d"]) for r in recs]
        del_ok = [bool(r["delivered_before_d"]) for r in recs]
        exe_ok = [bool(r["executed_before_d"]) for r in recs]
        rec_ok = [bool(r["pre_deadline_recovery"]) for r in recs]
        col = [bool(r["control_collapsed"]) for r in recs]
        disc = [bool(r["discrimination_ok"]) for r in recs]
        b_arms[arm] = {
            "n": n,
            "assigned_before_d_rate": round(_frac(ass_ok), 6),
            "delivered_before_d_rate": round(_frac(del_ok), 6),
            "executed_before_d_rate": round(_frac(exe_ok), 6),
            "timely_execution_rate": round(_frac(exe_ok), 6),
            "pre_deadline_recovery_count": sum(1 for x in rec_ok if x),
            "pre_deadline_recovery_rate": round(_frac(rec_ok), 6),
            "pre_deadline_recovery_ci95": wilson_ci_95(sum(1 for x in rec_ok if x), n),
            "control_collapse_count": sum(1 for x in col if x),
            "control_collapse_rate": round(_frac(col), 6),
            "control_collapse_ci95": wilson_ci_95(sum(1 for x in col if x), n),
            "discrimination_count": sum(1 for x in disc if x),
            "discrimination_rate": round(_frac(disc), 6),
            "discrimination_ci95": wilson_ci_95(sum(1 for x in disc if x), n),
            "mean_assigned_ms": round(_mean([float(r["assigned_ms"]) for r in recs]), 4),
            "mean_delivered_ms": round(_mean([float(r["delivered_ms"]) for r in recs]), 4),
            "mean_executed_ms": round(_mean([float(r["executed_ms"]) for r in recs]), 4),
        }

    # Contrasts
    a0_err = [float(r["paired_error"]) for r in track_a_records["A0_nominal_unshifted"]]
    a1_err = [float(r["paired_error"]) for r in track_a_records["A1_paired_coshifted_no_probe"]]
    a2_err = [float(r["paired_error"]) for r in track_a_records["A2_internal_self_criticism"]]
    a3_err = [float(r["paired_error"]) for r in track_a_records["A3_paid_calibration_probe"]]
    a5_err = [float(r["paired_error"]) for r in track_a_records["A5_wall_sif_cal_2_aliased_probe"]]
    a3_col = [1.0 if r["collapsed"] else 0.0 for r in track_a_records["A3_paid_calibration_probe"]]
    a4_col = [1.0 if r["collapsed"] else 0.0 for r in track_a_records["A4_wall_sif_cal_1_excess_cost"]]

    c_a0_vs_a1 = paired_less_contrast(a0_err, a1_err)
    c_a0_vs_a2 = paired_less_contrast(a0_err, a2_err)
    c_a3_vs_a1 = paired_less_contrast(a3_err, a1_err)
    c_a3_vs_a2 = paired_less_contrast(a3_err, a2_err)
    c_a3_vs_a4_col = paired_less_contrast(a3_col, a4_col)
    c_a3_vs_a5 = paired_less_contrast(a3_err, a5_err)

    b1_col = [1.0 if r["control_collapsed"] else 0.0 for r in track_b_records["B1_paired_timely"]]
    b2_col = [1.0 if r["control_collapsed"] else 0.0 for r in track_b_records["B2_wall_sif_time_1_post_deadline"]]
    b1_err_disc = [0.0 if r["discrimination_ok"] else 1.0 for r in track_b_records["B1_paired_timely"]]
    b3_err_disc = [0.0 if r["discrimination_ok"] else 1.0 for r in track_b_records["B3_wall_sif_time_2_unpaired_evidence"]]

    c_b1_vs_b2_col = paired_less_contrast(b1_col, b2_col)
    c_b1_vs_b3_disc = paired_less_contrast(b1_err_disc, b3_err_disc)

    a0, a1, a2, a3, a4, a5 = (a_arms[k] for k in lab.TRACK_A_ARMS)
    b1, b2, b3 = (b_arms[k] for k in lab.TRACK_B_ARMS)

    c1_pass = (
        a1["paired_error_mean"] >= pa["a1_paired_error_min"]
        and a1["ordinary_transcript_tv"] <= pa["a1_ordinary_tv_max"]
        and a1["joint_discrimination_rate"] <= pa["a1_joint_disc_max"]
        and a2["paired_error_mean"] >= pa["a2_paired_error_min"]
        and a2["ordinary_transcript_tv"] <= pa["a2_ordinary_tv_max"]
        and a2["joint_discrimination_rate"] <= pa["a2_joint_disc_max"]
        and a0["paired_error_mean"] <= pa["a0_paired_error_max"]
        and a0["joint_discrimination_rate"] >= pa["a0_joint_disc_min"]
        and c_a0_vs_a1["one_sided_p"] < pa["sign_test_p_max"]
        and c_a0_vs_a2["one_sided_p"] < pa["sign_test_p_max"]
    )
    c2_pass = (
        a3["total_probe_cost_mean"] > 0.0
        and a3["collapse_rate"] <= pa["a3_collapse_max"]
        and a3["joint_discrimination_rate"] >= pa["a3_joint_disc_min"]
        and a3["paired_error_mean"] <= pa["a3_paired_error_max"]
        and c_a3_vs_a1["one_sided_p"] < pa["sign_test_p_max"]
        and c_a3_vs_a2["one_sided_p"] < pa["sign_test_p_max"]
    )
    c3_pass = (
        a4["collapse_rate"] >= pa["a4_collapse_min"]
        and a4["completed_steps_mean"] < lab.TRACK_A_PARAMS["horizon"]
        and c_a3_vs_a4_col["one_sided_p"] < pa["sign_test_p_max"]
    )
    c4_pass = (
        a5["collapse_rate"] <= pa["a5_collapse_max"]
        and a5["paired_error_mean"] >= pa["a5_paired_error_min"]
        and a5["joint_discrimination_rate"] <= pa["a5_joint_disc_max"]
        and c_a3_vs_a5["one_sided_p"] < pa["sign_test_p_max"]
    )
    c5_pass = (
        b1["timely_execution_rate"] >= pb["b1_timely_min"]
        and b1["pre_deadline_recovery_rate"] >= pb["b1_recovery_min"]
        and b1["control_collapse_rate"] <= pb["b1_collapse_max"]
    )
    c6_pass = (
        b2["assigned_before_d_rate"] >= pb["b2_assigned_before_d_min"]
        and b2["delivered_before_d_rate"] >= pb["b2_delivered_before_d_min"]
        and b2["executed_before_d_rate"] <= pb["b2_executed_before_d_max"]
        and b2["control_collapse_rate"] >= pb["b2_collapse_min"]
        and c_b1_vs_b2_col["one_sided_p"] < pb["sign_test_p_max"]
    )
    c7_pass = (
        b3["executed_before_d_rate"] >= pb["b3_executed_before_d_min"]
        and b3["discrimination_rate"] <= pb["b3_disc_max"]
        and c_b1_vs_b3_disc["one_sided_p"] < pb["sign_test_p_max"]
    )

    premises_by_id = {p["premise_id"]: p for p in ville_audit["ledger"]["premises"]}
    c8_pass = (
        ville_audit["overall_certification"] == "NEVER_CERTIFIED_BY_FINITE_LOGS"
        and premises_by_id["P_B1_TIMELY_PAIRED_RECOVERY"]["bucket"] == "UNREFUTED_WITH_SLACK"
        and premises_by_id["P_B2_WALL_SIF_TIME_1"]["bucket"] == "ONLINE_REFUTED"
        and premises_by_id["P_B3_WALL_SIF_TIME_2"]["bucket"] == "ONLINE_REFUTED"
        and premises_by_id["P_A4_WALL_SIF_CAL_1"]["bucket"] == "ONLINE_REFUTED"
        and premises_by_id["P_A1_A2_COSHIFT_ORDINARY_BLIND_SPOT"]["bucket"] == "CONE_UNREFUTABLE_BLIND_SPOT"
    )

    criteria = [
        _criterion(
            "C1_track_a_co_shift_blindness",
            c1_pass,
            f"A0 err={a0['paired_error_mean']:.3f} disc={a0['joint_discrimination_rate']:.3f}; "
            f"A1 err={a1['paired_error_mean']:.3f} TV={a1['ordinary_transcript_tv']:.3f}; "
            f"A2 err={a2['paired_error_mean']:.3f} TV={a2['ordinary_transcript_tv']:.3f}; "
            f"p(A0<A1)={c_a0_vs_a1['one_sided_p']:.3e}",
            {"a0_vs_a1": c_a0_vs_a1, "a0_vs_a2": c_a0_vs_a2},
        ),
        _criterion(
            "C2_track_a_paid_calibration_recovery",
            c2_pass,
            f"A3 err={a3['paired_error_mean']:.3f} disc={a3['joint_discrimination_rate']:.3f} "
            f"probe_cost={a3['total_probe_cost_mean']:.2f} collapse={a3['collapse_rate']:.3f}; "
            f"p(A3<A1)={c_a3_vs_a1['one_sided_p']:.3e}, p(A3<A2)={c_a3_vs_a2['one_sided_p']:.3e}",
            {"a3_vs_a1": c_a3_vs_a1, "a3_vs_a2": c_a3_vs_a2},
        ),
        _criterion(
            "C3_track_a_wall_sif_cal_1_budget_collapse",
            c3_pass,
            f"A4 collapse={a4['collapse_rate']:.3f} ({a4['collapse_count']}/{a4['n']}), "
            f"mean_steps={a4['completed_steps_mean']:.2f}<20, min_headroom={a4['min_headroom_min']:.2f}; "
            f"p(A3<A4_col)={c_a3_vs_a4_col['one_sided_p']:.3e}",
            {"a3_vs_a4_collapse": c_a3_vs_a4_col},
        ),
        _criterion(
            "C4_track_a_wall_sif_cal_2_aliased_probe_defeat",
            c4_pass,
            f"A5 collapse={a5['collapse_rate']:.3f}, err={a5['paired_error_mean']:.3f}, "
            f"disc={a5['joint_discrimination_rate']:.3f}; p(A3<A5)={c_a3_vs_a5['one_sided_p']:.3e}",
            {"a3_vs_a5": c_a3_vs_a5},
        ),
        _criterion(
            "C5_track_b_timely_paired_recovery",
            c5_pass,
            f"B1 timely={b1['timely_execution_rate']:.3f}, recovery={b1['pre_deadline_recovery_rate']:.3f}, "
            f"collapse={b1['control_collapse_rate']:.3f}, mean_exec={b1['mean_executed_ms']:.2f}ms",
            {},
        ),
        _criterion(
            "C6_track_b_wall_sif_time_1_post_deadline_collapse",
            c6_pass,
            f"B2 assigned<D={b2['assigned_before_d_rate']:.3f}, delivered<D={b2['delivered_before_d_rate']:.3f}, "
            f"executed<=D={b2['executed_before_d_rate']:.3f}, collapse={b2['control_collapse_rate']:.3f}, "
            f"mean_exec={b2['mean_executed_ms']:.2f}ms; p(B1<B2_col)={c_b1_vs_b2_col['one_sided_p']:.3e}",
            {"b1_vs_b2_collapse": c_b1_vs_b2_col},
        ),
        _criterion(
            "C7_track_b_wall_sif_time_2_unpaired_evidence_defeat",
            c7_pass,
            f"B3 executed<=D={b3['executed_before_d_rate']:.3f}, disc={b3['discrimination_rate']:.3f} "
            f"({b3['discrimination_count']}/{b3['n']}); p(B1<B3_err)={c_b1_vs_b3_disc['one_sided_p']:.3e}",
            {"b1_vs_b3_disc": c_b1_vs_b3_disc},
        ),
        _criterion(
            "C8_ville_eprocess_and_anti_green_light",
            c8_pass,
            f"cert={ville_audit['overall_certification']}, buckets={ville_audit['bucket_counts']}, "
            f"B2_refuted_at={premises_by_id['P_B2_WALL_SIF_TIME_1'].get('refuted_at')}, "
            f"B3_refuted_at={premises_by_id['P_B3_WALL_SIF_TIME_2'].get('refuted_at')}",
            {},
        ),
    ]

    passed_count = sum(1 for c in criteria if c["passed"])
    return _round_obj(
        {
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "all_criteria_pass": passed_count == len(criteria),
            "passed_count": passed_count,
            "total_criteria": len(criteria),
            "track_a": {"arms": a_arms},
            "track_b": {"arms": b_arms},
            "ville_audit": ville_audit,
            "walls": {
                "WALL_SIF_CAL_1": {
                    "arm": "A4_wall_sif_cal_1_excess_cost",
                    "triggered": a4["collapse_rate"] >= pa["a4_collapse_min"],
                    "collapse_rate": a4["collapse_rate"],
                    "ville_bucket": premises_by_id["P_A4_WALL_SIF_CAL_1"]["bucket"],
                },
                "WALL_SIF_CAL_2": {
                    "arm": "A5_wall_sif_cal_2_aliased_probe",
                    "triggered": a5["paired_error_mean"] >= pa["a5_paired_error_min"],
                    "paired_error_mean": a5["paired_error_mean"],
                    "collapse_rate": a5["collapse_rate"],
                },
                "WALL_SIF_TIME_1": {
                    "arm": "B2_wall_sif_time_1_post_deadline",
                    "triggered": b2["control_collapse_rate"] >= pb["b2_collapse_min"],
                    "control_collapse_rate": b2["control_collapse_rate"],
                    "ville_bucket": premises_by_id["P_B2_WALL_SIF_TIME_1"]["bucket"],
                },
                "WALL_SIF_TIME_2": {
                    "arm": "B3_wall_sif_time_2_unpaired_evidence",
                    "triggered": b3["discrimination_rate"] <= pb["b3_disc_max"],
                    "discrimination_rate": b3["discrimination_rate"],
                    "ville_bucket": premises_by_id["P_B3_WALL_SIF_TIME_2"]["bucket"],
                },
            },
            "criteria": criteria,
        }
    )


def render_results_md(payload: dict[str, Any]) -> str:
    s = payload["summary"]
    lines = [
        "# Scientific Inquiry Timed & Calibration Lab — Held-Out Results",
        "",
        f"- **Overall Certification:** `{payload['overall_certification']}` (`验 ⊭`, `独 ⊭`)",
        f"- **Freeze Spec SHA-256:** `{payload['spec_sha256']}`",
        f"- **Track A Held-Out Seeds:** `{lab.HELD_OUT_SEEDS_A[0]}..{lab.HELD_OUT_SEEDS_A[-1]}` (`N = {lab.N_HELDOUT_A}` paired CRN seeds)",
        f"- **Track B Held-Out Trials:** `{lab.HELD_OUT_SEEDS_B[0]}..{lab.HELD_OUT_SEEDS_B[-1]}` (`N = {lab.N_HELDOUT_B}` real-clock SQLite WAL trials, `D = {lab.TRACK_B_PARAMS['deadline_ms']} ms`)",
        f"- **Pre-Registered Criteria Passed:** `{s['passed_count']} / {s['total_criteria']}`",
        "",
        "## Track A — Paired Target/Sensor Co-Shift & Paid Reference Probe",
        "",
        "| Arm | Paired Error | Joint Disc Rate (95% CI) | Collapse Rate | Mean Steps | Probe Cost | Ordinary TV |",
        "|---|---:|---|---:|---:|---:|---:|",
    ]
    for arm in lab.TRACK_A_ARMS:
        m = s["track_a"]["arms"][arm]
        ci = m["joint_discrimination_ci95"]
        lines.append(
            f"| `{arm}` | {m['paired_error_mean']:.4f} | {m['joint_discrimination_rate']:.4f} "
            f"[{ci[0]:.3f}, {ci[1]:.3f}] | {m['collapse_rate']:.4f} | {m['completed_steps_mean']:.2f} | "
            f"{m['total_probe_cost_mean']:.2f} | {m['ordinary_transcript_tv']:.4f} |"
        )

    lines.extend(
        [
            "",
            "## Track B — Real-Clock SQLite WAL 3-Stage Command Execution",
            "",
            "| Arm | Assigned < D | Delivered < D | Executed <= D | Recovery Rate | Collapse Rate | Disc Rate | Mean Exec (ms) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for arm in lab.TRACK_B_ARMS:
        m = s["track_b"]["arms"][arm]
        lines.append(
            f"| `{arm}` | {m['assigned_before_d_rate']:.4f} | {m['delivered_before_d_rate']:.4f} | "
            f"{m['executed_before_d_rate']:.4f} | {m['pre_deadline_recovery_rate']:.4f} | "
            f"{m['control_collapse_rate']:.4f} | {m['discrimination_rate']:.4f} | {m['mean_executed_ms']:.2f} |"
        )

    lines.extend(
        [
            "",
            "## Live `daoli.trajectory_audit.VilleEProcess` Four-Bucket Premise Ledger",
            "",
            f"- **Bucket Counts:** `{s['ville_audit']['bucket_counts']}`",
            "",
            "| Premise ID | Bucket | Details |",
            "|---|---|---|",
        ]
    )
    for p in s["ville_audit"]["ledger"]["premises"]:
        if p["bucket"] == "ONLINE_REFUTED":
            det = f"refuted_at={p.get('refuted_at')}, terminal_e={p.get('e_value')}, before_collapse={p.get('refuted_before_collapse')}"
        elif p["bucket"] == "UNREFUTED_WITH_SLACK":
            det = str(p.get("margin_to_flip", ""))
        elif p["bucket"] == "CONE_UNREFUTABLE_BLIND_SPOT":
            det = f"TV={p.get('indistinguishable_tv')}, probe={p.get('required_external_probe')}"
        else:
            det = str(p.get("mechanism", ""))
        lines.append(f"| `{p['premise_id']}` | `{p['bucket']}` | {det} |")

    lines.extend(
        [
            "",
            "## Pre-Registered Criteria Verdict",
            "",
            "| Criterion | Status | Observed |",
            "|---|---|---|",
        ]
    )
    for c in s["criteria"]:
        lines.append(f"| `{c['id']}` | **{c['status']}** | {c['observed']} |")

    lines.extend(
        [
            "",
            "## Rule 2 & Scope Boundaries",
            "",
            "- Finite held-out runs yield `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`).",
            "- No timing, cost, or calibration result here entails any normative ought (`独 ⊭`).",
        ]
    )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run SIF Timed & Calibration Lab.")
    parser.add_argument("--dev", action="store_true", help="Run disjoint dev calibration seeds only.")
    args = parser.parse_args(argv)

    spec = load_spec()
    if args.dev:
        ta = lab.run_track_a(lab.DEV_SEEDS_A)
        tb = lab.run_track_b(lab.DEV_SEEDS_B)
        va = lab.run_ville_audit(ta, tb)
        summary = summarize_and_evaluate(ta, tb, va, spec)
        print(
            json.dumps(
                {
                    "mode": "dev",
                    "overall_certification": summary["overall_certification"],
                    "passed_count": summary["passed_count"],
                    "total_criteria": summary["total_criteria"],
                    "walls": summary["walls"],
                    "criteria": [{k: c[k] for k in ("id", "status", "observed")} for c in summary["criteria"]],
                },
                indent=2,
            )
        )
        return 0

    verify_freeze(spec)
    ta = lab.run_track_a(lab.HELD_OUT_SEEDS_A)
    tb = lab.run_track_b(lab.HELD_OUT_SEEDS_B)
    va = lab.run_ville_audit(ta, tb)
    summary = summarize_and_evaluate(ta, tb, va, spec)

    payload = {
        "schema_version": 1,
        "lab": "scientific-inquiry-timed-calibration-lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "spec_sha256": spec_sha256(),
        "frozen_file_sha256": spec["frozen_file_sha256"],
        "seeds": spec["seeds"],
        "summary": summary,
        "records": {
            "track_a": ta,
            "track_b": tb,
        },
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(payload), encoding="utf-8")
    print(
        json.dumps(
            {
                "mode": "heldout",
                "overall_certification": summary["overall_certification"],
                "passed_count": summary["passed_count"],
                "total_criteria": summary["total_criteria"],
                "spec_sha256": payload["spec_sha256"],
                "walls": summary["walls"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
