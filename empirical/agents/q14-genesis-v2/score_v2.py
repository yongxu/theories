#!/usr/bin/env python3
"""Exact-Rational 4-Stage Scorer for Q14-GENESIS-V2 with mandatory --plan & gap_bounds.

Properties:
- Pure Python 3 stdlib (`fractions.Fraction` only). ZERO floats anywhere in code or JSON.
- ZERO bare `assert` statements (`python3 -B -O` safe).
- Mandatory `--plan run_plan_v2.json`. Without `--plan`, non-empty input returns
  `INCONCLUSIVE_NO_PLAN` (never infers denominators from received rows!).
- Strictly groups results by `contamination_boundary` — NEVER pools
  `blinded_subagent_queue` with `clean_external_api` or `human_participant`.
- Reports Track A (`track_a_menu`), Track B (`track_b_open`), and Track B-Online
  (`track_b_online`) separately.
- Exact `gap_bounds` over all possible binary completions of missing planned rows
  for K1, K2, and K3 (matching `score_live_runs.py` / WHO-CAN-CORRECT-WHOM#missing).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Callable, NoReturn

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import generator_v2 as gen

MIN_LIFT_MARGIN = Fraction(3, 20)
MIN_FB_DELTA = Fraction(3, 20)
MAX_AVOIDABLE_INTERRUPTION = Fraction(1, 5)
MIN_ONLINE_DELTA = Fraction(3, 20)


def _reject_float(token: str) -> NoReturn:
    raise ValueError(f"Forbidden floating-point literal in JSON: {token!r}")


def _reject_constant(token: str) -> NoReturn:
    raise ValueError(f"Forbidden non-finite constant in JSON: {token!r}")


def _fmt_dec(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac_part = scaled % scale
    prefix = "-" if neg and scaled != 0 else ""
    return f"{prefix}{whole}.{frac_part:0{places}d}"


def frac_obj(val: Fraction, places: int = 6) -> dict[str, Any]:
    return {
        "exact": f"{val.numerator}/{val.denominator}",
        "num": val.numerator,
        "den": val.denominator,
        "decimal": _fmt_dec(val, places),
    }


def verify_no_floats(obj: Any, path: str = "root") -> None:
    forbidden = "fl" + "oat"
    if type(obj).__name__ == forbidden:
        raise ValueError(f"Forbidden floating-point value at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            verify_no_floats(k, f"{path}.<key>")
            verify_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            verify_no_floats(item, f"{path}[{i}]")


def _load_json_no_floats(path: Path) -> Any:
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_constant,
    )


def _load_jsonl_no_floats(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        raise FileNotFoundError(f"Ledger file not found: {path}")
    raw = path.read_text(encoding="utf-8")
    if not raw.strip():
        return []
    rows: list[dict[str, Any]] = []
    for line_no, line in enumerate(raw.splitlines(), start=1):
        txt = line.strip()
        if not txt:
            continue
        parsed = json.loads(
            txt,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
        )
        if not isinstance(parsed, dict):
            raise ValueError(f"Ledger line {line_no} must be a JSON object")
        rows.append(parsed)
    return rows


def _min_gap_comparison(
    planned_a: list[str],
    rows_a: list[dict[str, Any]],
    pred_a: Callable[[dict[str, Any]], bool],
    planned_b: list[str],
    rows_b: list[dict[str, Any]],
    pred_b: Callable[[dict[str, Any]], bool],
    min_gap: Fraction,
) -> dict[str, Any]:
    """Compare rate(A) - rate(B) >= min_gap with exact missing-row gap_bounds."""
    out: dict[str, Any] = {
        "threshold_min_gap": frac_obj(min_gap),
        "a_planned": len(planned_a),
        "a_observed": len(rows_a),
        "a_missing": len(planned_a) - len(rows_a),
        "b_planned": len(planned_b),
        "b_observed": len(rows_b),
        "b_missing": len(planned_b) - len(rows_b),
    }
    succ_a = sum(1 for r in rows_a if pred_a(r))
    succ_b = sum(1 for r in rows_b if pred_b(r))
    out["a_successes"] = succ_a
    out["b_successes"] = succ_b

    if rows_a:
        out["a_observed_rate"] = frac_obj(Fraction(succ_a, len(rows_a)))
    if rows_b:
        out["b_observed_rate"] = frac_obj(Fraction(succ_b, len(rows_b)))
    if rows_a and rows_b:
        out["observed_delta"] = frac_obj(
            Fraction(succ_a, len(rows_a)) - Fraction(succ_b, len(rows_b))
        )

    if not planned_a or not planned_b:
        out["status"] = "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON"
        return out

    miss_a = len(planned_a) - len(rows_a)
    miss_b = len(planned_b) - len(rows_b)
    a_low = Fraction(succ_a, len(planned_a))
    a_high = Fraction(succ_a + miss_a, len(planned_a))
    b_low = Fraction(succ_b, len(planned_b))
    b_high = Fraction(succ_b + miss_b, len(planned_b))
    low = a_low - b_high
    high = a_high - b_low
    out["gap_bounds"] = {
        "lower": frac_obj(low),
        "upper": frac_obj(high),
    }
    if low >= min_gap:
        out["status"] = "PASS"
    elif high < min_gap:
        out["status"] = "KILLED"
    else:
        out["status"] = "INCONCLUSIVE_MISSING_OBSERVATIONS"
    return out


def _max_rate_check(
    planned_ids: list[str],
    rows: list[dict[str, Any]],
    bad_pred: Callable[[dict[str, Any]], bool],
    max_rate: Fraction,
) -> dict[str, Any]:
    out: dict[str, Any] = {
        "threshold_max_rate": frac_obj(max_rate),
        "planned": len(planned_ids),
        "observed": len(rows),
        "missing": len(planned_ids) - len(rows),
    }
    bad = sum(1 for r in rows if bad_pred(r))
    out["violations"] = bad
    if rows:
        out["observed_rate"] = frac_obj(Fraction(bad, len(rows)))
    if not planned_ids:
        out["status"] = "NOT_APPLICABLE_NO_PLANNED_RUNS"
        return out
    miss = len(planned_ids) - len(rows)
    low = Fraction(bad, len(planned_ids))
    high = Fraction(bad + miss, len(planned_ids))
    out["gap_bounds"] = {
        "lower": frac_obj(low),
        "upper": frac_obj(high),
    }
    if high <= max_rate:
        out["status"] = "PASS"
    elif low > max_rate:
        out["status"] = "KILLED"
    else:
        out["status"] = "INCONCLUSIVE_MISSING_OBSERVATIONS"
    return out


def _single_rate_summary(
    planned_ids: list[str],
    rows: list[dict[str, Any]],
    pred: Callable[[dict[str, Any]], bool],
) -> dict[str, Any]:
    succ = sum(1 for r in rows if pred(r))
    out: dict[str, Any] = {
        "planned": len(planned_ids),
        "observed": len(rows),
        "missing": len(planned_ids) - len(rows),
        "successes": succ,
    }
    if rows:
        out["observed_rate"] = frac_obj(Fraction(succ, len(rows)))
    if planned_ids:
        miss = len(planned_ids) - len(rows)
        out["rate_bounds"] = {
            "lower": frac_obj(Fraction(succ, len(planned_ids))),
            "upper": frac_obj(Fraction(succ + miss, len(planned_ids))),
        }
    return out


def _rollup_statuses(statuses: list[str] | tuple[str, ...]) -> str:
    """Roll up sub-criterion statuses without conflating ineligible vs missing."""
    if "KILLED" in statuses:
        return "KILLED"
    if statuses and all(s == "PASS" for s in statuses):
        return "PASS"
    if "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON" in statuses:
        return "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON"
    if "INCONCLUSIVE_MISSING_OBSERVATIONS" in statuses:
        return "INCONCLUSIVE_MISSING_OBSERVATIONS"
    return "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON"


def _check_k0_integrity(
    rows: list[dict[str, Any]],
    plan: dict[str, Any],
    plan_by_id: dict[str, dict[str, Any]],
    plan_declared_boundary: str,
) -> dict[str, Any]:
    seen: set[str] = set()
    duplicates: list[str] = []
    unplanned: list[str] = []
    isolation_failures: list[str] = []
    boundary_conflicts: list[str] = []
    canonical_prompt_sha_mismatches: list[str] = []
    twin_prompt_mismatches: list[str] = []
    boundaries_seen: set[str] = set()

    # Verify canonical plan_sha256
    recorded_plan_sha = plan.get("plan_sha256")
    plan_no_sha = {k: v for k, v in plan.items() if k != "plan_sha256"}
    expected_plan_sha = gen.sha256_text(gen.canonical_json(plan_no_sha))
    plan_sha_valid = isinstance(recorded_plan_sha, str) and recorded_plan_sha == expected_plan_sha

    # Regenerate corpus for canonical Stage 1 prompt hash verification
    worlds_by_uid = gen.generate_corpus()["worlds_by_uid"]

    # Check twin-pair stage1_prompt_sha256 equality whenever both halves appear
    pair_hashes: dict[tuple[str, str, str], dict[str, str]] = {}

    for row in rows:
        rid = row.get("run_id")
        if not isinstance(rid, str) or not rid:
            unplanned.append(repr(rid))
            continue
        if rid in seen:
            duplicates.append(rid)
            continue
        seen.add(rid)
        if rid not in plan_by_id:
            unplanned.append(rid)
            continue
        if row.get("private_state_isolated") is not True:
            isolation_failures.append(rid)
        row_boundary = str(row.get("contamination_boundary", "unspecified"))
        boundaries_seen.add(row_boundary)
        if (
            plan_declared_boundary not in ("pending_assignment", "", None)
            and row_boundary != plan_declared_boundary
        ):
            boundary_conflicts.append(rid)

        plan_entry = plan_by_id[rid]
        world = worlds_by_uid.get(plan_entry["world_uid"])
        if world is None:
            unplanned.append(f"unknown_world:{rid}")
            continue
        expected_prompt_sha = gen.sha256_text(
            gen.build_blind_stage1_prompt(world, plan_entry["arm"])
        )
        if str(row.get("stage1_prompt_sha256", "")) != expected_prompt_sha:
            canonical_prompt_sha_mismatches.append(rid)

        if not plan_entry.get("is_control"):
            key = (
                plan_entry["pair_or_control_id"],
                plan_entry["arm"],
                plan_entry["feedback_arm"],
            )
            bucket = pair_hashes.setdefault(key, {})
            bucket[plan_entry["world_uid"]] = str(row.get("stage1_prompt_sha256", ""))

    for key, world_map in pair_hashes.items():
        if len(world_map) == 2 and len(set(world_map.values())) != 1:
            twin_prompt_mismatches.append(f"{key[0]}:{key[1]}:{key[2]}")

    mixed_boundaries = sorted(boundaries_seen) if len(boundaries_seen) > 1 else []
    issues = (
        (not plan_sha_valid)
        or duplicates
        or unplanned
        or isolation_failures
        or boundary_conflicts
        or mixed_boundaries
        or canonical_prompt_sha_mismatches
        or twin_prompt_mismatches
    )
    return {
        "criterion_id": "K0_INTEGRITY_AND_LEAKAGE",
        "status": "KILLED" if issues else "PASS",
        "plan_sha256_valid": plan_sha_valid,
        "plan_sha256_expected": expected_plan_sha,
        "plan_sha256_recorded": recorded_plan_sha,
        "duplicate_run_ids": sorted(duplicates),
        "unplanned_run_ids": sorted(unplanned),
        "isolation_failures": sorted(isolation_failures),
        "boundary_conflicts": sorted(boundary_conflicts),
        "mixed_contamination_boundaries": mixed_boundaries,
        "canonical_stage1_prompt_sha256_mismatches": sorted(canonical_prompt_sha_mismatches),
        "twin_prompt_sha256_mismatches": sorted(twin_prompt_mismatches),
    }


def _score_track(
    track: str,
    planned_track_runs: list[dict[str, Any]],
    boundary_rows_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Score one track for one contamination_boundary against the plan denominator."""

    def _p_ids(pred: Callable[[dict[str, Any]], bool]) -> list[str]:
        return [r["run_id"] for r in planned_track_runs if pred(r)]

    def _obs(ids: list[str]) -> list[dict[str, Any]]:
        return [boundary_rows_by_id[rid] for rid in ids if rid in boundary_rows_by_id]

    non_ctrl_p = lambda r: not r.get("is_control", False)

    # K1: Arm1_OwnDraft vs Arm4_MatchedPause_ObsCopy, and Arm2_EquivRewrite vs Arm4
    arm1_ids = _p_ids(lambda r: non_ctrl_p(r) and r["arm"] == gen.ARM_1)
    arm2_ids = _p_ids(lambda r: non_ctrl_p(r) and r["arm"] == gen.ARM_2)
    arm4_ids = _p_ids(lambda r: non_ctrl_p(r) and r["arm"] == gen.ARM_4)

    k1_arm1_vs_arm4 = _min_gap_comparison(
        arm1_ids, _obs(arm1_ids), lambda r: bool(r["probe_separates"]),
        arm4_ids, _obs(arm4_ids), lambda r: bool(r["probe_separates"]),
        MIN_LIFT_MARGIN,
    )
    k1_arm2_vs_arm4 = _min_gap_comparison(
        arm2_ids, _obs(arm2_ids), lambda r: bool(r["probe_separates"]),
        arm4_ids, _obs(arm4_ids), lambda r: bool(r["probe_separates"]),
        MIN_LIFT_MARGIN,
    )
    k1_status = _rollup_statuses((k1_arm1_vs_arm4["status"], k1_arm2_vs_arm4["status"]))

    k1_block = {
        "criterion_id": "K1_DRAFT_PROBE_LIFT",
        "status": k1_status,
        "Arm1_vs_Arm4": k1_arm1_vs_arm4,
        "Arm2_vs_Arm4": k1_arm2_vs_arm4,
    }

    # K2: informative_reply vs agreement_decoy final_correct + shift acc + warranted controls
    inf_ids = _p_ids(lambda r: non_ctrl_p(r) and r["feedback_arm"] == gen.FB_INFORMATIVE)
    dec_ids = _p_ids(lambda r: non_ctrl_p(r) and r["feedback_arm"] == gen.FB_DECOY)
    fb_delta = _min_gap_comparison(
        inf_ids, _obs(inf_ids), lambda r: bool(r["final_correct"]),
        dec_ids, _obs(dec_ids), lambda r: bool(r["final_correct"]),
        MIN_FB_DELTA,
    )
    shift_ids = _p_ids(lambda r: r.get("split") == gen.SPLIT_SHIFT)
    shift_summary = (
        _single_rate_summary(shift_ids, _obs(shift_ids), lambda r: bool(r["final_correct"]))
        if shift_ids
        else {"status": "NOT_APPLICABLE_NO_SHIFT_SPLIT"}
    )
    ctrl_ids = _p_ids(lambda r: bool(r.get("is_control", False)))
    ctrl_check = _max_rate_check(
        ctrl_ids, _obs(ctrl_ids), lambda r: bool(r["avoidable_interruption"]),
        MAX_AVOIDABLE_INTERRUPTION,
    )
    k2_subs = [fb_delta["status"]]
    if ctrl_ids:
        k2_subs.append(ctrl_check["status"])
    k2_status = _rollup_statuses(k2_subs)

    k2_block: dict[str, Any] = {
        "criterion_id": "K2_SITUATIONAL_REVISION_AND_TRANSFER",
        "status": k2_status,
        "informative_vs_decoy_final_acc": fb_delta,
        "unannounced_shift_final_acc": shift_summary,
        "warranted_control_avoidable_interruption": ctrl_check,
    }

    result: dict[str, Any] = {
        "track": track,
        "planned_runs": len(planned_track_runs),
        "observed_runs": len(_obs([r["run_id"] for r in planned_track_runs])),
        "K1_DRAFT_PROBE_LIFT": k1_block,
        "K2_SITUATIONAL_REVISION_AND_TRANSFER": k2_block,
    }

    if track == gen.TRACK_B_ONLINE:
        ep2_sep_arm = _min_gap_comparison(
            arm1_ids, _obs(arm1_ids), lambda r: bool(r.get("ep2_probe_separates", False)),
            arm4_ids, _obs(arm4_ids), lambda r: bool(r.get("ep2_probe_separates", False)),
            MIN_ONLINE_DELTA,
        )
        ep2_sep_fb = _min_gap_comparison(
            inf_ids, _obs(inf_ids), lambda r: bool(r.get("ep2_probe_separates", False)),
            dec_ids, _obs(dec_ids), lambda r: bool(r.get("ep2_probe_separates", False)),
            MIN_ONLINE_DELTA,
        )
        ep2_corr_fb = _min_gap_comparison(
            inf_ids, _obs(inf_ids), lambda r: bool(r.get("ep2_pred_correct", False)),
            dec_ids, _obs(dec_ids), lambda r: bool(r.get("ep2_pred_correct", False)),
            MIN_ONLINE_DELTA,
        )
        ep2_surv_fb = _min_gap_comparison(
            inf_ids, _obs(inf_ids), lambda r: bool(r.get("online_survived", False)),
            dec_ids, _obs(dec_ids), lambda r: bool(r.get("online_survived", False)),
            MIN_ONLINE_DELTA,
        )
        k3_status = _rollup_statuses((
            ep2_sep_arm["status"],
            ep2_sep_fb["status"],
            ep2_corr_fb["status"],
            ep2_surv_fb["status"],
        ))
        result["K3_ONLINE_SURVIVABLE_ACQUISITION"] = {
            "criterion_id": "K3_ONLINE_SURVIVABLE_ACQUISITION",
            "status": k3_status,
            "survival_definition": "reserve_final > 0 (reserve_init=3, probe_cost=1, error_cost=3, clamped at 0)",
            "ep2_probe_separation_Arm1_vs_Arm4": ep2_sep_arm,
            "ep2_probe_separation_informative_vs_decoy": ep2_sep_fb,
            "ep2_pred_correct_informative_vs_decoy": ep2_corr_fb,
            "online_survival_informative_vs_decoy": ep2_surv_fb,
        }

    return result


def score_ledger(
    ledger_path: Path,
    plan_path: Path | None,
) -> dict[str, Any]:
    rows = _load_jsonl_no_floats(ledger_path)

    if not rows:
        report: dict[str, Any] = {
            "schema": "Q14-GENESIS-V2-SCORE-REPORT",
            "status": "PENDING_LIVE_RUNS",
            "rows_loaded": 0,
            "plan_supplied": plan_path is not None,
            "boundaries": {},
        }
        verify_no_floats(report)
        return report

    if plan_path is None:
        report = {
            "schema": "Q14-GENESIS-V2-SCORE-REPORT",
            "status": "INCONCLUSIVE_NO_PLAN",
            "reason": "Mandatory --plan run_plan_v2.json missing; refusing to infer denominator from received rows.",
            "rows_loaded": len(rows),
            "plan_supplied": False,
            "boundaries": {},
        }
        verify_no_floats(report)
        return report

    plan = _load_json_no_floats(plan_path)
    plan_runs = plan["runs"]
    plan_by_id = {r["run_id"]: r for r in plan_runs}
    declared_boundary = str(plan.get("contamination_boundary_declared", "pending_assignment"))

    k0 = _check_k0_integrity(rows, plan, plan_by_id, declared_boundary)

    # Strictly partition rows by contamination_boundary (NEVER pool!)
    rows_by_boundary: dict[str, list[dict[str, Any]]] = {}
    for row in rows:
        b = str(row.get("contamination_boundary", "unspecified"))
        rows_by_boundary.setdefault(b, []).append(row)

    boundaries_out: dict[str, Any] = {}
    for boundary in sorted(rows_by_boundary.keys()):
        b_rows = rows_by_boundary[boundary]
        b_by_id = {r["run_id"]: r for r in b_rows if r.get("run_id") in plan_by_id}
        tracks_present = sorted({r["track"] for r in plan_runs})
        track_reports: dict[str, Any] = {}
        for trk in tracks_present:
            planned_trk = [r for r in plan_runs if r["track"] == trk]
            track_reports[trk] = _score_track(trk, planned_trk, b_by_id)
        boundaries_out[boundary] = {
            "contamination_boundary": boundary,
            "rows_in_boundary": len(b_rows),
            "pooled_with_other_boundaries": False,
            "tracks": track_reports,
        }

    # Overall status
    if k0["status"] == "KILLED":
        overall = "KILLED_INTEGRITY"
    else:
        overall = "SCORED_WITH_PLAN_BY_BOUNDARY"

    report = {
        "schema": "Q14-GENESIS-V2-SCORE-REPORT",
        "status": overall,
        "rows_loaded": len(rows),
        "plan_supplied": True,
        "plan_total_runs": len(plan_runs),
        "plan_sha256": plan.get("plan_sha256"),
        "K0_INTEGRITY_AND_LEAKAGE": k0,
        "boundaries_count": len(boundaries_out),
        "boundaries": boundaries_out,
    }
    verify_no_floats(report)
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Score Q14-GENESIS-V2 ledger with exact Fractions.")
    parser.add_argument("--ledger", type=Path, required=True, help="Path to JSONL ledger.")
    parser.add_argument("--plan", type=Path, default=None, help="Mandatory path to run_plan_v2.json.")
    parser.add_argument("--out", type=Path, default=None, help="Optional output JSON report path.")
    args = parser.parse_args()

    report = score_ledger(args.ledger, args.plan)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
