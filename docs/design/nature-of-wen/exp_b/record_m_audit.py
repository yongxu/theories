"""Deterministic Human M_AUDIT recorder & STOP-2 verdict calculator.

Reads live `cost_counter.py` (R_LOC, R_SPEC), live `targets.py` unique
captures, and a genuine human timing JSON file, validates non-zero human
time entries, and computes exact `Fraction` R_AUDIT, R_comp, per-target
R_target(t), and the final STOP-2 verdict per `27-v01b-stop2-cost-spec.zh.md`.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact `Fraction` arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parent.parent.parent.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from cost_counter import (  # noqa: E402
    audit_ast_hygiene,
    compute_stop2_metrics,
    format_fraction,
)
from d_ledger import evaluate_d_ledger  # noqa: E402
from d_phi import eval_use  # noqa: E402
from targets import (  # noqa: E402
    build_ledger_tb1,
    build_ledger_tb2,
    build_ledger_tb3,
    build_phi_tb1,
    build_phi_tb2,
    build_phi_tb3,
    build_semantic_mutations,
    build_target_cases,
    run_e2e_lean_mutation_suite,
)


TARGET_IDS = ("T-B1", "T-B2", "T-B3")
PLACEHOLDER_TOKENS = frozenset({
    "TBD",
    "PENDING",
    "PENDING_REAL_HUMAN_TIMING",
    "TODO",
    "N/A",
})


class TimingValidationError(ValueError):
    """Raised when human timing JSON violates schema or anti-fabrication rules."""


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _check_non_placeholder_str(val: Any, field_name: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise TimingValidationError(f"{field_name} must be a non-empty string")
    cleaned = val.strip()
    if cleaned.upper() in PLACEHOLDER_TOKENS or (
        cleaned.startswith("<") and cleaned.endswith(">")
    ):
        raise TimingValidationError(
            f"{field_name} contains unreplaced placeholder: {cleaned!r}"
        )
    return cleaned


def _validate_arm_entry(
    entry: Any,
    label: str,
    allow_zero: bool = False,
) -> dict[str, Any]:
    if not isinstance(entry, dict):
        raise TimingValidationError(f"{label} must be a JSON object")
    for key in ("h_author_minutes", "h_review_minutes"):
        if key not in entry:
            raise TimingValidationError(f"{label}.{key} is required")
        val = entry[key]
        if not _is_strict_int(val):
            raise TimingValidationError(
                f"{label}.{key} must be a strict integer (got {type(val).__name__})"
            )
        if allow_zero:
            if val < 0:
                raise TimingValidationError(f"{label}.{key} must be >= 0")
        elif val <= 0:
            raise TimingValidationError(
                f"{label}.{key} must be > 0 real human minutes (got {val})"
            )

    author_id = None
    reviewer_id = None
    if "author_id" in entry and entry["author_id"] is not None:
        author_id = _check_non_placeholder_str(entry["author_id"], f"{label}.author_id")
    if "reviewer_id" in entry and entry["reviewer_id"] is not None:
        reviewer_id = _check_non_placeholder_str(
            entry["reviewer_id"], f"{label}.reviewer_id"
        )
    if author_id is not None and reviewer_id is not None:
        if author_id == reviewer_id:
            raise TimingValidationError(
                f"{label}: independent reviewer required (author_id == reviewer_id)"
            )

    h_auth = int(entry["h_author_minutes"])
    h_rev = int(entry["h_review_minutes"])
    return {
        "h_author_minutes": h_auth,
        "h_review_minutes": h_rev,
        "total_minutes": h_auth + h_rev,
        "author_id": author_id,
        "reviewer_id": reviewer_id,
    }


def validate_timing_payload(payload: Any) -> dict[str, Any]:
    if not isinstance(payload, dict):
        raise TimingValidationError("Timing JSON root must be an object")

    phi_mode = payload.get("phi_timing_mode", "total")
    if phi_mode not in ("total", "incremental"):
        raise TimingValidationError(
            "phi_timing_mode must be 'total' or 'incremental'"
        )

    targets_raw = payload.get("targets")
    if not isinstance(targets_raw, dict):
        raise TimingValidationError("targets must be a JSON object")
    if set(targets_raw.keys()) != set(TARGET_IDS):
        raise TimingValidationError(
            f"targets keys must be exact set {list(TARGET_IDS)}"
        )

    parsed_targets: dict[str, dict[str, dict[str, Any]]] = {}
    for tid in TARGET_IDS:
        t_obj = targets_raw[tid]
        if not isinstance(t_obj, dict):
            raise TimingValidationError(f"targets.{tid} must be a JSON object")
        ledger_e = _validate_arm_entry(t_obj.get("d_ledger"), f"targets.{tid}.d_ledger")
        phi_e = _validate_arm_entry(t_obj.get("d_phi"), f"targets.{tid}.d_phi")
        if phi_mode == "incremental":
            phi_total_auth = ledger_e["h_author_minutes"] + phi_e["h_author_minutes"]
            phi_total_rev = ledger_e["h_review_minutes"] + phi_e["h_review_minutes"]
            phi_e = {
                **phi_e,
                "h_author_minutes": phi_total_auth,
                "h_review_minutes": phi_total_rev,
                "total_minutes": phi_total_auth + phi_total_rev,
            }
        parsed_targets[tid] = {"d_ledger": ledger_e, "d_phi": phi_e}

    engine_raw = payload.get("engine")
    if engine_raw is None:
        zero_arm = {
            "h_author_minutes": 0,
            "h_review_minutes": 0,
            "total_minutes": 0,
            "author_id": None,
            "reviewer_id": None,
        }
        parsed_engine = {"d_ledger": dict(zero_arm), "d_phi": dict(zero_arm)}
    else:
        if not isinstance(engine_raw, dict):
            raise TimingValidationError("engine must be a JSON object when provided")
        eng_l = _validate_arm_entry(
            engine_raw.get("d_ledger"), "engine.d_ledger", allow_zero=True
        )
        eng_p = _validate_arm_entry(
            engine_raw.get("d_phi"), "engine.d_phi", allow_zero=True
        )
        if phi_mode == "incremental":
            eng_p = {
                **eng_p,
                "h_author_minutes": eng_l["h_author_minutes"] + eng_p["h_author_minutes"],
                "h_review_minutes": eng_l["h_review_minutes"] + eng_p["h_review_minutes"],
                "total_minutes": eng_l["total_minutes"] + eng_p["total_minutes"],
            }
        parsed_engine = {"d_ledger": eng_l, "d_phi": eng_p}

    return {
        "schema_version": payload.get("schema_version", "m_audit_timing_v1"),
        "phi_timing_mode": phi_mode,
        "recorded_utc": payload.get("recorded_utc"),
        "engine": parsed_engine,
        "targets": parsed_targets,
    }


def evaluate_live_unique_captures(exp_dir: Path = EXP_DIR) -> dict[str, Any]:
    if str(exp_dir) not in sys.path:
        sys.path.insert(0, str(exp_dir))
    repo_root = exp_dir.parent.parent.parent.parent
    cases = build_target_cases()
    mutations = build_semantic_mutations()
    baseline_unique: list[str] = []
    mutation_unique: list[str] = []
    all_matched = True

    for c in cases:
        lv = evaluate_d_ledger(
            repo_root, c.ledger_spec, c.receipts, c.req, c.norms, c.brakes, c.seq_now
        )
        pv = eval_use(
            repo_root, c.ledger_spec, c.use_decl, c.receipts, c.req, c.norms,
            c.brakes, c.seq_now, c.actual_state, c.eval_data_isolated,
        )
        if not (
            lv.passed == c.expected_ledger_pass
            and pv.passed == c.expected_phi_pass
            and pv.use_state == c.expected_phi_state
        ):
            all_matched = False
        if lv.passed and not pv.passed:
            baseline_unique.append(c.case_id)

    for m in mutations:
        lv = evaluate_d_ledger(
            repo_root, m.ledger_spec, m.receipts, m.req, m.norms, m.brakes, m.seq_now
        )
        pv = eval_use(
            repo_root, m.ledger_spec, m.use_decl, m.receipts, m.req, m.norms,
            m.brakes, m.seq_now, m.actual_state, m.eval_data_isolated,
        )
        if not (
            lv.passed == m.expected_ledger_pass
            and pv.passed == m.expected_phi_pass
            and pv.use_state == m.expected_phi_state
        ):
            all_matched = False
        if lv.passed and not pv.passed:
            mutation_unique.append(m.case_id)

    e2e_ok, e2e_unique, _ = run_e2e_lean_mutation_suite()
    unit_total = len(baseline_unique) + len(mutation_unique)
    return {
        "all_cases_matched": all_matched and e2e_ok,
        "baseline_unique_captures": baseline_unique,
        "mutation_unique_captures": mutation_unique,
        "e2e_unique_captures": e2e_unique,
        "unit_unique_captures": unit_total,
        "total_unique_captures": unit_total + len(e2e_unique),
    }


def evaluate_stop2_verdict(
    r_loc: Fraction,
    r_spec: Fraction,
    r_audit: Fraction,
    unique_captures: int,
    per_target_ratios: dict[str, tuple[Fraction, Fraction, Fraction]] | None = None,
) -> dict[str, Any]:
    r_comp = (r_loc + r_spec + r_audit) / Fraction(3, 1)
    three = Fraction(3, 1)
    four = Fraction(4, 1)

    s2a_triggered = unique_captures < 1
    over_3x = [
        name
        for name, val in (("R_LOC", r_loc), ("R_SPEC", r_spec), ("R_AUDIT", r_audit))
        if val > three
    ]
    s2b_comp_over_3x = r_comp > three
    s2b_two_over_3x = len(over_3x) >= 2
    s2b_audit_over_3x = r_audit > three
    s2b_triggered = s2b_comp_over_3x or s2b_two_over_3x or s2b_audit_over_3x
    stop2_triggered = s2a_triggered or s2b_triggered

    triggers: list[str] = []
    if s2a_triggered:
        triggers.append("S2-A:unique_captures==0")
    if s2b_comp_over_3x:
        triggers.append("S2-B(1):R_comp>3/1")
    if s2b_two_over_3x:
        triggers.append(f"S2-B(2):two_metrics_over_3x({','.join(over_3x)})")
    if s2b_audit_over_3x:
        triggers.append("S2-B(3):R_AUDIT>3/1")

    per_target_out: dict[str, dict[str, Any]] = {}
    local_red_flags: list[str] = []
    if per_target_ratios is not None:
        for tid in TARGET_IDS:
            rl, rs, ra = per_target_ratios[tid]
            r_t = (rl + rs + ra) / three
            red = r_t > four
            if red:
                local_red_flags.append(tid)
            per_target_out[tid] = {
                "r_loc": rl,
                "r_spec": rs,
                "r_audit": ra,
                "r_target": r_t,
                "local_gt_4x_red_flag": red,
            }

    return {
        "r_loc": r_loc,
        "r_spec": r_spec,
        "r_audit": r_audit,
        "r_comp": r_comp,
        "unique_captures": unique_captures,
        "s2a_triggered": s2a_triggered,
        "s2b_comp_over_3x": s2b_comp_over_3x,
        "s2b_two_metrics_over_3x": s2b_two_over_3x,
        "s2b_audit_over_3x": s2b_audit_over_3x,
        "s2b_triggered": s2b_triggered,
        "stop2_triggered": stop2_triggered,
        "verdict": "STOP-2 TRIGGERED" if stop2_triggered else "PASS (STOP-2 CLEARED)",
        "triggers": triggers,
        "per_target": per_target_out,
        "local_gt_4x_red_flags": local_red_flags,
    }


def compute_full_m_audit_report(
    timing_payload: Any,
    exp_dir: Path = EXP_DIR,
) -> dict[str, Any]:
    parsed = validate_timing_payload(timing_payload)
    ledger_specs = {
        "T-B1": build_ledger_tb1(),
        "T-B2": build_ledger_tb2(),
        "T-B3": build_ledger_tb3(),
    }
    phi_specs = {
        "T-B1": build_phi_tb1(),
        "T-B2": build_phi_tb2(),
        "T-B3": build_phi_tb3(),
    }
    cost = compute_stop2_metrics(exp_dir, ledger_specs, phi_specs)
    captures = evaluate_live_unique_captures(exp_dir)

    tot_l_min = parsed["engine"]["d_ledger"]["total_minutes"]
    tot_p_min = parsed["engine"]["d_phi"]["total_minutes"]
    per_target_ratios: dict[str, tuple[Fraction, Fraction, Fraction]] = {}
    per_target_minutes: dict[str, dict[str, Any]] = {}

    for tid in TARGET_IDS:
        t_row = parsed["targets"][tid]
        l_min = t_row["d_ledger"]["total_minutes"]
        p_min = t_row["d_phi"]["total_minutes"]
        tot_l_min += l_min
        tot_p_min += p_min
        ra_t = Fraction(p_min, l_min)
        c_row = cost["per_target"][tid]
        per_target_ratios[tid] = (c_row["r_loc"], c_row["r_spec"], ra_t)
        per_target_minutes[tid] = {
            "d_ledger_minutes": l_min,
            "d_phi_minutes": p_min,
            "d_ledger_hours": Fraction(l_min, 60),
            "d_phi_hours": Fraction(p_min, 60),
            "r_audit": ra_t,
        }

    r_loc = cost["totals"]["r_loc"]
    r_spec = cost["totals"]["r_spec"]
    r_audit = Fraction(tot_p_min, tot_l_min)
    verdict_info = evaluate_stop2_verdict(
        r_loc,
        r_spec,
        r_audit,
        captures["total_unique_captures"],
        per_target_ratios,
    )

    eng_l_auth = parsed["engine"]["d_ledger"]["h_author_minutes"]
    eng_p_auth = parsed["engine"]["d_phi"]["h_author_minutes"]
    eng_parity_ok = True
    eng_parity_ratio: Fraction | None = None
    if eng_p_auth > 0:
        eng_parity_ratio = Fraction(eng_l_auth, eng_p_auth)
        eng_parity_ok = eng_l_auth * 2 >= eng_p_auth

    return {
        "cost_totals": cost["totals"],
        "captures": captures,
        "audit_totals": {
            "d_ledger_minutes": tot_l_min,
            "d_phi_minutes": tot_p_min,
            "d_ledger_hours": Fraction(tot_l_min, 60),
            "d_phi_hours": Fraction(tot_p_min, 60),
            "r_audit": r_audit,
            "engine_author_parity_ratio": eng_parity_ratio,
            "engine_author_parity_ok": eng_parity_ok,
        },
        "per_target_minutes": per_target_minutes,
        "verdict": verdict_info,
    }


def _to_json_serializable(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return {
            "numerator": obj.numerator,
            "denominator": obj.denominator,
            "formatted": format_fraction(obj),
        }
    if isinstance(obj, dict):
        return {k: _to_json_serializable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_to_json_serializable(v) for v in obj]
    return obj


def _run_self_test() -> int:
    failures: list[str] = []

    def check(cond: bool, msg: str) -> None:
        if not cond:
            failures.append(msg)

    hyg = audit_ast_hygiene((Path(__file__).resolve(),))
    h0 = hyg[0]
    check(h0.bare_asserts == 0, f"bare_asserts={h0.bare_asserts}")
    check(h0.float_literals == 0, f"float_literals={h0.float_literals}")
    check(len(h0.forbidden_imports) == 0, f"forbidden_imports={h0.forbidden_imports}")
    check(len(h0.long_lines) == 0, f"long_lines={h0.long_lines}")

    ledger_specs = {
        "T-B1": build_ledger_tb1(),
        "T-B2": build_ledger_tb2(),
        "T-B3": build_ledger_tb3(),
    }
    phi_specs = {
        "T-B1": build_phi_tb1(),
        "T-B2": build_phi_tb2(),
        "T-B3": build_phi_tb3(),
    }
    cost = compute_stop2_metrics(EXP_DIR, ledger_specs, phi_specs)
    r_loc_live = cost["totals"]["r_loc"]
    r_spec_live = cost["totals"]["r_spec"]
    ceiling = cost["totals"]["algebraic_r_audit_ceiling_for_3x"]
    expected_ceil = min(Fraction(3, 1), Fraction(9, 1) - r_loc_live - r_spec_live)
    check(r_loc_live == Fraction(473, 120), f"unexpected live R_LOC={r_loc_live}")
    check(r_spec_live == Fraction(480, 143), f"unexpected live R_SPEC={r_spec_live}")
    check(ceiling == Fraction(29201, 17160), f"unexpected ceiling={ceiling}")
    check(ceiling == expected_ceil, f"ceiling mismatch={ceiling} vs {expected_ceil}")

    cap = evaluate_live_unique_captures(EXP_DIR)
    check(cap["all_cases_matched"], "live target/mutation/e2e evaluation mismatch")
    check(len(cap["baseline_unique_captures"]) == 7, "baseline unique captures != 7")
    check(len(cap["mutation_unique_captures"]) == 6, "unit mutation unique captures != 6")
    check(len(cap["e2e_unique_captures"]) == 8, "e2e unique captures != 8")
    check(cap["total_unique_captures"] == 21, f"captures={cap['total_unique_captures']}")

    v_live = evaluate_stop2_verdict(
        r_loc_live, r_spec_live, Fraction(3, 1), cap["total_unique_captures"]
    )
    check(v_live["stop2_triggered"], "live v4 R_LOC & R_SPEC > 3 must trigger STOP-2")
    check(v_live["s2b_two_metrics_over_3x"], "live v4 must trigger two_metrics_over_3x")
    check(v_live["s2b_comp_over_3x"], "live v4 R_comp > 3 must trigger S2-B(1)")
    check(v_live["r_comp"] == Fraction(176719, 51480), f"live r_comp={v_live['r_comp']}")
    check(v_live["verdict"] == "STOP-2 TRIGGERED", f"verdict={v_live['verdict']}")

    v_pass = evaluate_stop2_verdict(
        Fraction(71, 24), Fraction(3, 1), Fraction(3, 1), cap["total_unique_captures"]
    )
    check(not v_pass["stop2_triggered"], "3/1 exact ceiling should pass STOP-2")
    check(v_pass["r_comp"] == Fraction(215, 72), f"r_comp={v_pass['r_comp']}")
    check(v_pass["verdict"] == "PASS (STOP-2 CLEARED)", f"verdict={v_pass['verdict']}")

    v_audit_ceil = evaluate_stop2_verdict(
        Fraction(71, 24), Fraction(3, 1), Fraction(181, 60), cap["total_unique_captures"]
    )
    check(v_audit_ceil["r_comp"] <= Fraction(3, 1), "expected R_comp <= 3/1")
    check(v_audit_ceil["s2b_audit_over_3x"], "181/60 must trigger S2-B(3)")
    check(v_audit_ceil["stop2_triggered"], "R_AUDIT=181/60 must trigger STOP-2")

    v_comp_fail = evaluate_stop2_verdict(
        Fraction(19, 6), Fraction(3, 1), Fraction(3, 1), 13
    )
    check(not v_comp_fail["s2b_two_metrics_over_3x"], "only R_LOC > 3/1")
    check(not v_comp_fail["s2b_audit_over_3x"], "R_AUDIT == 3/1")
    check(v_comp_fail["s2b_comp_over_3x"], "R_comp = 55/18 must trigger S2-B(1)")
    check(v_comp_fail["stop2_triggered"], "R_comp > 3 must trigger STOP-2")

    v_two_fail = evaluate_stop2_verdict(
        Fraction(7, 2), Fraction(7, 2), Fraction(1, 2), 13
    )
    check(v_two_fail["r_comp"] <= Fraction(3, 1), "R_comp=5/2 <= 3")
    check(v_two_fail["s2b_two_metrics_over_3x"], "R_LOC & R_SPEC > 3 -> S2-B(2)")
    check(v_two_fail["stop2_triggered"], "two_metrics_over_3x must trigger STOP-2")

    v_s2a = evaluate_stop2_verdict(
        Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), 0
    )
    check(v_s2a["s2a_triggered"] and v_s2a["stop2_triggered"], "S2-A must trigger")

    def expect_invalid(bad_payload: Any, label: str) -> None:
        try:
            validate_timing_payload(bad_payload)
        except TimingValidationError:
            return
        failures.append(f"expected TimingValidationError for {label}")

    valid_sample = {
        "schema_version": "m_audit_timing_v1",
        "phi_timing_mode": "total",
        "targets": {
            "T-B1": {
                "d_ledger": {
                    "h_author_minutes": 10,
                    "h_review_minutes": 10,
                    "author_id": "auth1",
                    "reviewer_id": "rev1",
                },
                "d_phi": {
                    "h_author_minutes": 30,
                    "h_review_minutes": 30,
                    "author_id": "auth2",
                    "reviewer_id": "rev2",
                },
            },
            "T-B2": {
                "d_ledger": {
                    "h_author_minutes": 15,
                    "h_review_minutes": 15,
                    "author_id": "auth1",
                    "reviewer_id": "rev1",
                },
                "d_phi": {
                    "h_author_minutes": 45,
                    "h_review_minutes": 45,
                    "author_id": "auth2",
                    "reviewer_id": "rev2",
                },
            },
            "T-B3": {
                "d_ledger": {
                    "h_author_minutes": 20,
                    "h_review_minutes": 20,
                    "author_id": "auth1",
                    "reviewer_id": "rev1",
                },
                "d_phi": {
                    "h_author_minutes": 60,
                    "h_review_minutes": 60,
                    "author_id": "auth2",
                    "reviewer_id": "rev2",
                },
            },
        },
    }

    bad_zero = json.loads(json.dumps(valid_sample))
    bad_zero["targets"]["T-B1"]["d_phi"]["h_review_minutes"] = 0
    expect_invalid(bad_zero, "zero_minutes")

    bad_bool = json.loads(json.dumps(valid_sample))
    bad_bool["targets"]["T-B2"]["d_ledger"]["h_author_minutes"] = True
    expect_invalid(bad_bool, "bool_minutes")

    bad_str = json.loads(json.dumps(valid_sample))
    bad_str["targets"]["T-B3"]["d_phi"]["h_author_minutes"] = "PENDING_REAL_HUMAN_TIMING"
    expect_invalid(bad_str, "pending_string")

    bad_same_rev = json.loads(json.dumps(valid_sample))
    bad_same_rev["targets"]["T-B1"]["d_phi"]["reviewer_id"] = "auth2"
    expect_invalid(bad_same_rev, "non_independent_reviewer")

    bad_missing = json.loads(json.dumps(valid_sample))
    del bad_missing["targets"]["T-B2"]
    expect_invalid(bad_missing, "missing_target_T-B2")

    with tempfile.TemporaryDirectory() as tmp:
        tf = Path(tmp) / "synthetic_boundary_check.json"
        tf.write_text(json.dumps(valid_sample), encoding="utf-8")
        rep = compute_full_m_audit_report(json.loads(tf.read_text(encoding="utf-8")))
        expected_live_comp = (r_loc_live + r_spec_live + Fraction(3, 1)) / Fraction(3, 1)
        check(rep["audit_totals"]["r_audit"] == Fraction(3, 1), "3x sample R_AUDIT")
        check(rep["verdict"]["r_comp"] == expected_live_comp, "live v4 R_comp mismatch")
        check(rep["verdict"]["s2b_two_metrics_over_3x"], "live v4 two_metrics_over_3x")
        check(rep["verdict"]["stop2_triggered"], "live v4 R_LOC/R_SPEC > 3 triggers STOP-2")

    bad_red = json.loads(json.dumps(valid_sample))
    bad_red["targets"]["T-B1"]["d_phi"]["h_author_minutes"] = 120
    bad_red["targets"]["T-B1"]["d_phi"]["h_review_minutes"] = 60
    rep_red = compute_full_m_audit_report(bad_red)
    check("T-B1" in rep_red["verdict"]["local_gt_4x_red_flags"], "T-B1 >4x red flag")
    check(rep_red["verdict"]["s2b_audit_over_3x"], "overall R_AUDIT > 3 triggers S2-B(3)")
    check(rep_red["verdict"]["stop2_triggered"], "overall R_AUDIT > 3 triggers STOP-2")

    print("=== record_m_audit.py --self-test ===")
    print(f"  AST hygiene: asserts={h0.bare_asserts}, floats={h0.float_literals}, "
          f"long_lines={len(h0.long_lines)}")
    print(f"  Live deterministic R_LOC={format_fraction(r_loc_live)}, "
          f"R_SPEC={format_fraction(r_spec_live)}, ceiling={format_fraction(ceiling)}")
    print(
        f"  Live unique_captures={cap['total_unique_captures']} "
        f"(baseline={len(cap['baseline_unique_captures'])}, "
        f"unit_mut={len(cap['mutation_unique_captures'])}, "
        f"e2e_mut={len(cap['e2e_unique_captures'])}; S2-A CLEARED)"
    )
    print(f"  Boundary algebra & validation failures: {len(failures)}")
    for f in failures:
        print(f"  [FAIL] {f}")
    if not failures:
        print("  [PASS] All 3/1 ceiling, S2-A/S2-B boundary & validation checks passed.")
        return 0
    return 1


def _print_pending_summary() -> int:
    ledger_specs = {
        "T-B1": build_ledger_tb1(),
        "T-B2": build_ledger_tb2(),
        "T-B3": build_ledger_tb3(),
    }
    phi_specs = {
        "T-B1": build_phi_tb1(),
        "T-B2": build_phi_tb2(),
        "T-B3": build_phi_tb3(),
    }
    cost = compute_stop2_metrics(EXP_DIR, ledger_specs, phi_specs)
    cap = evaluate_live_unique_captures(EXP_DIR)
    tot = cost["totals"]
    print("=== Live Exp B Deterministic Cost Summary ===")
    print(f"  R_LOC  = {format_fraction(tot['r_loc'])}")
    print(f"  R_SPEC = {format_fraction(tot['r_spec'])}")
    print(f"  R_AUDIT = {tot['r_audit']}")
    print(f"  R_comp  = {tot['r_comp']}")
    print(
        f"  Algebraic R_AUDIT ceiling (R_comp<=3 & R_AUDIT<=3): "
        f"{format_fraction(tot['algebraic_r_audit_ceiling_for_3x'])}"
    )
    print(
        f"  unique_captures(D-Phi \\ D-Ledger) = {cap['total_unique_captures']} "
        f"(baseline={len(cap['baseline_unique_captures'])}, "
        f"unit_mut={len(cap['mutation_unique_captures'])}, "
        f"e2e_mut={len(cap['e2e_unique_captures'])})"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate genuine human M_AUDIT timing & compute STOP-2 verdict.",
    )
    parser.add_argument(
        "--timing",
        type=Path,
        default=None,
        help="Path to recorded human timing JSON (positive integer minutes).",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run deterministic boundary algebra & validation self-tests.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output when --timing is provided.",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return _run_self_test()

    if args.timing is None:
        return _print_pending_summary()

    if not args.timing.is_file():
        print(f"ERROR: timing file not found: {args.timing}", file=sys.stderr)
        return 2
    try:
        raw = json.loads(args.timing.read_text(encoding="utf-8"))
        report = compute_full_m_audit_report(raw, EXP_DIR)
    except (json.JSONDecodeError, TimingValidationError) as exc:
        print(f"ERROR: invalid human timing input: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(_to_json_serializable(report), indent=2, ensure_ascii=False))
        return 0

    v = report["verdict"]
    at = report["audit_totals"]
    print("=== Exp B Human M_AUDIT & STOP-2 Verdict ===")
    print(
        f"  M_AUDIT total: D-Ledger={at['d_ledger_minutes']}m "
        f"({at['d_ledger_hours']}h), "
        f"D-Phi={at['d_phi_minutes']}m ({at['d_phi_hours']}h)"
    )
    for tid in TARGET_IDS:
        pm = report["per_target_minutes"][tid]
        pt = v["per_target"][tid]
        red = " [RED FLAG >4x]" if pt["local_gt_4x_red_flag"] else ""
        print(
            f"  {tid}: {pm['d_ledger_minutes']}m->{pm['d_phi_minutes']}m "
            f"| R_AUDIT={format_fraction(pt['r_audit'])} "
            f"| R_target={format_fraction(pt['r_target'])}{red}"
        )
    print(f"  R_LOC  = {format_fraction(v['r_loc'])}")
    print(f"  R_SPEC = {format_fraction(v['r_spec'])}")
    print(f"  R_AUDIT= {format_fraction(v['r_audit'])}")
    print(f"  R_comp = {format_fraction(v['r_comp'])}")
    print(f"  unique_captures = {v['unique_captures']}")
    print(f"  VERDICT: {v['verdict']} (triggers={v['triggers']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
