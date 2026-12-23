#!/usr/bin/env python3
"""Pre-frozen Stage 2 held-out scorer for T16-PLATFORM-RETURN-V1.

Locked into `FREEZE-SPEC-STAGE1.json` BEFORE any Stage 2 outcome file is fetched.
Executes:
- Hard Layer 1/2 contamination firewall (`CONTAMINATION_ERROR`)
- Exact Stage-1/Stage-2 SHA-256 lock verification
- T1 (McNemar + dynamic Holm-Bonferroni + K4 + Fragility Index + B0/B1/B2)
- T2 (Jonckheere-Terpstra seeded strictly from `FREEZE-SPEC-STAGE1.json` SHA-256)
- T3 (Complete-case Wilcoxon DP + strictly monotone exact sign test on min bounds)
- T4 (Zero-parameter `A5` quotient empirical split >= 3 pairs & LOO robust)
- PR-1 / PR-2, K_BASE / K_FPR / K_REV / K_BOTH_FAIL, Step 1 -> Step 6b tree
- SENS_ONE_PER_PARENT and SENS_UNFAMILIAR_ONLY sensitivity suites.

Pure Python 3.11+ stdlib, zero floats, zero bare `assert` statements.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from gate0_supply_audit import run_gate0_audit  # noqa: E402
from t16_engine.return_adjudicator import (  # noqa: E402
    adjudicate_step1_to_step6b,
    check_k_fpr_inflation,
    check_layer_contamination,
    classify_crucibles,
    classify_regime,
    compute_exact_accuracy,
    evaluate_rival_pair,
    evaluate_t2_jonckheere_terpstra,
    exact_mcnemar,
    exact_median,
    predict_b0_always_hold,
    predict_b1_majority_class_loo,
    predict_b2_shock_type_loo,
    predict_m_rp,
    predict_r1,
    predict_r2,
)
from t16_engine.schemas import (  # noqa: E402
    DISCOVERY_MANIFEST_SCHEMA,
    STAGE1_DUAL_AUDIT_SCHEMA,
    STAGE1_EVENTS_INDEX_SCHEMA,
    STAGE2_OUTCOMES_SCHEMA,
    ExactCohortCounts,
    SchemaError,
    canonical_json_dumps,
    compute_s_recourse,
    extract_block_b_bits,
    format_fraction,
    load_strict_json_file,
    parse_optional_fraction,
    parse_strict_bit,
    sha256_file,
)
from t16_engine.selection_inversion import (  # noqa: E402
    analyze_single_event_selection,
    evaluate_t3_selection_cohort,
)
from t16_engine.split_detector import (  # noqa: E402
    A5QuotientRecord,
    compute_a5_local_health_pass,
    detect_a5_quotient_empirical_splits,
)

EXP_DIR = SCRIPT_DIR.parent
DEFAULT_DISCOVERY_MANIFEST = EXP_DIR / "data" / "discovery_calibration" / "manifest.json"
DEFAULT_STAGE1_DIR = EXP_DIR / "data" / "heldout_validation" / "stage1_exante"
DEFAULT_STAGE2_FILE = EXP_DIR / "data" / "heldout_validation" / "stage2_outcomes" / "adjudicated_outcomes.json"
DEFAULT_STAGE1_FREEZE = EXP_DIR / "FREEZE-SPEC-STAGE1.json"
DEFAULT_OUTPUT_PATH = EXP_DIR / "results" / "heldout_validation_report.json"


def _parse_cohort(raw: Mapping[str, Any] | None) -> ExactCohortCounts | None:
    if raw is None:
        return None
    return ExactCohortCounts(
        n_pre_obj=raw["n_pre_obj"],
        n_ret_obj=raw["n_ret_obj"],
        n_unk_obj=raw["n_unk_obj"],
        n_pre_non=raw["n_pre_non"],
        n_ret_non=raw["n_ret_non"],
        n_unk_non=raw["n_unk_non"],
        retained_healthy_num=raw["retained_healthy_num"],
        retained_total_den=raw["retained_total_den"],
        pre_baseline_healthy_num=raw["pre_baseline_healthy_num"],
        full_pre_healthy_num=raw.get("full_pre_healthy_num"),
        fast_reversal_excluded=bool(raw.get("fast_reversal_excluded", False)),
        migrated_independent_alt=raw["migrated_independent_alt"],
        shifted_closed_rival=raw["shifted_closed_rival"],
        ceased_activity=raw["ceased_activity"],
        unknown_unverified=raw["unknown_unverified"],
    )


def _score_subset(
    rows: Sequence[dict[str, Any]],
    stage1_freeze_sha256: str,
    g0_obs_ii_passed: bool,
    gate0_passed: bool,
) -> dict[str, Any]:
    y_true = [r["R_e"] for r in rows]
    pred_rp = [r["pred_M_RP"] for r in rows]
    pred_r1 = [r["pred_R1"] for r in rows]
    pred_r2 = [r["pred_R2"] for r in rows]
    triggers = [r["trigger_id"] for r in rows]
    strata = [r["stratum"] for r in rows]
    s_rec_list = [r["S_recourse_q"] for r in rows]
    cruc_r1 = [r["crucibles"]["D1"] or r["crucibles"]["D2"] for r in rows]
    cruc_r2 = [r["crucibles"]["D3"] for r in rows]
    unresolved = [bool(r["dual_coding_unresolved"]) for r in rows]

    pred_b0 = predict_b0_always_hold(len(rows))
    pred_b1 = predict_b1_majority_class_loo(y_true)
    pred_b2 = predict_b2_shock_type_loo(triggers, y_true)

    acc_rp = compute_exact_accuracy(y_true, pred_rp)
    acc_r1 = compute_exact_accuracy(y_true, pred_r1)
    acc_r2 = compute_exact_accuracy(y_true, pred_r2)
    acc_b0 = compute_exact_accuracy(y_true, pred_b0)
    acc_b1 = compute_exact_accuracy(y_true, pred_b1)
    acc_b2 = compute_exact_accuracy(y_true, pred_b2)

    k_base_triggered = (acc_rp is None) or (acc_b0 is None) or (acc_rp <= acc_b0)
    k_fpr = check_k_fpr_inflation(y_true, pred_rp, pred_r1)

    t1 = evaluate_rival_pair(
        y_true, pred_rp, pred_r1, pred_r2, cruc_r1, cruc_r2, unresolved
    )
    t2 = evaluate_t2_jonckheere_terpstra(
        s_rec_list, y_true, strata, stage1_freeze_sha256
    )

    # T3 selection cohort
    sel_analyses = [
        analyze_single_event_selection(r["event_id"], r["cohort_obj"])
        for r in rows
        if r["cohort_obj"] is not None
    ]
    t3 = evaluate_t3_selection_cohort(sel_analyses)

    # T4 A5 quotient empirical splits
    t4_recs = [
        A5QuotientRecord(
            event_id=r["event_id"],
            checkpoint=r["pre_bifurcation_checkpoint"],
            a1_rev_yoy=r["a1_pre_bif"],
            a4_active_delta=r["a4_pre_bif"],
            a5_pass=r["a5_pass"],
            outcome_return_dir=r["R_e"],
        )
        for r in rows
    ]
    t4 = detect_a5_quotient_empirical_splits(t4_recs)

    # PR-1: HIGH_RECOURSE tightening rate >= LOW_RECOURSE tightening rate
    high_y = [r["R_e"] for r in rows if r["regime"] == "HIGH_RECOURSE_CONTESTABLE" and r["R_e"] is not None]
    low_y = [r["R_e"] for r in rows if r["regime"] == "LOW_RECOURSE_LOCKED" and r["R_e"] is not None]
    high_tight_rate = Fraction(sum(1 for y in high_y if y == 1), len(high_y)) if high_y else None
    low_tight_rate = Fraction(sum(1 for y in low_y if y == 1), len(low_y)) if low_y else None
    pr1_triggered = (
        (high_tight_rate is not None)
        and (low_tight_rate is not None)
        and (high_tight_rate >= low_tight_rate)
    )

    # PR-2: R3 substitution median >= 3/4 and C2 median >= 0 on LOW_RECOURSE_LOCKED
    low_r3a = [
        r["R3a_q"]
        for r in rows
        if r["regime"] == "LOW_RECOURSE_LOCKED" and r["R3a_q"] is not None
    ]
    low_c2 = [
        Fraction(r["C2"], 1)
        for r in rows
        if r["regime"] == "LOW_RECOURSE_LOCKED" and r["C2"] is not None
    ]
    med_r3a = exact_median(low_r3a)
    med_c2 = exact_median(low_c2)
    pr2_triggered = (
        g0_obs_ii_passed
        and (med_r3a is not None)
        and (med_c2 is not None)
        and (med_r3a >= Fraction(3, 4))
        and (med_c2 >= Fraction(0, 1))
    )

    decision = adjudicate_step1_to_step6b(
        gate0_passed=gate0_passed,
        g0_obs_ii_passed=g0_obs_ii_passed,
        pr1_triggered=pr1_triggered,
        pr2_triggered=pr2_triggered,
        k_base_triggered=k_base_triggered,
        k_fpr_triggered=bool(k_fpr["triggered"]),
        state_r1=t1["R1"]["state"],
        state_r2=t1["R2"]["state"],
        pass_t2=bool(t2["pass_t2"]),
        pass_t4=bool(t4["pass_t4"]),
    )

    def _fmt_opt(q: Fraction | None) -> str | None:
        return format_fraction(q) if q is not None else None

    return {
        "n_events": len(rows),
        "decision": decision,
        "accuracies": {
            "M_RP": _fmt_opt(acc_rp),
            "R1": _fmt_opt(acc_r1),
            "R2": _fmt_opt(acc_r2),
            "B0_always_hold": _fmt_opt(acc_b0),
            "B1_majority_class_loo": _fmt_opt(acc_b1),
            "B2_shock_type_loo": _fmt_opt(acc_b2),
        },
        "simple_baseline_mcnemar": {
            "vs_B0": {k: v for k, v in exact_mcnemar(y_true, pred_rp, pred_b0).items() if k != "_p_q"},
            "vs_B1": {k: v for k, v in exact_mcnemar(y_true, pred_rp, pred_b1).items() if k != "_p_q"},
            "vs_B2": {k: v for k, v in exact_mcnemar(y_true, pred_rp, pred_b2).items() if k != "_p_q"},
        },
        "premises": {
            "PR1_high_tight_rate": _fmt_opt(high_tight_rate),
            "PR1_low_tight_rate": _fmt_opt(low_tight_rate),
            "PR1_triggered": pr1_triggered,
            "PR2_status": "EVALUATED" if g0_obs_ii_passed else "UNOBSERVED_TELEMETRY_LIMITED",
            "PR2_low_median_R3a": _fmt_opt(med_r3a),
            "PR2_low_median_C2": _fmt_opt(med_c2),
            "PR2_triggered": pr2_triggered,
            "K_BASE_triggered": k_base_triggered,
            "K_FPR": k_fpr,
        },
        "T1": t1,
        "T2": t2,
        "T3": t3,
        "T4": t4,
    }


def score_heldout(
    discovery_manifest_path: Path = DEFAULT_DISCOVERY_MANIFEST,
    stage1_dir: Path = DEFAULT_STAGE1_DIR,
    stage2_file: Path = DEFAULT_STAGE2_FILE,
    stage1_freeze_path: Path = DEFAULT_STAGE1_FREEZE,
) -> dict[str, Any]:
    """Execute full Layer 2 Stage 2 held-out scoring with hard Gate 0 & quarantine guards."""
    gate0 = run_gate0_audit(discovery_manifest_path, stage1_dir)
    if gate0["gate0_verdict"] != "PASS_GATE0":
        return {
            "schema": "t16-heldout-validation-report/v1",
            "experiment_id": "T16-PLATFORM-RETURN-V1",
            "registration_kind": "pre-analysis registration on retrospective public data (not prospective)",
            "decision": adjudicate_step1_to_step6b(
                gate0_passed=False,
                g0_obs_ii_passed=bool(gate0["g0_obs_ii_telemetry_pass"]),
                pr1_triggered=False,
                pr2_triggered=False,
                k_base_triggered=False,
                k_fpr_triggered=False,
                state_r1="UNDERPOWERED",
                state_r2="UNDERPOWERED",
                pass_t2=False,
                pass_t4=False,
            ),
            "gate0_audit": gate0,
            "note": "Gate 0 SUPPLY_LIMITED hard stop; zero Stage 2 outcome scoring executed.",
        }

    if not stage1_freeze_path.is_file():
        raise SchemaError(f"FREEZE-SPEC-STAGE1.json required before Stage 2 scoring: {stage1_freeze_path}")
    stage1_freeze_sha = sha256_file(stage1_freeze_path)

    manifest = load_strict_json_file(discovery_manifest_path)
    if manifest.get("schema") != DISCOVERY_MANIFEST_SCHEMA:
        raise SchemaError("unexpected discovery manifest schema")
    events_index = load_strict_json_file(stage1_dir / "events_index.json")
    if events_index.get("schema") != STAGE1_EVENTS_INDEX_SCHEMA:
        raise SchemaError("unexpected events_index schema")
    dual_doc = load_strict_json_file(stage1_dir / "stage1_dual_coding_audit.json")
    if dual_doc.get("schema") != STAGE1_DUAL_AUDIT_SCHEMA:
        raise SchemaError("unexpected stage1_dual_coding_audit schema")
    stage2_doc = load_strict_json_file(stage2_file)
    if stage2_doc.get("schema") != STAGE2_OUTCOMES_SCHEMA:
        raise SchemaError("unexpected stage2 outcomes schema")

    all_events = list(events_index["events"])
    check_layer_contamination(manifest, all_events)

    s1_by_id = {str(e["event_id"]): e for e in dual_doc["adjudicated_entries"]}
    s2_by_id = {str(e["event_id"]): e for e in stage2_doc["entries"]}

    primary_rows: list[dict[str, Any]] = []
    c4_summary: dict[str, int] = {}

    for ev in all_events:
        if bool(ev.get("conglomerate_sensitivity", False)):
            continue
        eid = str(ev["event_id"])
        if eid not in s1_by_id or eid not in s2_by_id:
            raise SchemaError(f"missing Stage 1 or Stage 2 entry for {eid}")
        r1_rec = s1_by_id[eid]
        r2_rec = s2_by_id[eid]

        bits = extract_block_b_bits(r1_rec["block_b"])
        s_rec = compute_s_recourse(bits)
        riv = r1_rec["rivals"]
        r1a = parse_strict_bit(riv["R1a_high_conc"], f"{eid}.R1a")
        r1b = parse_strict_bit(riv["R1b_fin_pressure"], f"{eid}.R1b")
        r2a = parse_strict_bit(riv["R2a_subsidy_unwind"], f"{eid}.R2a")
        r2b = parse_strict_bit(riv["R2b_infra_cost_shock"], f"{eid}.R2b")
        r2c = parse_strict_bit(riv["R2c_lifecycle_mature"], f"{eid}.R2c")

        a_post = r2_rec.get("a_post", {})
        chk = str(a_post.get("pre_bifurcation_checkpoint", "12m"))
        a1_key = f"A1_rev_yoy_{chk}"
        a4_key = f"A4_active_users_delta_{chk}"
        a1_q = parse_optional_fraction(a_post.get(a1_key), f"{eid}.{a1_key}")
        a4_q = parse_optional_fraction(a_post.get(a4_key), f"{eid}.{a4_key}")
        a5_pass = compute_a5_local_health_pass(a1_q, a4_q)

        for tag in r2_rec.get("C4_return_channel_evidence", []):
            c4_summary[str(tag)] = c4_summary.get(str(tag), 0) + 1

        primary_rows.append(
            {
                "event_id": eid,
                "t0_utc": str(ev["t0_utc"]),
                "parent_cik_or_id": str(ev["parent_cik_or_id"]).lower(),
                "stratum": str(ev["stratum"]),
                "trigger_id": str(ev["trigger_id"]),
                "coder_prior_familiarity": str(r1_rec["coder_prior_familiarity"]),
                "S_recourse_q": s_rec,
                "regime": classify_regime(bits),
                "pred_M_RP": predict_m_rp(bits),
                "pred_R1": predict_r1(r1a, r1b),
                "pred_R2": predict_r2(r2a, r2b, r2c),
                "crucibles": classify_crucibles(bits, r1a, r1b, r2a, r2b, r2c),
                "R_e": r2_rec.get("R_e"),
                "C2": r2_rec.get("C2_recourse_delta"),
                "R3a_q": parse_optional_fraction(
                    r2_rec.get("R3a_ecosystem_substitution_rate"), f"{eid}.R3a"
                ),
                "pre_bifurcation_checkpoint": chk,
                "a1_pre_bif": a1_q,
                "a4_pre_bif": a4_q,
                "a5_pass": a5_pass,
                "cohort_obj": _parse_cohort(r2_rec.get("cohort")),
                "dual_coding_unresolved": bool(r2_rec.get("dual_coding_unresolved", False)),
            }
        )

    g0_obs_ii = bool(gate0["g0_obs_ii_telemetry_pass"])
    main_res = _score_subset(primary_rows, stage1_freeze_sha, g0_obs_ii, gate0_passed=True)

    # SENS_ONE_PER_PARENT: earliest t0 per distinct parent
    earliest_by_parent: dict[str, dict[str, Any]] = {}
    for row in sorted(primary_rows, key=lambda r: (r["t0_utc"], r["event_id"])):
        earliest_by_parent.setdefault(row["parent_cik_or_id"], row)
    sens_one_parent = _score_subset(
        list(earliest_by_parent.values()), stage1_freeze_sha, g0_obs_ii, gate0_passed=True
    )

    # SENS_UNFAMILIAR_ONLY: drop any event marked FULL prior familiarity
    unfam_rows = [r for r in primary_rows if r["coder_prior_familiarity"] != "FULL"]
    sens_unfamiliar = _score_subset(unfam_rows, stage1_freeze_sha, g0_obs_ii, gate0_passed=True)

    return {
        "schema": "t16-heldout-validation-report/v1",
        "experiment_id": "T16-PLATFORM-RETURN-V1",
        "registration_kind": "pre-analysis registration on retrospective public data (not prospective)",
        "stage1_freeze_sha256": stage1_freeze_sha,
        "decision": main_res["decision"],
        "primary": main_res,
        "sensitivities": {
            "SENS_ONE_PER_PARENT": sens_one_parent,
            "SENS_UNFAMILIAR_ONLY": sens_unfamiliar,
        },
        "C4_return_channel_evidence_counts": c4_summary,
        "causal_boundary_note": (
            "T1/T2 test out-of-sample predictive association of ex-ante recourse structure; "
            "recursive causal closure requires upstream C4 channel evidence (unmapped_yet where absent)."
        ),
        "walls": [
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        ],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="T16 Stage 2 Pre-Frozen Held-Out Scorer")
    parser.add_argument("--discovery-manifest", type=Path, default=DEFAULT_DISCOVERY_MANIFEST)
    parser.add_argument("--stage1-dir", type=Path, default=DEFAULT_STAGE1_DIR)
    parser.add_argument("--stage2-file", type=Path, default=DEFAULT_STAGE2_FILE)
    parser.add_argument("--stage1-freeze", type=Path, default=DEFAULT_STAGE1_FREEZE)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    report = score_heldout(
        args.discovery_manifest,
        args.stage1_dir,
        args.stage2_file,
        args.stage1_freeze,
    )
    rendered = canonical_json_dumps(report)

    if args.check:
        if not args.output.is_file():
            sys.stderr.write(f"CHECK FAILED: missing {args.output}\n")
            return 1
        if args.output.read_text(encoding="utf-8") != rendered:
            sys.stderr.write(f"CHECK FAILED: byte mismatch vs {args.output}\n")
            return 1
        sys.stdout.write(
            f"CHECK PASS: verdict={report['decision']['protocol_verdict']}\n"
        )
        return 0

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    sys.stdout.write(
        f"WROTE {args.output}: verdict={report['decision']['protocol_verdict']}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
