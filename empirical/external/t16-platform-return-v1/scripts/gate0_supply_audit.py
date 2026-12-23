#!/usr/bin/env python3
"""Gate 0 supply, decontamination, IRR, and R1/R2 distinguishability pre-check.

Reads ONLY Stage 1 (`<= t0`) artifacts and Layer 1 Discovery quarantine manifest.
NEVER accesses Stage 2 outcome files. Pure Python 3.11+ stdlib, zero floats,
zero bare `assert` statements (`python3 -B -O` and `PATH=""` safe).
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

from t16_engine.return_adjudicator import (  # noqa: E402
    check_layer_contamination,
    classify_crucibles,
    classify_regime,
    predict_m_rp,
    predict_r1,
    predict_r2,
)
from t16_engine.schemas import (  # noqa: E402
    BLOCK_B_PRIMITIVE_KEYS,
    DISCOVERY_MANIFEST_SCHEMA,
    SAMPLING_ATTRITION_SCHEMA,
    STAGE1_CODER_SCHEMA,
    STAGE1_DUAL_AUDIT_SCHEMA,
    STAGE1_EVENTS_INDEX_SCHEMA,
    SchemaError,
    canonical_json_dumps,
    compute_s_recourse,
    extract_block_b_bits,
    format_fraction,
    load_strict_json_file,
    parse_optional_fraction,
    parse_strict_bit,
    parse_strict_int,
)

EXP_DIR = SCRIPT_DIR.parent
DEFAULT_DISCOVERY_MANIFEST = EXP_DIR / "data" / "discovery_calibration" / "manifest.json"
DEFAULT_STAGE1_DIR = EXP_DIR / "data" / "heldout_validation" / "stage1_exante"
DEFAULT_OUTPUT_PATH = EXP_DIR / "results" / "gate0_supply_audit.json"

G0_MIN_EVENTS = 24
G0_MIN_PARENTS = 16
G0_MIN_PER_STRATUM = 4
G0_MIN_LOW_RECOURSE = 8
G0_MIN_HIGH_RECOURSE = 8
G0_MIN_D1_UNION_D2 = 12
G0_MIN_D1 = 4
G0_MIN_D2 = 4
G0_MIN_D3_DISAGREE = 12
G0_MIN_D3 = 6
G0_MIN_APRE_FRACTION = Fraction(3, 4)
G0_MIN_PUBLIC_COHORT_EVENTS = 10
G0_MIN_COHORT_SIZE = 20
G0_MIN_COHORT_TRACK_RATE = Fraction(3, 4)
G0_MIN_IRR_EXACT = Fraction(9, 10)
G0_MIN_IRR_PRIMITIVE = Fraction(17, 20)


def _has_a_pre_baseline(a_pre: Mapping[str, Any]) -> bool:
    rev_2fy = a_pre.get("A0_pre_rev_2fy_cents")
    has_rev = (
        isinstance(rev_2fy, list)
        and len(rev_2fy) == 2
        and any(v is not None for v in rev_2fy)
    )
    has_margin = a_pre.get("A0_pre_op_margin_bps") is not None
    has_cogs = a_pre.get("A0_pre_cogs_ratio") is not None
    has_active = a_pre.get("A0_pre_active_users") is not None
    return has_rev or has_margin or has_cogs or has_active


def _has_valid_u_pre(pre_coh: Mapping[str, Any]) -> bool:
    if pre_coh.get("has_public_u_pre") is not True:
        return False
    size = pre_coh.get("u_pre_size")
    if size is None or parse_strict_int(size, "u_pre_size") < G0_MIN_COHORT_SIZE:
        return False
    rate = parse_optional_fraction(
        pre_coh.get("pre_baseline_trackable_rate"), "pre_baseline_trackable_rate"
    )
    return (rate is not None) and (rate >= G0_MIN_COHORT_TRACK_RATE)


def compute_stage1_irr(
    coder_a_entries: Sequence[Mapping[str, Any]],
    coder_b_entries: Sequence[Mapping[str, Any]],
    primary_event_ids: Sequence[str],
) -> dict[str, Any]:
    """Independently compute Block B exact & per-primitive agreement between Coder A and Coder B."""
    map_a = {str(e["event_id"]): e for e in coder_a_entries}
    map_b = {str(e["event_id"]): e for e in coder_b_entries}
    n = len(primary_event_ids)
    if n == 0:
        return {
            "status": "NO_PRIMARY_EVENTS",
            "evaluated_events": 0,
            "exact_match_rate": None,
            "per_primitive_rates": {},
            "passed": False,
        }
    missing_a = [eid for eid in primary_event_ids if eid not in map_a]
    missing_b = [eid for eid in primary_event_ids if eid not in map_b]
    if missing_a or missing_b:
        return {
            "status": "INCOMPLETE_DUAL_CODING",
            "evaluated_events": n,
            "missing_coder_a": missing_a,
            "missing_coder_b": missing_b,
            "exact_match_rate": None,
            "per_primitive_rates": {},
            "passed": False,
        }

    exact_hits = 0
    prim_hits = {k: 0 for k in BLOCK_B_PRIMITIVE_KEYS}
    for eid in primary_event_ids:
        bits_a = extract_block_b_bits(map_a[eid]["block_b"])
        bits_b = extract_block_b_bits(map_b[eid]["block_b"])
        if bits_a == bits_b:
            exact_hits += 1
        for k, ba, bb in zip(BLOCK_B_PRIMITIVE_KEYS, bits_a, bits_b):
            if ba == bb:
                prim_hits[k] += 1

    exact_rate = Fraction(exact_hits, n)
    prim_rates_q = {k: Fraction(v, n) for k, v in prim_hits.items()}
    passed = (exact_rate >= G0_MIN_IRR_EXACT) and all(
        r >= G0_MIN_IRR_PRIMITIVE for r in prim_rates_q.values()
    )
    return {
        "status": "COMPUTED",
        "evaluated_events": n,
        "exact_matches": exact_hits,
        "exact_match_rate": format_fraction(exact_rate),
        "per_primitive_rates": {k: format_fraction(r) for k, r in prim_rates_q.items()},
        "passed": passed,
    }


def run_gate0_audit(
    discovery_manifest_path: Path = DEFAULT_DISCOVERY_MANIFEST,
    stage1_dir: Path = DEFAULT_STAGE1_DIR,
) -> dict[str, Any]:
    """Run deterministic Gate 0 audit strictly from Stage 1 files + Layer 1 manifest."""
    manifest = load_strict_json_file(discovery_manifest_path)
    if manifest.get("schema") != DISCOVERY_MANIFEST_SCHEMA:
        raise SchemaError(f"unexpected discovery manifest schema: {manifest.get('schema')!r}")

    events_index = load_strict_json_file(stage1_dir / "events_index.json")
    if events_index.get("schema") != STAGE1_EVENTS_INDEX_SCHEMA:
        raise SchemaError(f"unexpected events_index schema: {events_index.get('schema')!r}")

    all_events: list[dict[str, Any]] = list(events_index.get("events", []))
    # Hard contamination check over ALL events in Stage 1 index
    check_layer_contamination(manifest, all_events)

    # Primary sample excludes conglomerate_sensitivity=True
    primary_events = [e for e in all_events if not bool(e.get("conglomerate_sensitivity", False))]
    primary_ids = [str(e["event_id"]) for e in primary_events]

    # Load adjudicated entries if dual audit exists, else fall back to coder_a for supply inspection
    dual_path = stage1_dir / "stage1_dual_coding_audit.json"
    coder_a_path = stage1_dir / "coder_a_exante.json"
    coder_b_path = stage1_dir / "coder_b_exante.json"
    attrition_path = stage1_dir / "sampling_attrition_log.json"

    coder_a_doc = load_strict_json_file(coder_a_path)
    if coder_a_doc.get("schema") != STAGE1_CODER_SCHEMA:
        raise SchemaError(f"unexpected coder_a schema: {coder_a_doc.get('schema')!r}")
    coder_a_entries = list(coder_a_doc.get("entries", []))

    if dual_path.is_file():
        dual_doc = load_strict_json_file(dual_path)
        if dual_doc.get("schema") != STAGE1_DUAL_AUDIT_SCHEMA:
            raise SchemaError(f"unexpected dual audit schema: {dual_doc.get('schema')!r}")
        active_entries = list(dual_doc.get("adjudicated_entries", []))
        coding_source = "stage1_dual_coding_audit.json"
    else:
        active_entries = coder_a_entries
        coding_source = "coder_a_exante.json (single-coder pre-check)"

    if coder_b_path.is_file():
        coder_b_doc = load_strict_json_file(coder_b_path)
        if coder_b_doc.get("schema") != STAGE1_CODER_SCHEMA:
            raise SchemaError(f"unexpected coder_b schema: {coder_b_doc.get('schema')!r}")
        irr_report = compute_stage1_irr(
            coder_a_entries, list(coder_b_doc.get("entries", [])), primary_ids
        )
    else:
        irr_report = {
            "status": "PENDING_CODER_B",
            "evaluated_events": len(primary_ids),
            "exact_match_rate": None,
            "per_primitive_rates": {},
            "passed": False,
        }

    attrition_summary: dict[str, Any] | None = None
    if attrition_path.is_file():
        attr_doc = load_strict_json_file(attrition_path)
        if attr_doc.get("schema") != SAMPLING_ATTRITION_SCHEMA:
            raise SchemaError(f"unexpected attrition schema: {attr_doc.get('schema')!r}")
        attrition_summary = attr_doc

    entries_by_id = {str(item["event_id"]): item for item in active_entries}
    for eid in primary_ids:
        if eid not in entries_by_id:
            raise SchemaError(f"primary event {eid} missing from {coding_source}")

    strata_counts = {"S1": 0, "S2": 0, "S3": 0}
    distinct_parents: set[str] = set()
    regime_counts = {
        "LOW_RECOURSE_LOCKED": 0,
        "INTERMEDIATE": 0,
        "HIGH_RECOURSE_CONTESTABLE": 0,
    }
    crucible_counts = {
        "D1": 0,
        "D2": 0,
        "D1_union_D2": 0,
        "D_R1_disagree": 0,
        "D3": 0,
        "D3_disagree": 0,
    }
    a_pre_ok_count = 0
    u_pre_ok_count = 0
    per_event_summary: list[dict[str, Any]] = []

    for ev in primary_events:
        eid = str(ev["event_id"])
        st = str(ev["stratum"])
        if st not in strata_counts:
            raise SchemaError(f"invalid stratum {st!r} for {eid}")
        strata_counts[st] += 1
        distinct_parents.add(str(ev["parent_cik_or_id"]).lower())

        rec = entries_by_id[eid]
        bits = extract_block_b_bits(rec["block_b"])
        s_rec = compute_s_recourse(bits)
        reg = classify_regime(bits)
        regime_counts[reg] += 1

        riv = rec["rivals"]
        r1a = parse_strict_bit(riv["R1a_high_conc"], f"{eid}.R1a")
        r1b = parse_strict_bit(riv["R1b_fin_pressure"], f"{eid}.R1b")
        r2a = parse_strict_bit(riv["R2a_subsidy_unwind"], f"{eid}.R2a")
        r2b = parse_strict_bit(riv["R2b_infra_cost_shock"], f"{eid}.R2b")
        r2c = parse_strict_bit(riv["R2c_lifecycle_mature"], f"{eid}.R2c")

        cruc = classify_crucibles(bits, r1a, r1b, r2a, r2b, r2c)
        if cruc["D1"]:
            crucible_counts["D1"] += 1
        if cruc["D2"]:
            crucible_counts["D2"] += 1
        if cruc["D1"] or cruc["D2"]:
            crucible_counts["D1_union_D2"] += 1
        if cruc["D_R1_disagree"]:
            crucible_counts["D_R1_disagree"] += 1
        if cruc["D3"]:
            crucible_counts["D3"] += 1
        if cruc["D3_disagree"]:
            crucible_counts["D3_disagree"] += 1

        a_pre_ok = _has_a_pre_baseline(rec.get("a_pre", {}))
        u_pre_ok = _has_valid_u_pre(rec.get("pre_cohort_availability", {}))
        if a_pre_ok:
            a_pre_ok_count += 1
        if u_pre_ok:
            u_pre_ok_count += 1

        per_event_summary.append(
            {
                "event_id": eid,
                "stratum": st,
                "parent_cik_or_id": str(ev["parent_cik_or_id"]),
                "S_recourse": format_fraction(s_rec),
                "regime": reg,
                "pred_M_RP": predict_m_rp(bits),
                "pred_R1": predict_r1(r1a, r1b),
                "pred_R2": predict_r2(r2a, r2b, r2c),
                "crucibles": cruc,
                "has_a_pre_baseline": a_pre_ok,
                "has_valid_u_pre": u_pre_ok,
                "coder_prior_familiarity": str(rec.get("coder_prior_familiarity", "UNKNOWN")),
            }
        )

    n_val = len(primary_events)
    n_parents = len(distinct_parents)
    g0_n_pass = (
        (n_val >= G0_MIN_EVENTS)
        and (n_parents >= G0_MIN_PARENTS)
        and all(c >= G0_MIN_PER_STRATUM for c in strata_counts.values())
    )
    g0_var_pass = (
        regime_counts["LOW_RECOURSE_LOCKED"] >= G0_MIN_LOW_RECOURSE
        and regime_counts["HIGH_RECOURSE_CONTESTABLE"] >= G0_MIN_HIGH_RECOURSE
    )
    g0_diff_pass = (
        crucible_counts["D1_union_D2"] >= G0_MIN_D1_UNION_D2
        and crucible_counts["D1"] >= G0_MIN_D1
        and crucible_counts["D2"] >= G0_MIN_D2
        and crucible_counts["D3_disagree"] >= G0_MIN_D3_DISAGREE
        and crucible_counts["D3"] >= G0_MIN_D3
    )
    a_pre_rate = Fraction(a_pre_ok_count, n_val) if n_val > 0 else Fraction(0, 1)
    g0_obs_i_pass = (n_val > 0) and (a_pre_rate >= G0_MIN_APRE_FRACTION)
    g0_obs_ii_pass = u_pre_ok_count >= G0_MIN_PUBLIC_COHORT_EVENTS
    g0_irr_pass = bool(irr_report["passed"])

    hard_gates = {
        "G0_N": g0_n_pass,
        "G0_VAR": g0_var_pass,
        "G0_DIFF": g0_diff_pass,
        "G0_OBS_i_A_Pre": g0_obs_i_pass,
        "G0_IRR": g0_irr_pass,
    }
    failed_hard = [k for k, ok in hard_gates.items() if not ok]
    gate0_passed = len(failed_hard) == 0

    return {
        "schema": "t16-gate0-supply-audit/v1",
        "experiment_id": "T16-PLATFORM-RETURN-V1",
        "coding_source": coding_source,
        "gate0_verdict": "PASS_GATE0" if gate0_passed else "SUPPLY_LIMITED",
        "status_manifest_overall_verdict": "INCONCLUSIVE" if not gate0_passed else "PENDING_STAGE2",
        "failed_hard_gates": failed_hard,
        "hard_gates": hard_gates,
        "g0_obs_ii_telemetry_pass": g0_obs_ii_pass,
        "telemetry_cap_note": (
            "G0-OBS(ii) met: H_SC and PR-2 eligible"
            if g0_obs_ii_pass
            else "G0-OBS(ii) SUPPLY_LIMITED_TELEMETRY: H_SC/PR-2 locked, main verdict capped at PARTIAL"
        ),
        "counts": {
            "total_stage1_events_including_conglomerate_sens": len(all_events),
            "N_val_primary": n_val,
            "distinct_primary_parents": n_parents,
            "strata": strata_counts,
            "regimes": regime_counts,
            "crucibles": crucible_counts,
            "a_pre_baseline_count": a_pre_ok_count,
            "a_pre_baseline_rate": format_fraction(a_pre_rate),
            "public_u_pre_count": u_pre_ok_count,
        },
        "irr_report": irr_report,
        "attrition_log_snapshot": attrition_summary,
        "per_event_stage1_summary": per_event_summary,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="T16 Gate 0 Supply & Distinguishability Audit")
    parser.add_argument("--discovery-manifest", type=Path, default=DEFAULT_DISCOVERY_MANIFEST)
    parser.add_argument("--stage1-dir", type=Path, default=DEFAULT_STAGE1_DIR)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Replay deterministically and verify byte-exact equality with existing output JSON",
    )
    args = parser.parse_args(argv)

    report = run_gate0_audit(args.discovery_manifest, args.stage1_dir)
    rendered = canonical_json_dumps(report)

    if args.check:
        if not args.output.is_file():
            sys.stderr.write(f"CHECK FAILED: output missing: {args.output}\n")
            return 1
        existing = args.output.read_text(encoding="utf-8")
        if existing != rendered:
            sys.stderr.write(f"CHECK FAILED: byte mismatch vs {args.output}\n")
            return 1
        sys.stdout.write(
            f"CHECK PASS: gate0_verdict={report['gate0_verdict']} "
            f"N_val={report['counts']['N_val_primary']} failed={report['failed_hard_gates']}\n"
        )
        return 0

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    sys.stdout.write(
        f"WROTE {args.output}: gate0_verdict={report['gate0_verdict']} "
        f"N_val={report['counts']['N_val_primary']} failed={report['failed_hard_gates']}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
