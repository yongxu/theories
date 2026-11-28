#!/usr/bin/env python3
"""Executable Premise Standardization Dry-Run Tool (Read-Only over Live Records).

AI-written (27 November 2026, Synergy Front, branch feat/synergy-front-20261127).
Pure Python 3 standard library only, deterministic, ``-B -O``-safe. Zero ``assert`` statements.

Reads ``hypothesis_clusters.json``, ``FLAGSHIP-SPINE-SPEC.json``,
``theories/becoming/results/atlas/JOINS.md``, and all 614 ``theories/becoming/results/records/*.json``
strictly read-only (zero mutations to live records), and emits a dry-run standardization plan
into ``premise_standardization_plan.json`` (supporting ``--write`` and ``--check``).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import analyze_spine_and_hypotheses as analyzer  # noqa: E402

OUT_PLAN_JSON: Path = HERE / "premise_standardization_plan.json"

BOILERPLATE_TEMPLATE_IDS: tuple[str, ...] = (
    "T01_zero_axiom_init_core",
    "T02_discrete_steps_from_zero",
    "T03_nat_amounts_levels",
    "T04_decidable_equality_predicates",
    "T05_finite_listed_distinct",
    "T22_mathlib_real_prob_operator",
)
BOILERPLATE_SET: frozenset[str] = frozenset(BOILERPLATE_TEMPLATE_IDS)


def _short_tag(template_id: str) -> str:
    return template_id.split("_", 1)[0]


def _parse_joins_live_hypothesis_counts(joins_path: Path) -> tuple[int, int]:
    """Parse exact (live_hypotheses, distinct_wordings) counts from JOINS.md."""
    text = joins_path.read_text(encoding="utf-8")
    m = re.search(
        r"\|\s*Live hypotheses, and their distinct wordings\s*\|\s*([\d,]+),\s*([\d,]+)\s*\|",
        text,
    )
    if m is None:
        raise ValueError(f"Could not find live hypothesis parity row in {joins_path}")
    return int(m.group(1).replace(",", "")), int(m.group(2).replace(",", ""))


def _classify_record_spine_tier(
    record_data: dict[str, Any],
    flagship_sources: set[str],
    periphery_sources: set[str],
) -> str:
    src = str(record_data.get("canonical_source") or "").strip()
    if src in flagship_sources:
        return "flagship_core"
    if src in periphery_sources:
        return "flagship_periphery"
    return "extended_ledger"


def _split_clauses_with_delims(en: str) -> list[str]:
    """Split English hypothesis into atomic clauses matching analyze_spine_and_hypotheses.py."""
    return [part.strip() for part in re.split(r"[;.]\s+", en) if part.strip()]


def build_standardization_plan(worktree: Path) -> dict[str, Any]:
    """Build deterministic dry-run premise standardization plan without modifying any record."""
    hyp_clusters_path = HERE / "hypothesis_clusters.json"
    spine_spec_path = HERE / "FLAGSHIP-SPINE-SPEC.json"
    joins_path = worktree / "theories/becoming/results/atlas/JOINS.md"
    records_dir = worktree / "theories/becoming/results/records"

    hyp_clusters = json.loads(hyp_clusters_path.read_text(encoding="utf-8"))
    spine_spec = json.loads(spine_spec_path.read_text(encoding="utf-8"))
    joins_total, joins_distinct = _parse_joins_live_hypothesis_counts(joins_path)

    # Index Flagship Spine canonical source paths (relative to repo root)
    lean_prefix = "experiments/integrated-correction/general-framework/generative-basis/lean/"
    flagship_sources: set[str] = set()
    periphery_sources: set[str] = set()
    for mod_entry in spine_spec["flagship_spine"]["modules"]:
        sp = mod_entry.get("source_path")
        if not sp:
            continue
        full_rel = lean_prefix + sp
        if str(mod_entry.get("layer", "")).startswith(("L0-universal", "L1-L3-", "L2-", "L3-")):
            periphery_sources.add(full_rel)
        else:
            flagship_sources.add(full_rel)

    tpl_list = analyzer.HYPOTHESIS_TEMPLATES
    tpl_regexes: dict[str, re.Pattern[str]] = {
        t["id"]: re.compile(t["regex"], re.I) for t in tpl_list
    }
    tpl_meta_by_id: dict[str, dict[str, str]] = {t["id"]: t for t in tpl_list}

    rec_files = sorted(records_dir.glob("*.json"))
    total_record_files = len(rec_files)
    live_records_count = 0
    non_live_records_count = 0

    all_live_wordings: list[str] = []
    matched_template_hyp_count = 0
    unmatched_residuals: list[dict[str, Any]] = []

    corpus_raw_clauses = 0
    corpus_raw_chars = 0
    corpus_factored_clauses = 0
    corpus_factored_chars = 0
    corpus_retained_clauses = 0
    corpus_retained_chars = 0
    corpus_compact_tag_chars = 0
    hyps_with_boilerplate = 0
    hyps_fully_factored = 0
    records_with_boilerplate = 0

    boilerplate_tag_clause_counts: Counter[str] = Counter()
    boilerplate_tag_record_counts: Counter[str] = Counter()
    boilerplate_tag_char_savings: Counter[str] = Counter()
    all_template_hyp_counts: Counter[str] = Counter()
    tier_stats: dict[str, dict[str, int]] = defaultdict(
        lambda: {
            "records": 0,
            "hypotheses": 0,
            "raw_clauses": 0,
            "raw_chars": 0,
            "factored_clauses": 0,
            "factored_chars": 0,
            "retained_clauses": 0,
            "retained_chars": 0,
        }
    )

    per_record_plans: list[dict[str, Any]] = []

    for rf in rec_files:
        rec = json.loads(rf.read_text(encoding="utf-8"))
        status = rec.get("status")
        if status in analyzer.NOT_LIVE_RECORD_STATUSES:
            non_live_records_count += 1
            continue

        live_records_count += 1
        rid = str(rec["id"])
        family = str(rec.get("family") or "")
        tier = _classify_record_spine_tier(rec, flagship_sources, periphery_sources)

        rec_tags_set: set[str] = set()
        rec_all_templates_set: set[str] = set()
        rec_residual_indices: list[int] = []
        rec_raw_clauses = 0
        rec_raw_chars = 0
        rec_factored_clauses = 0
        rec_factored_chars = 0
        rec_retained_clauses = 0
        rec_retained_chars = 0
        hyp_plans: list[dict[str, Any]] = []

        raw_hyps = rec.get("hypotheses") or []
        for idx, raw_h in enumerate(raw_hyps, 1):
            en = analyzer._extract_hyp_en(raw_h)
            all_live_wordings.append(en)
            h_raw_chars = len(en)
            rec_raw_chars += h_raw_chars
            corpus_raw_chars += h_raw_chars

            matched_full = [t["id"] for t in tpl_list if tpl_regexes[t["id"]].search(en)]
            for tid in matched_full:
                all_template_hyp_counts[tid] += 1
                rec_all_templates_set.add(_short_tag(tid))

            is_residual = len(matched_full) == 0
            if is_residual:
                rec_residual_indices.append(idx)
                unmatched_residuals.append(
                    {
                        "record_id": rid,
                        "hypothesis_index": idx,
                        "family": family,
                        "spine_tier": tier,
                        "en": en,
                        "skeleton": analyzer._normalize_skeleton(en),
                    }
                )
            else:
                matched_template_hyp_count += 1

            clauses = _split_clauses_with_delims(en)
            rec_raw_clauses += len(clauses)
            corpus_raw_clauses += len(clauses)

            factored_clauses: list[dict[str, Any]] = []
            retained_clauses: list[str] = []
            h_boiler_tags: set[str] = set()
            h_factored_chars = 0

            for clause in clauses:
                clause_matched = [t["id"] for t in tpl_list if tpl_regexes[t["id"]].search(clause)]
                clause_boiler = [tid for tid in clause_matched if tid in BOILERPLATE_SET]
                clause_semantic = [tid for tid in clause_matched if tid not in BOILERPLATE_SET]
                # Rule 1 conservative guard: only factor clauses that match boilerplate tags
                # and carry zero domain/semantic template hits.
                if clause_boiler and not clause_semantic:
                    short_tags = sorted(_short_tag(tid) for tid in clause_boiler)
                    for st in short_tags:
                        h_boiler_tags.add(st)
                        rec_tags_set.add(st)
                        boilerplate_tag_clause_counts[st] += 1
                        boilerplate_tag_char_savings[st] += len(clause)
                    factored_clauses.append(
                        {
                            "clause": clause,
                            "tags": short_tags,
                            "chars": len(clause),
                        }
                    )
                    h_factored_chars += len(clause)
                    rec_factored_clauses += 1
                    corpus_factored_clauses += 1
                    rec_factored_chars += len(clause)
                    corpus_factored_chars += len(clause)
                else:
                    retained_clauses.append(clause)
                    rec_retained_clauses += 1
                    corpus_retained_clauses += 1

            if factored_clauses:
                hyps_with_boilerplate += 1
            if factored_clauses and not retained_clauses:
                hyps_fully_factored += 1

            retained_prose = "; ".join(retained_clauses) if retained_clauses else None
            h_retained_chars = len(retained_prose) if retained_prose is not None else 0
            rec_retained_chars += h_retained_chars
            corpus_retained_chars += h_retained_chars

            hyp_plans.append(
                {
                    "idx": idx,
                    "matched_templates": [_short_tag(tid) for tid in matched_full],
                    "is_residual": is_residual,
                    "boilerplate_tags": sorted(h_boiler_tags),
                    "raw_clauses": len(clauses),
                    "raw_chars": h_raw_chars,
                    "factored_clauses": factored_clauses,
                    "factored_boilerplate_chars": h_factored_chars,
                    "retained_clauses": retained_clauses,
                    "retained_prose": retained_prose,
                    "retained_chars": h_retained_chars,
                    "fully_factored_to_tags": bool(factored_clauses and not retained_clauses),
                }
            )

        sorted_rec_tags = sorted(rec_tags_set)
        for st in sorted_rec_tags:
            boilerplate_tag_record_counts[st] += 1
        if sorted_rec_tags:
            records_with_boilerplate += 1

        tag_json_chars = len(json.dumps(sorted_rec_tags, separators=(",", ":"))) if sorted_rec_tags else 0
        corpus_compact_tag_chars += tag_json_chars
        net_chars_saved = rec_factored_chars - tag_json_chars

        ts = tier_stats[tier]
        ts["records"] += 1
        ts["hypotheses"] += len(raw_hyps)
        ts["raw_clauses"] += rec_raw_clauses
        ts["raw_chars"] += rec_raw_chars
        ts["factored_clauses"] += rec_factored_clauses
        ts["factored_chars"] += rec_factored_chars
        ts["retained_clauses"] += rec_retained_clauses
        ts["retained_chars"] += rec_retained_chars

        per_record_plans.append(
            {
                "record_id": rid,
                "status": status,
                "family": family,
                "spine_tier": tier,
                "boilerplate_tags": sorted_rec_tags,
                "matched_templates": sorted(rec_all_templates_set),
                "residual_hypothesis_indices": rec_residual_indices,
                "raw_hypotheses_count": len(raw_hyps),
                "raw_clauses_count": rec_raw_clauses,
                "raw_chars": rec_raw_chars,
                "factored_boilerplate_clauses_count": rec_factored_clauses,
                "factored_boilerplate_chars": rec_factored_chars,
                "retained_clauses_count": rec_retained_clauses,
                "retained_chars": rec_retained_chars,
                "compact_tag_json_chars": tag_json_chars,
                "net_chars_saved_after_tags": net_chars_saved,
                "hypotheses": hyp_plans,
            }
        )

    distinct_wordings = len(set(all_live_wordings))
    live_hyps_total = len(all_live_wordings)
    residuals_count = len(unmatched_residuals)

    # Strict 100% parity verification against JOINS.md and hypothesis_clusters.json
    hc_rs = hyp_clusters["record_summary"]
    parity_checks = [
        ("total_record_json_files", total_record_files, hc_rs["total_record_json_files"], 620),
        ("live_records", live_records_count, hc_rs["live_records"], 612),
        ("non_live_records", non_live_records_count, hc_rs["non_live_records"], 8),
        ("live_hypotheses_count", live_hyps_total, hc_rs["live_hypotheses_count"], joins_total),
        ("distinct_live_wordings", distinct_wordings, hc_rs["distinct_live_wordings"], joins_distinct),
        ("matched_by_top25_templates", matched_template_hyp_count, hc_rs["matched_by_top25_templates"], 1344),
        ("unmatched_domain_specific_hypotheses", residuals_count, hc_rs["unmatched_domain_specific_hypotheses"], 101),
    ]
    for name, actual, expected_hc, expected_ref in parity_checks:
        if actual != expected_hc or actual != expected_ref:
            raise ValueError(
                f"Parity mismatch on {name}: actual={actual}, hypothesis_clusters={expected_hc}, reference={expected_ref}"
            )

    net_corpus_chars_saved = corpus_factored_chars - corpus_compact_tag_chars
    char_after_factoring = corpus_retained_chars + corpus_compact_tag_chars

    boilerplate_catalog = []
    for tid in BOILERPLATE_TEMPLATE_IDS:
        st = _short_tag(tid)
        meta = tpl_meta_by_id[tid]
        boilerplate_catalog.append(
            {
                "tag": st,
                "template_id": tid,
                "label": meta["label"],
                "canonical_prose": meta["canonical_prose"],
                "lean_binder_pattern": meta["lean_binder_pattern"],
                "rule1_guard": meta["rule1_guard"],
                "factored_clauses": boilerplate_tag_clause_counts[st],
                "records_using_tag": boilerplate_tag_record_counts[st],
                "gross_chars_factored": boilerplate_tag_char_savings[st],
            }
        )

    top_saving_records = sorted(
        (
            {
                "record_id": r["record_id"],
                "spine_tier": r["spine_tier"],
                "boilerplate_tags": r["boilerplate_tags"],
                "raw_clauses_count": r["raw_clauses_count"],
                "factored_boilerplate_clauses_count": r["factored_boilerplate_clauses_count"],
                "raw_chars": r["raw_chars"],
                "factored_boilerplate_chars": r["factored_boilerplate_chars"],
                "net_chars_saved_after_tags": r["net_chars_saved_after_tags"],
            }
            for r in per_record_plans
            if r["factored_boilerplate_clauses_count"] > 0
        ),
        key=lambda x: (-x["net_chars_saved_after_tags"], -x["factored_boilerplate_clauses_count"], x["record_id"]),
    )[:25]

    return {
        "schema_version": 1,
        "generated_by": "premise_normalizer.py",
        "dry_run_only": True,
        "live_records_mutated": 0,
        "parity_verification": {
            "joins_md_live_hypotheses": joins_total,
            "joins_md_distinct_wordings": joins_distinct,
            "hypothesis_clusters_live_hypotheses": hc_rs["live_hypotheses_count"],
            "hypothesis_clusters_distinct_wordings": hc_rs["distinct_live_wordings"],
            "hypothesis_clusters_matched_top25": hc_rs["matched_by_top25_templates"],
            "hypothesis_clusters_residuals": hc_rs["unmatched_domain_specific_hypotheses"],
            "measured_total_record_files": total_record_files,
            "measured_live_records": live_records_count,
            "measured_non_live_records": non_live_records_count,
            "measured_live_hypotheses": live_hyps_total,
            "measured_distinct_wordings": distinct_wordings,
            "measured_matched_top25": matched_template_hyp_count,
            "measured_residuals": residuals_count,
            "exact_parity_verified": True,
        },
        "corpus_compression_summary": {
            "boilerplate_tag_ids": [_short_tag(t) for t in BOILERPLATE_TEMPLATE_IDS],
            "records_with_factorable_boilerplate": records_with_boilerplate,
            "records_without_factorable_boilerplate": live_records_count - records_with_boilerplate,
            "hypotheses_with_factorable_boilerplate": hyps_with_boilerplate,
            "hypotheses_fully_factored_to_tags": hyps_fully_factored,
            "raw_wording_dedup_duplicate_hypotheses": live_hyps_total - distinct_wordings,
            "raw_clauses_total": corpus_raw_clauses,
            "factored_boilerplate_clauses": corpus_factored_clauses,
            "retained_clauses": corpus_retained_clauses,
            "clause_reduction_pct": round(100.0 * corpus_factored_clauses / corpus_raw_clauses, 2),
            "raw_chars_total": corpus_raw_chars,
            "factored_boilerplate_chars_gross": corpus_factored_chars,
            "retained_prose_chars": corpus_retained_chars,
            "compact_tag_json_chars": corpus_compact_tag_chars,
            "total_chars_after_factoring": char_after_factoring,
            "net_chars_saved_after_tags": net_corpus_chars_saved,
            "gross_boilerplate_char_share_pct": round(100.0 * corpus_factored_chars / corpus_raw_chars, 2),
            "net_corpus_char_reduction_pct": round(
                100.0 * (corpus_raw_chars - char_after_factoring) / corpus_raw_chars, 2
            ),
        },
        "boilerplate_tag_breakdown": boilerplate_catalog,
        "all_25_template_hit_counts": [
            {
                "tag": _short_tag(t["id"]),
                "template_id": t["id"],
                "family": t["family"],
                "live_hypotheses_matched": all_template_hyp_counts[t["id"]],
            }
            for t in tpl_list
        ],
        "by_spine_tier": {k: dict(v) for k, v in sorted(tier_stats.items())},
        "top_25_highest_saving_records": top_saving_records,
        "explicit_residuals": unmatched_residuals,
        "per_record_plans": per_record_plans,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Executable dry-run premise standardization tool (strictly read-only over records/*.json)."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--write",
        action="store_true",
        help="Write premise_standardization_plan.json",
    )
    group.add_argument(
        "--check",
        action="store_true",
        help="Verify committed premise_standardization_plan.json matches deterministic recomputation",
    )
    parser.add_argument(
        "--worktree",
        type=Path,
        default=analyzer.WORKTREE_ROOT,
        help="Worktree root path",
    )
    args = parser.parse_args(argv)

    plan = build_standardization_plan(args.worktree)
    plan_str = analyzer._canonical_json(plan)

    if args.write:
        OUT_PLAN_JSON.write_text(plan_str, encoding="utf-8")
        print(f"Wrote {OUT_PLAN_JSON}")
        return 0

    if not OUT_PLAN_JSON.is_file():
        print(f"FAIL: Missing committed file: {OUT_PLAN_JSON}", file=sys.stderr)
        return 1
    actual = OUT_PLAN_JSON.read_text(encoding="utf-8")
    if actual != plan_str:
        print(
            f"FAIL: Mismatch in {OUT_PLAN_JSON} (expected {len(plan_str)} chars, found {len(actual)} chars)",
            file=sys.stderr,
        )
        return 1
    print("PASS: premise_standardization_plan.json matches deterministic recomputation.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
