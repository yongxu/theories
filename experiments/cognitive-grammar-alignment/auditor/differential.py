"""Differential comparison between ProvenanceGrammarAuditor and FlatSurfaceChecklist.

Pure Python 3 standard library using exact ``int`` and ``Fraction`` arithmetic.
-B -O safe: ZERO ``assert`` statements anywhere in this module.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

from .auditor import FlatSurfaceChecklist, ProvenanceGrammarAuditor
from .corpus import CANONICAL_CORPUS
from .schema import AuditFlag, AuditResult, AuditVerdict, ProposalSpec, fraction_to_str


@dataclass(frozen=True)
class CaseComparison:
    """Side-by-side comparison for one ``ProposalSpec``."""

    case_id: str
    title: str
    category: str
    bucket: str
    physical_wall_defeats_both: bool
    provenance_result: AuditResult
    flat_result: AuditResult
    overhead_delta: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "title": self.title,
            "category": self.category,
            "bucket": self.bucket,
            "physical_wall_defeats_both": self.physical_wall_defeats_both,
            "overhead_delta": self.overhead_delta,
            "provenance_result": self.provenance_result.to_dict(),
            "flat_result": self.flat_result.to_dict(),
        }


def compare_auditors(
    spec: ProposalSpec,
    provenance_auditor: ProvenanceGrammarAuditor | None = None,
    flat_auditor: FlatSurfaceChecklist | None = None,
) -> CaseComparison:
    """Run both auditors on ``spec`` and classify the differential bucket."""
    prov = provenance_auditor or ProvenanceGrammarAuditor()
    flat = flat_auditor or FlatSurfaceChecklist()

    p_res = prov.audit(spec)
    f_res = flat.audit(spec)

    p_obs = p_res.verdict == AuditVerdict.OBSTRUCTED
    f_obs = f_res.verdict == AuditVerdict.OBSTRUCTED
    if p_obs and not f_obs:
        bucket = "provenance_only"
    elif p_obs and f_obs:
        bucket = "caught_by_both"
    elif (not p_obs) and (not f_obs):
        if f_res.checks_executed < p_res.checks_executed:
            bucket = "flat_ties_at_lower_cost"
        else:
            bucket = "equal_cost_tie"
    else:
        bucket = "flat_only"

    phys_both = p_res.physical_wall_triggered and f_res.physical_wall_triggered
    return CaseComparison(
        case_id=spec.case_id,
        title=spec.title,
        category=spec.category,
        bucket=bucket,
        physical_wall_defeats_both=phys_both,
        provenance_result=p_res,
        flat_result=f_res,
        overhead_delta=p_res.checks_executed - f_res.checks_executed,
    )


def run_differential_suite(
    corpus: Sequence[ProposalSpec] = CANONICAL_CORPUS,
) -> dict[str, Any]:
    """Evaluate the full corpus and return exact deterministic differential statistics."""
    prov = ProvenanceGrammarAuditor()
    flat = FlatSurfaceChecklist()
    comparisons = [compare_auditors(spec, prov, flat) for spec in corpus]

    buckets: dict[str, list[str]] = {
        "provenance_only": [],
        "caught_by_both": [],
        "flat_ties_at_lower_cost": [],
        "physical_wall_defeats_both": [],
        "flat_only": [],
    }
    flag_coverage: dict[str, list[str]] = {flag.value: [] for flag in AuditFlag}

    prov_obs_count = 0
    flat_obs_count = 0
    for comp in comparisons:
        if comp.provenance_result.verdict == AuditVerdict.OBSTRUCTED:
            prov_obs_count += 1
        if comp.flat_result.verdict == AuditVerdict.OBSTRUCTED:
            flat_obs_count += 1
        if comp.bucket in buckets:
            buckets[comp.bucket].append(comp.case_id)
        if comp.physical_wall_defeats_both:
            buckets["physical_wall_defeats_both"].append(comp.case_id)
        for flag in comp.provenance_result.flags:
            flag_coverage[flag.value].append(comp.case_id)

    total = len(comparisons)
    prov_cost = prov.provenance_tuple_checks + prov.rule_checks
    flat_cost = flat.surface_checks
    cost_ratio = Fraction(flat_cost, prov_cost)
    flat_vs_prov_recall = (
        Fraction(flat_obs_count, prov_obs_count) if prov_obs_count > 0 else Fraction(1)
    )

    return {
        "schema_version": "1.0.0",
        "epistemic_lock": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "corpus_size": total,
        "auditor_check_costs": {
            "provenance_grammar_auditor": prov_cost,
            "flat_surface_checklist": flat_cost,
            "flat_to_provenance_cost_ratio": fraction_to_str(cost_ratio),
        },
        "summary_counts": {
            "total_cases": total,
            "provenance_obstructed_count": prov_obs_count,
            "flat_obstructed_count": flat_obs_count,
            "caught_only_by_provenance_count": len(buckets["provenance_only"]),
            "caught_by_both_count": len(buckets["caught_by_both"]),
            "flat_ties_at_lower_cost_count": len(buckets["flat_ties_at_lower_cost"]),
            "physical_wall_defeats_both_count": len(buckets["physical_wall_defeats_both"]),
            "flat_only_count": len(buckets["flat_only"]),
            "flat_recall_over_provenance_obstructed": fraction_to_str(flat_vs_prov_recall),
        },
        "buckets": buckets,
        "flag_coverage": flag_coverage,
        "cases": [comp.to_dict() for comp in comparisons],
    }


def render_markdown_report(report: dict[str, Any]) -> str:
    """Render deterministic Markdown summary directly from a differential report dict."""
    counts = report["summary_counts"]
    costs = report["auditor_check_costs"]
    buckets = report["buckets"]

    lines: list[str] = [
        "# 4-Tuple Provenance Grammar Auditor vs. Flat Surface Checklist",
        "",
        f"- **Corpus size:** `{counts['total_cases']}` canonical cases",
        f"- **Check costs (exact units):** `ProvenanceGrammarAuditor` = `{costs['provenance_grammar_auditor']}`, "
        f"`FlatSurfaceChecklist` = `{costs['flat_surface_checklist']}` "
        f"(ratio `{costs['flat_to_provenance_cost_ratio']}`)",
        f"- **Epistemic lock:** `{report['epistemic_lock']}` (finite passes never certify eternal premise satisfaction)",
        "",
        "## 1. Differential Summary",
        "",
        "| Differential Category | Count | Case IDs |",
        "|---|---:|---|",
        f"| **Caught ONLY by Provenance Typing** | `{counts['caught_only_by_provenance_count']}` | {', '.join(f'`{c}`' for c in buckets['provenance_only'])} |",
        f"| **Caught by BOTH** | `{counts['caught_by_both_count']}` | {', '.join(f'`{c}`' for c in buckets['caught_by_both'])} |",
        f"| **Flat Checklist Ties at Lower Cost** | `{counts['flat_ties_at_lower_cost_count']}` | {', '.join(f'`{c}`' for c in buckets['flat_ties_at_lower_cost'])} |",
        f"| **Physical Wall Defeats Both** | `{counts['physical_wall_defeats_both_count']}` | {', '.join(f'`{c}`' for c in buckets['physical_wall_defeats_both'])} |",
        "",
        f"- **Provenance obstructed:** `{counts['provenance_obstructed_count']}/{counts['total_cases']}`",
        f"- **Flat surface obstructed:** `{counts['flat_obstructed_count']}/{counts['total_cases']}` "
        f"(recall over provenance-obstructed = `{counts['flat_recall_over_provenance_obstructed']}`)",
        "",
        "## 2. Per-Case Comparison Matrix",
        "",
        "| Case ID | Category | Bucket | Provenance Verdict & Flags | Flat Verdict & Flags |",
        "|---|---|---|---|---|",
    ]

    for item in report["cases"]:
        p_res = item["provenance_result"]
        f_res = item["flat_result"]
        p_flags = ", ".join(p_res["flags"]) if p_res["flags"] else "NONE"
        f_flags = ", ".join(f_res["flags"]) if f_res["flags"] else "NONE"
        lines.append(
            f"| `{item['case_id']}` | `{item['category']}` | `{item['bucket']}` | "
            f"**{p_res['verdict']}** (`{p_flags}`) | **{f_res['verdict']}** (`{f_flags}`) |"
        )

    lines.extend(
        [
            "",
            "## 3. Flag Coverage Across the 12 Audit Rules",
            "",
            "| Audit Flag | Count | Triggering Cases |",
            "|---|---:|---|",
        ]
    )
    for flag_name, case_ids in report["flag_coverage"].items():
        joined = ", ".join(f"`{c}`" for c in case_ids) if case_ids else "NONE"
        lines.append(f"| `{flag_name}` | `{len(case_ids)}` | {joined} |")

    lines.extend(
        [
            "",
            "## 4. Anti-Drift Calibration Notes",
            "",
            "1. **`Cal_PhysicalReserveDeficit`:** All 11 non-physical grammar & firewall rules pass cleanly, "
            "yet `reserve < floor + mandatory_draw` triggers `PHYSICAL_RESOURCE_WALL` in both auditors (physics defeats clean grammar).",
            "2. **`Cal_StationaryExactLumpingTie`:** Verified stationary exact-lumping Stage-5 quotient passes both auditors "
            "(`GUARDED`), with `FlatSurfaceChecklist` achieving the same verdict at lower cost (`4` vs `16` checks).",
            "3. **`Cal_MachiavellianExactGrammar`:** 100% clean dynamical grammar (0 dynamical/physical flags); "
            "`FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING` isolates missing independent `生生` orientation while the flat checklist misses it.",
            "",
        ]
    )
    return "\n".join(lines)


def write_comparison_artifacts(
    out_dir: Path, corpus: Sequence[ProposalSpec] = CANONICAL_CORPUS
) -> dict[str, Any]:
    """Run the differential suite and write ``audit_comparison.json`` and ``AUDIT-COMPARISON.md``."""
    import json

    report = run_differential_suite(corpus)
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "audit_comparison.json"
    md_path = out_dir / "AUDIT-COMPARISON.md"

    json_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    md_path.write_text(render_markdown_report(report), encoding="utf-8")
    return report
