"""CLI for `daoli_translator`: exact-rational structural spec checker for 道理 / wisdom cases."""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

from .cases import CASES, get_case
from .core import diagnose_case, verify_lean_anchors


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[3]


def _format_human(report_dict: dict, anchor_check: tuple[list[str], list[str]] | None) -> str:
    lines = [
        f"=== {report_dict['title']} [{report_dict['case_id']}] ===",
        f"Domain: {report_dict['domain']} | Provenance: {report_dict['parameter_provenance']}",
        f"Structural Status: {report_dict['overall_structural_status']} "
        f"| Certification: {report_dict['overall_certification']}",
        f"Source Statement: {report_dict['source_language_statement']}",
        "Checks:",
    ]
    for c in report_dict["checks"]:
        lines.append(f"  - [{c['status']}] {c['check_id']}: {c['summary']} (Lean: {c['lean_anchor']})")
    if report_dict["constructive_exits"]:
        lines.append("Constructive Exits:")
        for ex in report_dict["constructive_exits"]:
            lines.append(f"  * {ex}")
    lines.append(f"Overlap with Lean: {report_dict['overlap_with_lean']}")
    lines.append(f"Divergence from Lean: {report_dict['divergence_from_lean']}")
    lines.append("Rule 2 Falsifiers (what would refute this mapping):")
    for f in report_dict["rule2_falsifiers"]:
        lines.append(f"  ! {f}")
    if anchor_check is not None:
        ok, missing = anchor_check
        lines.append(
            f"Lean Receipt Anchor Check: {len(ok)}/{len(ok) + len(missing)} exact matches in passed receipts"
            + (f" (MISSING: {missing})" if missing else " (all verified)")
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="daoli_translator")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("list", help="List built-in cross-paradigm case specs")

    p_diag = sub.add_parser("diagnose", help="Check one built-in case or 'all'")
    p_diag.add_argument("target", help="Case ID or 'all'")
    p_diag.add_argument("--json", action="store_true", dest="as_json")
    p_diag.add_argument("--verify-lean", action="store_true")

    p_tr = sub.add_parser("check-file", aliases=["translate"], help="Check a custom JSON case spec file (exact Fraction parsing)")
    p_tr.add_argument("json_file")
    p_tr.add_argument("--json", action="store_true", dest="as_json")
    p_tr.add_argument("--verify-lean", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "list":
        for cid, spec in CASES.items():
            print(f"{cid:34s} | {spec['domain']:30s} | {spec['title']}")
        return 0

    if args.cmd == "diagnose":
        specs = list(CASES.values()) if args.target == "all" else [get_case(args.target)]
    else:
        # Exact decimal parsing via parse_float=Fraction prevents IEEE-754 float rounding at boundaries!
        raw_text = Path(args.json_file).read_text(encoding="utf-8")
        specs = [json.loads(raw_text, parse_float=Fraction)]

    root = _repo_root()
    out_items = []
    any_missing = False
    for spec in specs:
        rep = diagnose_case(spec).to_dict()
        anchor_res = None
        if args.verify_lean:
            all_anchors = list(rep["lean_anchors"]) + [c["lean_anchor"] for c in rep["checks"]]
            unique_anchors = list(dict.fromkeys(all_anchors))
            anchor_res = verify_lean_anchors(unique_anchors, root)
            rep["lean_anchor_verification"] = {
                "verified": anchor_res[0],
                "missing": anchor_res[1],
            }
            if anchor_res[1]:
                any_missing = True
        out_items.append((rep, anchor_res))

    if args.as_json:
        print(json.dumps([x[0] for x in out_items], indent=2, ensure_ascii=False))
    else:
        for rep, anchor_res in out_items:
            print(_format_human(rep, anchor_res))
            print()

    return 1 if any_missing else 0


if __name__ == "__main__":
    raise SystemExit(main())
