"""CLI entry point for the 4-Tuple Provenance Grammar Auditor differential suite.

Pure Python 3 standard library. -B -O safe: ZERO ``assert`` statements.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Sequence

from .differential import run_differential_suite, write_comparison_artifacts


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run ProvenanceGrammarAuditor vs FlatSurfaceChecklist differential suite."
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Directory for audit_comparison.json and AUDIT-COMPARISON.md.",
    )
    parser.add_argument(
        "--json-only",
        action="store_true",
        help="Print JSON differential report to stdout without writing files.",
    )
    args = parser.parse_args(argv)

    if args.json_only:
        report = run_differential_suite()
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0

    report = write_comparison_artifacts(args.out_dir)
    counts = report["summary_counts"]
    print(
        f"Wrote audit_comparison.json and AUDIT-COMPARISON.md to {args.out_dir} "
        f"(total={counts['total_cases']}, provenance_only={counts['caught_only_by_provenance_count']}, "
        f"caught_by_both={counts['caught_by_both_count']}, "
        f"flat_ties_at_lower_cost={counts['flat_ties_at_lower_cost_count']}, "
        f"physical_wall_defeats_both={counts['physical_wall_defeats_both_count']})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
