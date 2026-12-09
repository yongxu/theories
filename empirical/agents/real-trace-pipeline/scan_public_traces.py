"""CLI for offline Pinho-style public-trace blindspot scanning (`-B -O`-safe, pure stdlib)."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from real_trace_pipeline.public_blindspot_scanner import (  # noqa: E402
    DEFAULT_LLM_AUDIT_LEDGER,
    DEFAULT_OUTPUT_PATH,
    DEFAULT_REAL_TRAJECTORY_LEDGER,
    scan_public_traces,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run offline pre-registered blindspot scan over recorded real-trace artifacts.",
    )
    parser.add_argument(
        "--llm-ledger",
        type=Path,
        default=DEFAULT_LLM_AUDIT_LEDGER,
        help="Path to llm_audit_ledger.json",
    )
    parser.add_argument(
        "--b5-ledger",
        type=Path,
        default=DEFAULT_REAL_TRAJECTORY_LEDGER,
        help="Path to real_trajectory_ledger.json",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT_PATH,
        help="Destination JSON report path",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Do not write output file; print summary to stdout only",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print full JSON report to stdout",
    )
    args = parser.parse_args(argv)

    report = scan_public_traces(
        llm_ledger_path=args.llm_ledger,
        real_trajectory_ledger_path=args.b5_ledger,
        write_output=None if args.no_write else args.output,
    )

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(json.dumps({
            "schema": report["schema"],
            "overall_certification": report["overall_certification"],
            "normative_boundary": report["normative_boundary"],
            "preregistered_rules_sha256": report["preregistered_rules_sha256"],
            "detector_summary": report["detector_summary"],
            "unmapped_detectors": report["unmapped_detectors"],
            "total_hits": report["total_hits"],
        }, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
