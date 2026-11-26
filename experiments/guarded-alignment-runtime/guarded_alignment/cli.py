"""Command-line interface for the guarded-alignment runtime.

AI-written (Wave U6 / Tier C runtime, 24–25 November 2026). Pure Python 3 standard library.
Usage:
  python3 -m guarded_alignment list
  python3 -m guarded_alignment run <example|all> [--json]
  python3 -m guarded_alignment check <spec.json> [--json]
  python3 -m guarded_alignment dump-example <example>
  python3 -m guarded_alignment audit-trajectory <spec.json> [--json]
  python3 -m guarded_alignment audit-demo [demo|all|list] [--json]
  python3 -m guarded_alignment audit-real [--seeds N] [--json] [--write]
  python3 -m guarded_alignment audit-llm [--json] [--write]
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Sequence

from .diagnostics import DiagnosticReport, evaluate_pipeline_spec
from .examples import builtin_example_specs, run_builtin_example
from .trajectory_audit import (
    builtin_trajectory_demos,
    evaluate_trajectory_spec,
    format_premise_ledger_text,
    run_trajectory_demo,
    to_jsonable,
)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="guarded-alignment",
        description=(
            "Strict 2D/3D kernel, oplax Beck-Chevalley guard, exact rational fidelity, "
            "and anytime-valid Ville trajectory auditor."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("list", help="List built-in alignment and categorical witness examples.")

    p_run = sub.add_parser("run", help="Run a built-in example (or 'all').")
    p_run.add_argument("example", help="Built-in example name or 'all'.")
    p_run.add_argument("--json", action="store_true", help="Emit JSON report.")

    p_check = sub.add_parser("check", help="Evaluate a declarative JSON pipeline spec file.")
    p_check.add_argument("spec_path", help="Path to JSON pipeline specification.")
    p_check.add_argument("--json", action="store_true", help="Emit JSON report.")

    p_dump = sub.add_parser("dump-example", help="Print JSON specification of a built-in example.")
    p_dump.add_argument("example", help="Built-in example name.")

    p_traj = sub.add_parser(
        "audit-trajectory",
        help="Evaluate a trajectory audit JSON spec with Ville e-processes and 4-bucket Rule 2 ledger.",
    )
    p_traj.add_argument("spec_path", help="Path to JSON trajectory audit specification.")
    p_traj.add_argument("--json", action="store_true", help="Emit JSON premise ledger.")

    p_demo = sub.add_parser(
        "audit-demo",
        help="Run a built-in anytime-valid Ville e-process & 4-bucket premise ledger demo.",
    )
    p_demo.add_argument(
        "demo",
        nargs="?",
        default="coupled_drain_and_facade_demo",
        help="Demo name, 'all', or 'list' (default: coupled_drain_and_facade_demo).",
    )
    p_demo.add_argument("--json", action="store_true", help="Emit JSON premise ledger(s).")

    p_real = sub.add_parser(
        "audit-real",
        help="Audit recorded B5 stress-lab trajectories (fresh seeds) with Ville e-processes.",
    )
    p_real.add_argument("--seeds", type=int, default=20, help="Runs per cell (1..50, default 20).")
    p_real.add_argument("--json", action="store_true", help="Emit JSON premise ledger.")
    p_real.add_argument(
        "--write",
        action="store_true",
        help="Also write the JSON ledger to experiments/guarded-alignment-runtime/real_trajectory_ledger.json.",
    )

    p_llm = sub.add_parser("audit-llm", help="Audit both archived LLM corpora (requires a reviewed adapter seal).")
    p_llm.add_argument("--json", action="store_true", help="Emit the full JSON audit.")
    p_llm.add_argument("--write", action="store_true", help="Write llm_audit_ledger.json beside the manifest.")
    return parser


def _emit_reports(reports: list[DiagnosticReport], as_json: bool) -> str:
    if as_json:
        payload = reports[0].to_dict() if len(reports) == 1 else [r.to_dict() for r in reports]
        return json.dumps(payload, indent=2, sort_keys=True)
    return "\n\n".join(r.format_text() for r in reports)


def _emit_ledgers(ledgers: list[dict[str, Any]], as_json: bool) -> str:
    if as_json:
        payload = to_jsonable(ledgers[0]) if len(ledgers) == 1 else to_jsonable(ledgers)
        return json.dumps(payload, indent=2, sort_keys=True)
    return "\n\n".join(format_premise_ledger_text(lg) for lg in ledgers)


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    specs = builtin_example_specs()

    if args.command == "list":
        for name in sorted(specs):
            print(f"{name} ({specs[name]['kind']})")
        return 0

    if args.command == "dump-example":
        if args.example not in specs:
            print(f"Unknown example {args.example!r}", file=sys.stderr)
            return 2
        print(json.dumps(specs[args.example], indent=2, sort_keys=True))
        return 0

    if args.command == "run":
        if args.example == "all":
            reports = [run_builtin_example(name) for name in sorted(specs)]
        elif args.example in specs:
            reports = [run_builtin_example(args.example)]
        else:
            print(f"Unknown example {args.example!r}", file=sys.stderr)
            return 2
        print(_emit_reports(reports, args.json))
        return 0

    if args.command == "check":
        path = Path(args.spec_path)
        data = json.loads(path.read_text(encoding="utf-8"))
        report = evaluate_pipeline_spec(data)
        print(_emit_reports([report], args.json))
        return 0

    if args.command == "audit-trajectory":
        path = Path(args.spec_path)
        data = json.loads(path.read_text(encoding="utf-8"))
        ledger = evaluate_trajectory_spec(data)
        print(_emit_ledgers([ledger], args.json))
        return 0

    if args.command == "audit-demo":
        demos = builtin_trajectory_demos()
        if args.demo == "list":
            for name in sorted(demos):
                print(name)
            return 0
        if args.demo == "all":
            res = run_trajectory_demo("all")
            ledgers = res if isinstance(res, list) else [res]
        elif args.demo in demos:
            res = run_trajectory_demo(args.demo)
            ledgers = [res] if isinstance(res, dict) else res
        else:
            print(f"Unknown trajectory demo {args.demo!r}", file=sys.stderr)
            return 2
        print(_emit_ledgers(ledgers, args.json))
        return 0

    if args.command == "audit-llm":
        from .llm_audit import DEFAULT_LEDGER_PATH, build_llm_audit, format_llm_audit_text
        from .trajectory_audit import TrajectoryAuditError

        try:
            audit = build_llm_audit()
            payload = json.dumps(to_jsonable(audit), indent=2, sort_keys=True, allow_nan=False)
            report = payload if args.json else format_llm_audit_text(audit)
        except TrajectoryAuditError as exc:
            print(str(exc), file=sys.stderr)
            return 2
        if args.write:
            DEFAULT_LEDGER_PATH.write_text(payload + "\n", encoding="utf-8")
        print(report)
        return 0

    if args.command == "audit-real":
        from .real_trajectories import (
            DEFAULT_LEDGER_PATH,
            build_real_audit,
            format_real_audit_text,
            real_audit_json,
        )

        ledger = build_real_audit(n_seeds=args.seeds)
        payload = json.dumps(real_audit_json(ledger), indent=2, sort_keys=True)
        if args.write:
            DEFAULT_LEDGER_PATH.write_text(payload + "\n", encoding="utf-8")
        print(payload if args.json else format_real_audit_text(ledger))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
