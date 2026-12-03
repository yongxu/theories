"""Command-line interface for the guarded-alignment runtime.

AI-written (Wave U6 / Tier C runtime, 24–25 November 2026; unified structural cases &
receipt-verified `--verify-lean` support, 28 November 2026). Pure Python 3 standard library.
Usage:
  python3 -m guarded_alignment list
  python3 -m guarded_alignment run <example|all> [--json] [--verify-lean]
  python3 -m guarded_alignment check <spec.json> [--json] [--verify-lean]
  python3 -m guarded_alignment diagnose <case|all|list|spec.json> [--json] [--verify-lean]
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
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

from .diagnostics import DiagnosticReport, collect_report_lean_anchors, evaluate_pipeline_spec
from .examples import builtin_example_specs, run_builtin_example
from . import prc_ir
from .structural_cases import (
    DEFAULT_REPO_ROOT,
    STRUCTURAL_CASES,
    DiagnosisReport,
    collect_diagnosis_lean_anchors,
    diagnose_case,
    format_anchor_verification_text,
    format_diagnosis_text,
    get_structural_case,
    load_exact_json_file,
    load_verified_anchor_index,
    verify_lean_anchors_detailed,
)
from .trajectory_audit import (
    builtin_trajectory_demos,
    evaluate_trajectory_spec,
    format_premise_ledger_text,
    run_trajectory_demo,
    to_jsonable,
)


def add_prc_commands(sub: argparse._SubParsersAction, *, builtin_run: bool = False) -> None:
    descriptions = {
        "refute": "Evaluate a PRC query with Target B.",
        "run": "Replay a PRC process." + (" Also accepts a built-in example or 'all'." if builtin_run else ""),
        "monitor": "Evaluate a finite observation prefix with Target C.",
        "compile": "Compile a PRC obligation targeting CompilerTarget.lean (Target A).",
    }
    for name, description in descriptions.items():
        cmd = sub.add_parser(name, help=description)
        cmd.add_argument("target", help=description)
        cmd.add_argument("--sub", help="Select a subcase by ID.")
        cmd.add_argument("--stage", choices=sorted(prc_ir.VALID_STAGES))
        cmd.add_argument("--bound-n", type=int)
        cmd.add_argument("--bound-k", type=int)
        cmd.add_argument("--smt", choices=("auto", "off", "z3", "cvc5", "yices"), default="off" if name == "compile" else "auto")
        cmd.add_argument("--verify-lean", action=argparse.BooleanOptionalAction, default=name in {"refute", "compile"})
        cmd.add_argument("--refutation-fallback", action=argparse.BooleanOptionalAction, default=True, help="Synthesize Fin n refutation when Target A detects missing premises.")
        cmd.add_argument("--use-dsl", action="store_true", help="Import DaoliDSL in emitted Target A Lean output.")
        cmd.add_argument("--emit-lean", type=Path, help="Write emitted Target A Lean module to a file.")
        cmd.add_argument("--steps", type=int, help="Maximum number of process steps.")
        cmd.add_argument("--trace-out", type=Path, help="Write the JSON trace report.")
        cmd.add_argument("--trace", nargs="?", const=True, type=Path, help="Show the trace or read a JSON trajectory.")
        cmd.add_argument("--json", action="store_true", help="Emit the full JSON report.")


def _select_subcase(data: Any, sub_id: str | None) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise ValueError("Expected a PRC case object")
    cases = data.get("subcases")
    if cases is None:
        if sub_id and sub_id != data.get("sub_id", data.get("case_id")):
            raise ValueError(f"Unknown subcase {sub_id!r}")
        return data
    if isinstance(cases, dict):
        if not all(isinstance(row, dict) and row.get("sub_id", key) == key for key, row in cases.items()):
            raise ValueError("Each subcase key must name its declaration")
        cases = [dict(row, sub_id=key) for key, row in cases.items()]
    if not isinstance(cases, list) or not all(isinstance(row, dict) for row in cases):
        raise ValueError("Expected subcase objects")
    matches = [row for row in cases if sub_id is None or row.get("sub_id") == sub_id]
    if len(matches) != 1:
        raise ValueError("Select exactly one subcase with --sub")
    return {**{k: v for k, v in data.items() if k != "subcases"}, **matches[0]}


def run_prc_command(args: argparse.Namespace, repo_root: Path = DEFAULT_REPO_ROOT) -> int:
    from .prc_runtime import evaluate_target_c_monitor, execute_run_step_semantics

    try:
        raw = _select_subcase(prc_ir.load_exact_json_file(args.target), args.sub)
        if args.stage:
            raw = {**raw, "stage": args.stage}
        if isinstance(args.trace, Path):
            trace = prc_ir.load_exact_json_file(args.trace)
            rows = trace.get("trajectory", trace.get("trace")) if isinstance(trace, dict) else trace
            if not isinstance(rows, list):
                raise ValueError("Expected a trajectory array in --trace")
            declarations = [dict(d) for d in raw.get("declarations", ())]
            query = raw.get("query", {})
            selected = query.get("monitor_id", query.get("run_id"))
            monitors = [d for d in declarations if d.get("kind") == "run_monitor"
                        and (selected is None or d.get("id") == selected)]
            if len(monitors) != 1:
                raise ValueError("--trace requires one run_monitor declaration")
            monitors[0]["trajectory"] = rows
            raw = {**raw, "declarations": declarations}
        bundle = prc_ir.parse_prc_bundle(raw)
        if args.command == "run":
            report = execute_run_step_semantics(bundle, steps=args.steps)
        elif args.command == "monitor":
            report = evaluate_target_c_monitor(bundle, verify_lean=args.verify_lean, repo_root=repo_root)
        elif args.command == "compile":
            from .target_a import compile_target_a

            opts = {k: getattr(args, k) for k in ("bound_n", "bound_k") if getattr(args, k) is not None}
            report = compile_target_a(
                bundle,
                verify_lean=args.verify_lean,
                allow_refutation_fallback=getattr(args, "refutation_fallback", True),
                smt_mode=args.smt,
                use_dsl=getattr(args, "use_dsl", False),
                emit_lean_path=getattr(args, "emit_lean", None),
                repo_root=repo_root,
                **opts,
            )
        else:
            from .target_b import evaluate_target_b

            opts = {k: getattr(args, k) for k in ("bound_n", "bound_k") if getattr(args, k) is not None}
            report = evaluate_target_b(bundle, smt_mode=args.smt, verify_lean=args.verify_lean,
                                       repo_root=repo_root, **opts)
    except prc_ir.PrcCompileError as exc:
        report = {"verdict": exc.code, **exc.to_dict()}
    except (ValueError, TypeError, OSError, KeyError) as exc:
        report = {"verdict": "INVALID_INPUT", "reason": str(exc)}
    report["exit_code"] = prc_ir.verdict_exit_code(report["verdict"])
    serialized = json.dumps(prc_ir.json_safe(report), indent=2, ensure_ascii=False, allow_nan=False)
    if args.trace_out:
        try:
            args.trace_out.write_text(serialized + "\n", encoding="utf-8")
        except OSError as exc:
            print(str(exc), file=sys.stderr)
            return 2
    print(serialized if args.json or args.trace else report.get("reason", report["verdict"]))
    return report["exit_code"]


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="guarded-alignment",
        description=(
            "Strict 2D/3D kernel, oplax Beck-Chevalley guard, exact rational fidelity, "
            "6-slot cross-domain structural cases, and anytime-valid Ville trajectory auditor."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("list", help="List built-in alignment and categorical witness examples.")

    add_prc_commands(sub, builtin_run=True)

    p_check = sub.add_parser(
        "check",
        help="Evaluate a declarative JSON pipeline, proposal, or structural_case spec file (exact Fraction parsing).",
        description=(
            "Exit codes: 0 top-level verdict not OBSTRUCTED, 3 OBSTRUCTED, "
            "1 a Lean anchor missing from passed receipts; unreadable or invalid input raises an error."
        ),
    )
    p_check.add_argument("spec_path", help="Path to JSON specification.")
    p_check.add_argument("--json", action="store_true", help="Emit JSON report.")
    p_check.add_argument(
        "--verify-lean",
        action="store_true",
        help="Verify every Lean anchor against passed receipts via tools/research/lean_anchors.py.",
    )

    p_diag = sub.add_parser(
        "diagnose",
        help="Run built-in cross-domain 6-slot structural cases ('list', 'all', case ID, or JSON file path).",
    )
    p_diag.add_argument(
        "target",
        help="Built-in structural case ID, 'all', 'list', or path to a structural case JSON file.",
    )
    p_diag.add_argument("--json", action="store_true", help="Emit JSON report(s).")
    p_diag.add_argument(
        "--verify-lean",
        action="store_true",
        help="Verify every Lean anchor against passed receipts via tools/research/lean_anchors.py.",
    )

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


def _emit_reports(
    reports: list[DiagnosticReport],
    as_json: bool,
    *,
    verify_lean: bool = False,
    repo_root: Path = DEFAULT_REPO_ROOT,
) -> tuple[str, bool]:
    any_missing = False
    verifications: list[dict[str, Any] | None] = []
    anchor_index = load_verified_anchor_index(repo_root) if (verify_lean and len(reports) > 1) else None
    source_cache: dict[str, str] = {}
    for rep in reports:
        if verify_lean:
            anchors = collect_report_lean_anchors(rep)
            res = verify_lean_anchors_detailed(
                anchors,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            if res["missing"]:
                any_missing = True
            verifications.append(res)
        else:
            verifications.append(None)

    if as_json:
        dicts: list[dict[str, Any]] = []
        for rep, ver in zip(reports, verifications):
            d = rep.to_dict()
            if ver is not None:
                d["lean_anchor_verification"] = ver
            dicts.append(d)
        report_data: Any = dicts[0] if len(dicts) == 1 else dicts
        return json.dumps(report_data, indent=2, sort_keys=True), any_missing

    blocks: list[str] = []
    for rep, ver in zip(reports, verifications):
        text = rep.format_text()
        if ver is not None:
            text = text + "\n" + format_anchor_verification_text(ver)
        blocks.append(text)
    return "\n\n".join(blocks), any_missing


def _emit_diagnoses(
    reports: list[DiagnosisReport],
    as_json: bool,
    *,
    verify_lean: bool = False,
    repo_root: Path = DEFAULT_REPO_ROOT,
) -> tuple[str, bool]:
    any_missing = False
    verifications: list[dict[str, Any] | None] = []
    anchor_index = load_verified_anchor_index(repo_root) if (verify_lean and len(reports) > 1) else None
    source_cache: dict[str, str] = {}
    for rep in reports:
        if verify_lean:
            anchors = collect_diagnosis_lean_anchors(rep)
            res = verify_lean_anchors_detailed(
                anchors,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            if res["missing"]:
                any_missing = True
            verifications.append(res)
        else:
            verifications.append(None)

    if as_json:
        dicts: list[dict[str, Any]] = []
        for rep, ver in zip(reports, verifications):
            d = rep.to_dict()
            if ver is not None:
                d["lean_anchor_verification"] = ver
            dicts.append(d)
        report_data: Any = dicts[0] if len(dicts) == 1 else dicts
        return json.dumps(report_data, indent=2, ensure_ascii=False), any_missing

    blocks = [
        format_diagnosis_text(rep, anchor_verification=ver)
        for rep, ver in zip(reports, verifications)
    ]
    return "\n\n".join(blocks), any_missing


def _emit_ledgers(ledgers: list[dict[str, Any]], as_json: bool) -> str:
    if as_json:
        report_data = to_jsonable(ledgers[0]) if len(ledgers) == 1 else to_jsonable(ledgers)
        return json.dumps(report_data, indent=2, sort_keys=True)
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

    if args.command in {"refute", "monitor", "compile"} or (
        args.command == "run" and (args.sub is not None or Path(args.target).suffix.lower() == ".json")
    ):
        return run_prc_command(args)

    if args.command == "run":
        if args.target == "all":
            reports = [run_builtin_example(name) for name in sorted(specs)]
        elif args.target in specs:
            reports = [run_builtin_example(args.target)]
        else:
            print(f"Unknown example {args.target!r}", file=sys.stderr)
            return 2
        out_text, any_missing = _emit_reports(reports, args.json, verify_lean=args.verify_lean)
        print(out_text)
        return 1 if any_missing else 0

    if args.command == "check":
        path = Path(args.spec_path)
        data = json.loads(path.read_text(encoding="utf-8"), parse_float=Fraction)
        report = evaluate_pipeline_spec(data)
        out_text, any_missing = _emit_reports([report], args.json, verify_lean=args.verify_lean)
        print(out_text)
        if any_missing:
            return 1
        return 3 if report.verdict.value == "OBSTRUCTED" else 0

    if args.command == "diagnose":
        target = args.target
        if target == "list":
            for cid, spec in STRUCTURAL_CASES.items():
                print(f"{cid:34s} | {spec['domain']:32s} | {spec['title']}")
            return 0
        if target == "all":
            case_specs = [get_structural_case(cid) for cid in STRUCTURAL_CASES]
        elif target in STRUCTURAL_CASES:
            case_specs = [get_structural_case(target)]
        else:
            maybe_path = Path(target)
            if maybe_path.is_file():
                case_specs = [load_exact_json_file(maybe_path)]
            else:
                print(
                    f"Unknown structural case or file {target!r}. "
                    f"Available: {', '.join(sorted(STRUCTURAL_CASES))}",
                    file=sys.stderr,
                )
                return 2
        diag_reports = [diagnose_case(s) for s in case_specs]
        out_text, any_missing = _emit_diagnoses(
            diag_reports,
            args.json,
            verify_lean=args.verify_lean,
        )
        print(out_text)
        return 1 if any_missing else 0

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
            report_data = json.dumps(to_jsonable(audit), indent=2, sort_keys=True, allow_nan=False)
            report = report_data if args.json else format_llm_audit_text(audit)
        except TrajectoryAuditError as exc:
            print(str(exc), file=sys.stderr)
            return 2
        if args.write:
            DEFAULT_LEDGER_PATH.write_text(report_data + "\n", encoding="utf-8")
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
        report_data = json.dumps(real_audit_json(ledger), indent=2, sort_keys=True)
        if args.write:
            DEFAULT_LEDGER_PATH.write_text(report_data + "\n", encoding="utf-8")
        print(report_data if args.json else format_real_audit_text(ledger))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
