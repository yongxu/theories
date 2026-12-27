"""Command-line interface for Open Mirror (一体之器 · 敞镜)."""

from __future__ import annotations

import importlib
import json
from pathlib import Path
import sys
from typing import Sequence

from mirror.contracts import loads_strict_json
from mirror.cards import ProviderConfigError
from mirror.mcp_server import serve_mcp
from ._audit_cmds import (
    _BOUNDARY_GATE_RESULTS,
    _action_flags,
    _boundary_action_view,
    _boundary_claim_view,
    _cmd_action_boundary,
    _cmd_aggregate_attention,
    _cmd_audit_claim,
    _cmd_boundary_check,
    _cmd_check_action,
    _cmd_cite,
    _cmd_extract,
    _cmd_meta_revision_check,
    _cmd_verify_undo,
    _load_strict_json_arg,
    _print_action_result,
)
from ._calc_cmds import (
    _cmd_handoff,
    _cmd_prw_phi,
    _cmd_thermometer,
)
from ._parser import build_parser
from ._prose_cmds import (
    _cmd_chat,
    _cmd_demo,
    _cmd_report,
    _cmd_serve,
    _cmd_verify_golden,
    _parse_context_arg,
)
from ._wen_cmds import (
    _cmd_wen,
    _cmd_wen_refresh,
    _cmd_wen_workbench,
)


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "demo":
            return _cmd_demo(args)
        if args.command == "check-action":
            return _cmd_check_action(args)
        if args.command == "mcp":
            return serve_mcp()
        if args.command == "chat":
            return _cmd_chat(args)
        if args.command == "serve":
            return _cmd_serve(args)
        if args.command == "report":
            return _cmd_report(args)
        if args.command == "verify-golden":
            return _cmd_verify_golden(args)
        if args.command == "cite":
            return _cmd_cite(args)
        if args.command == "audit-claim":
            return _cmd_audit_claim(args)
        if args.command == "thermometer":
            return _cmd_thermometer(args)
        if args.command in ("reading", "response", "replies", "inquiry", "renewal", "lineage"):
            return _cmd_handoff(args)
        if args.command == "prw-phi":
            return _cmd_prw_phi(args)
        if args.command == "wen":
            return _cmd_wen(args)
        if args.command == "verify-seed":
            verify_seed = importlib.import_module("mirror.verify_seed")
            sub_argv: list[str] = []
            if args.list:
                sub_argv.append("--list")
            if args.only is not None:
                sub_argv.extend(["--only", args.only])
            if args.profile is not None:
                sub_argv.extend(["--profile", args.profile])
            if args.with_nanoda:
                sub_argv.append("--with-nanoda")
            if args.as_json:
                sub_argv.append("--json")
            if args.out is not None:
                sub_argv.extend(["--out", args.out])
            if args.repo_root is not None:
                sub_argv.extend(["--repo-root", args.repo_root])
            return int(verify_seed.main(sub_argv))
        if args.command == "boundary-check":
            try:
                return _cmd_boundary_check(args)
            except (TypeError, AttributeError) as exc:
                raise ValueError(f"boundary-check got a malformed input: {exc}") from exc
        if args.command == "action-boundary":
            try:
                return _cmd_action_boundary(args)
            except (TypeError, AttributeError) as exc:
                raise ValueError(f"action-boundary got a malformed input: {exc}") from exc
        if args.command == "verify-undo":
            return _cmd_verify_undo(args)
        if args.command == "aggregate-attention":
            return _cmd_aggregate_attention(args)
        if args.command == "meta-revision-check":
            return _cmd_meta_revision_check(args)
        if args.command == "shadow-audit":
            real_trace_audit = importlib.import_module("mirror.guards.real_trace_audit")
            sub_argv: list[str] = ["--repo-root", args.repo_root]
            if args.git_limit is not None:
                sub_argv.extend(["--git-limit", str(args.git_limit)])
            if args.rev_range is not None:
                sub_argv.extend(["--rev-range", args.rev_range])
            if args.jsonl is not None:
                sub_argv.extend(["--jsonl", args.jsonl])
            if args.transcript is not None:
                sub_argv.extend(["--transcript", args.transcript])
            if args.allow_undeclared_provenance:
                sub_argv.append("--allow-undeclared-provenance")
            if args.as_json:
                sub_argv.append("--json")
            return int(real_trace_audit.main(sub_argv))
        if args.command == "collab-lighthouse":
            collab_lighthouse = importlib.import_module("mirror.guards.collab_lighthouse")
            sub_argv = []
            if args.repo_root is not None:
                sub_argv.extend(["--repo", args.repo_root])
            if args.rev_range is not None:
                sub_argv.extend(["--range", args.rev_range])
            elif args.staged:
                sub_argv.append("--staged")
            elif args.working_tree:
                sub_argv.append("--working-tree")
            if args.as_json:
                sub_argv.append("--json")
            sub_argv.extend(
                [
                    "--max-net-new-files",
                    str(args.max_net_new_files),
                    "--max-net-insertions",
                    str(args.max_net_insertions),
                    "--max-unintegrated-sprawl-files",
                    str(args.max_unintegrated_sprawl_files),
                    "--max-shadow-lean-files",
                    str(args.max_shadow_lean_files),
                ]
            )
            return int(collab_lighthouse.main(sub_argv))
        if args.command == "situation-loop":
            sl = importlib.import_module("mirror.thermometer.situation_loop")
            if args.input_json is not None:
                raw_text = (
                    sys.stdin.read()
                    if args.input_json == "-"
                    else Path(args.input_json).read_text(encoding="utf-8")
                )
                spec = loads_strict_json(raw_text)
                if not isinstance(spec, dict):
                    raise ValueError("--input-json must decode to a JSON object")
                report = sl.run_situation_loop(
                    spec,
                    repo_root=args.repo_root,
                    wen_m0_bin=args.wen_m0_bin,
                )
            else:
                report = sl.run_builtin_situation_scenarios(
                    scenario=args.scenario,
                    repo_root=args.repo_root,
                    wen_m0_bin=args.wen_m0_bin,
                )
            if args.as_json:
                print(json.dumps(report, ensure_ascii=False, indent=2))
            else:
                print(sl.format_situation_loop_card(report))
            return 0 if "scenarios" in report else int(report.get("exit_code", 2))
        if args.command == "situation-propose":
            sp = importlib.import_module("mirror.thermometer.situation_proposer")
            suite = sp.run_step2_calibration_suite(
                case=args.case,
                repo_root=args.repo_root,
                wen_m0_bin=args.wen_m0_bin,
            )
            if args.as_json:
                print(json.dumps(suite, ensure_ascii=False, indent=2))
            else:
                print(sp.format_calibration_scorecard(suite))
            return 0
        if args.command == "extract":
            return _cmd_extract(args)
        if args.command == "workflow-lattice":
            wl = importlib.import_module("mirror.guards.workflow_lattice")
            sub_argv = []
            if args.rev_range is not None:
                sub_argv.extend(["--range", args.rev_range, "--repo-root", args.repo_root])
            if args.before_dir is not None:
                sub_argv.extend(["--before-dir", args.before_dir])
            if args.after_dir is not None:
                sub_argv.extend(["--after-dir", args.after_dir])
            if args.as_json:
                sub_argv.append("--json")
            return int(wl.main(sub_argv))
    except (ValueError, KeyError, OSError, RecursionError, ProviderConfigError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    return 0


__all__ = [
    "build_parser",
    "main",
]
