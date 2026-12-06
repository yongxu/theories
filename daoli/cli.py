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
import inspect
import json
import sys
from collections.abc import Mapping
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
    ANTI_GREEN_LIGHT_CERTIFICATION,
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
        "parse": "Parse a four-channel surface file (.wen/.prc) and emit AST/rendered form.",
        "roundtrip": "Check lossless 文 <-> EN ASCII <-> Typed AST round-trip equivalence.",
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
        if name in {"parse", "roundtrip", "compile"}:
            cmd.add_argument("--grammar", choices=("auto", "prc1", "zh_grammar"), default="auto")
            cmd.add_argument("--scope", type=Path, help="Chinese grammar scope JSON for a source file.")
        cmd.add_argument("--surface", action="store_true", help="Treat target as four-channel surface syntax.")
        cmd.add_argument("--mode", choices=("auto", "wen", "ascii"), default="auto", help="Four-channel surface parser mode.")
        cmd.add_argument("--manifest", type=Path, help="Optional open-identifier import manifest JSON.")
        cmd.add_argument("--format", choices=("ast", "wen", "ascii", "lean", "bundle"), default="ast", help="Rendered output format for parse.")
        cmd.add_argument("--steps", type=int, help="Maximum number of process steps.")
        cmd.add_argument("--backend", choices=("python", "wasm", "both"), default="python", help="Execution backend: Stage -1 Python oracle, daoli-core WASM, or differential both.")
        cmd.add_argument("--trace-out", type=Path, help="Write the JSON trace report.")
        cmd.add_argument("--trace", nargs="?", const=True, type=Path, help="Show the trace or read a JSON trajectory.")
        cmd.add_argument("--json", action="store_true", help="Emit the full JSON report.")


def _select_subcase(data: Any, sub_id: str | None) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise ValueError("Expected a PRC case object")
    if data.get("stage") == "reading_lock" and sub_id in (None, data.get("sub_id", data.get("case_id"))):
        return data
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


def _is_surface_input(args: argparse.Namespace, target_path: Path, raw_text: str) -> bool:
    if getattr(args, "surface", False):
        return True
    if target_path.suffix.lower() in {".wen", ".prc"}:
        return True
    if target_path.suffix.lower() != ".json" and not raw_text.lstrip().startswith(("{", "[")):
        return True
    return False


def _load_surface_manifest(args: argparse.Namespace):
    from . import prc_surface

    manifest_path = getattr(args, "manifest", None)
    if manifest_path is None:
        return prc_surface.load_import_manifest()
    try:
        return prc_surface.load_import_manifest(manifest_path)
    except prc_ir.PrcCompileError:
        if args.command != "refute":
            raise
        # The manifest loader can reject a forged reason before bindings are resolved.
        data = prc_ir.load_exact_json_file(manifest_path)
        for entry in data.get("entries", ()):
            _check_target_b_reason(entry)
        raise


def _check_target_b_reason(entry: Mapping[str, Any]) -> None:
    reasons = entry.get("unsupported_backend_reasons", {})
    if not isinstance(reasons, Mapping):
        raise ValueError("unsupported_backend_reasons must be a mapping")
    reason = reasons.get("target_b", prc_ir.VERDICT_UNBOUNDED_DELEGATE)
    if reason != prc_ir.VERDICT_UNBOUNDED_DELEGATE:
        raise prc_ir.PrcCompileError(prc_ir.TAMPER_FORGED_CERTIFICATION,
                                     f"Invalid Target B delegation verdict {reason!r}")


def _parse_surface_ast(raw_text: str, args: argparse.Namespace, manifest: Any):
    from . import prc_surface

    sig = inspect.signature(prc_surface.parse_surface)
    kwargs: dict[str, Any] = {}
    if "mode" in sig.parameters:
        kwargs["mode"] = getattr(args, "mode", "auto")
    if "manifest" in sig.parameters:
        kwargs["manifest"] = manifest
    return prc_surface.parse_surface(raw_text, **kwargs)


def _accepts_manifest(fn) -> bool:
    params = inspect.signature(fn).parameters
    return "manifest" in params or any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values())


def _call_surface_lowerer(fn, source, manifest, stage, selected_id):
    kwargs = {"manifest": manifest, "stage": stage}
    if selected_id is not None or "selected_id" in inspect.signature(fn).parameters:
        kwargs["selected_id"] = selected_id
    return fn(source, **kwargs)


def _lower_surface(ast, raw_text, manifest, stage, selected_id=None):
    from . import prc_surface

    if hasattr(prc_surface, "lower_surface"):
        return _call_surface_lowerer(prc_surface.lower_surface, ast, manifest, stage, selected_id)
    if hasattr(prc_surface, "build_manifest_bundle_from_surface"):
        return _call_surface_lowerer(prc_surface.build_manifest_bundle_from_surface, raw_text, manifest, stage, selected_id)
    bundle = _call_surface_lowerer(prc_surface.ast_to_bundle, ast, manifest, stage, selected_id)
    return {"verdict": "LOWERED_OK", "bundle_dict": bundle}


def _require_prc_typecheck(raw):
    checked = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(raw))
    if not checked.ok:
        first = checked.diagnostics[0]
        raise prc_ir.PrcCompileError(checked.verdict, first["detail"], location=first["decl_id"])


def _resolve_cli_surface_target(command, resolved, sub_id):
    from .prc_surface import _query_target

    declarations = resolved["declarations"]
    kinds = {"law", "claim", "pair"} if command in {"refute", "compile"} else {"run_monitor"}
    eligible = [d for d in declarations if d["kind"] in kinds]
    if command == "run" and not eligible:
        eligible = [d for d in declarations if d["kind"] in {"pair", "sys"}]
    sub_id = _query_target(resolved.get("query"), sub_id, {d["kind"] for d in eligible})
    if sub_id is not None:
        for d in eligible:
            if d["id"] == sub_id:
                return d
        raise ValueError(f"Unknown or ineligible target {sub_id!r} for {command}")
    if len(eligible) > 1:
        raise ValueError(f"Ambiguous surface targets {[d['id'] for d in eligible]}; select one with --sub")
    return eligible[0] if eligible else None


def _surface_diag_fields(exc: prc_ir.PrcCompileError, raw_text: str | None = None) -> dict[str, Any]:
    fields: dict[str, Any] = {}
    span = getattr(exc, "span", None)
    meta = getattr(exc, "meta", None) or {}
    diag = getattr(exc, "diagnostic", None)
    if span is None and diag is not None:
        span = getattr(diag, "span", None)
    if span is None and isinstance(meta, dict) and isinstance(meta.get("span"), dict):
        span_dict = dict(meta["span"])
        line = span_dict.get("line")
        col = span_dict.get("col")
        end_line = span_dict.get("end_line", line)
        end_col = span_dict.get("end_col", col)
    elif span is not None:
        line = getattr(span, "line", None)
        col = getattr(span, "col", None)
        end_line = getattr(span, "end_line", line)
        end_col = getattr(span, "end_col", col)
        span_dict = span.to_dict() if hasattr(span, "to_dict") else {}
        if "end_line" not in span_dict and end_line is not None:
            span_dict["end_line"] = end_line
    else:
        line = col = end_line = end_col = None
        span_dict = None
    if span_dict is not None:
        fields["span"] = span_dict
    if line is not None:
        fields["line"] = line
    if col is not None:
        fields["col"] = col
    if end_line is not None:
        fields["end_line"] = end_line
    if end_col is not None:
        fields["end_col"] = end_col
    channel = getattr(exc, "channel", None) or (getattr(diag, "channel", None) if diag is not None else None)
    if channel is None and isinstance(meta, dict):
        channel = meta.get("channel")
    if channel is None and (span_dict is not None or exc.__class__.__name__ == "SurfaceParseError"):
        code = exc.code
        if code == prc_ir.COMPILE_ERR_HOMOGRAPH:
            channel = "channel_1_operator"
        elif code in {prc_ir.COMPILE_ERR_SCALE_AMBIGUITY, prc_ir.COMPILE_ERR_PRECEDENCE}:
            channel = "channel_2_operator"
        elif code == prc_ir.COMPILE_ERR_SCOPE_COLLISION:
            channel = "channel_3_4_binder"
        elif code in {prc_ir.COMPILE_ERR_SMUGGLE, prc_ir.COMPILE_ERR_TAINT_DROP, prc_ir.TAMPER_S3_ANCHOR}:
            channel = "firewall_2"
        else:
            channel = "surface"
    if channel is not None:
        fields["channel"] = channel
    tok = getattr(exc, "offending_token", None) or (getattr(diag, "offending_token", None) if diag is not None else None)
    if tok is None and isinstance(meta, dict):
        tok = meta.get("offending_token")
    if tok is None and raw_text is not None and line is not None and col is not None:
        lines = raw_text.splitlines()
        if 1 <= line <= len(lines):
            row = lines[line - 1]
            if end_col is not None and end_col > col:
                tok = row[col - 1 : end_col - 1]
    if tok is not None:
        fields["offending_token"] = tok
    return fields


def _promote_run_report(report: dict[str, Any], bundle: Any, prc_ir: Any, decl_fn: Any) -> dict[str, Any]:
    out = dict(report)
    witness = out.get("witness")
    if isinstance(witness, dict):
        for key in ("storage_before", "storage_after"):
            val = witness.get(key)
            if isinstance(val, dict) and val.get("tag") == "Rat":
                q = prc_ir.to_exact_fraction(f"{val['num']}/{val['den']}", key)
                out.setdefault(key, q.numerator if q.denominator == 1 else q)
    pair = decl_fn(bundle, prc_ir.PairDecl, "pair_id")
    if pair is not None and pair.bound_R is not None and "bound_R" not in out:
        b = prc_ir.to_exact_fraction(pair.bound_R, "bound_R")
        out["bound_R"] = b.numerator if b.denominator == 1 else b
    out.setdefault("steps_executed", 1 if isinstance(witness, dict) else 0)
    out.setdefault("bound_exceeded", out.get("verdict") == prc_ir.VERDICT_OBSTRUCTED)
    return out


def run_prc_command(args: argparse.Namespace, repo_root: Path = DEFAULT_REPO_ROOT) -> int:
    from . import prc_surface
    from .target_b import (
        _UNSET,
        _check_bundle_certification_tamper,
        _decl,
        _find_forged_certification,
        evaluate_target_c_monitor,
    )

    raw_text: str | None = None
    report: dict[str, Any] | None = None
    compiler_exit = None
    grammar_request = None
    try:
        target_path = Path(args.target)
        raw_text = target_path.read_text(encoding="utf-8")
        is_surface = _is_surface_input(args, target_path, raw_text)

        if args.command in {"parse", "roundtrip", "compile"}:
            grammar_request = prc_surface.zh_grammar_request(raw_text, args.grammar, args.scope)
        if grammar_request is not None:
            backend_mode = getattr(args, "backend", "python")
            if backend_mode == "wasm":
                from .wasm_dispatch import run_prc_via_wasm
                report = run_prc_via_wasm(args.command, None, grammar_request, repo_root=repo_root)
                compiler_exit = report["exit_code"]
            else:
                report = prc_surface.run_zh_grammar(args.command, grammar_request)
                compiler_exit = report["exit_code"]
                if backend_mode == "both":
                    from .wasm_dispatch import check_wasm_parity, run_prc_via_wasm
                    wasm_rep = run_prc_via_wasm(args.command, None, grammar_request, repo_root=repo_root)
                    parity = check_wasm_parity(report, wasm_rep)
                    report = {**report, "wasm_parity": parity}
                    if not parity["matched"]:
                        report["verdict"] = "COMPILE_ERROR:WASM_DIFFERENTIAL_MISMATCH"
                        compiler_exit = 4
        elif args.command in {"parse", "roundtrip"}:
            manifest = _load_surface_manifest(args)
            if not is_surface and hasattr(prc_surface, "bundle_to_ast"):
                json_raw = _select_subcase(prc_ir.loads_exact_json(raw_text), args.sub)
                _require_prc_typecheck(json_raw)
                ast = prc_surface.bundle_to_ast(json_raw)
            else:
                ast = _parse_surface_ast(raw_text, args, manifest)
            resolved = prc_surface.resolve_surface(ast, manifest)
            if is_surface and args.sub is not None and not any(d["id"] == args.sub for d in resolved["declarations"]):
                raise ValueError(f"Unknown declaration {args.sub!r}")
            if is_surface:
                selected_id = args.sub if args.sub in {d["id"] for d in resolved["declarations"]
                                                       if d["kind"] in prc_surface._LOWERABLE_TARGETS} else None
                check_raw = prc_surface.ast_to_bundle(ast, manifest=manifest, stage=args.stage or "compile",
                                                      selected_id=selected_id)
                _require_prc_typecheck(check_raw)
            to_wen_fn = getattr(prc_surface, "to_wen", prc_surface.print_wen)
            to_ascii_fn = getattr(prc_surface, "to_ascii", prc_surface.print_ascii)
            wen_text = to_wen_fn(ast)
            ascii_text = to_ascii_fn(ast)
            if args.command == "parse":
                to_lean_fn = getattr(prc_surface, "to_lean", None)
                lean_text = None
                if callable(to_lean_fn):
                    kwargs = {"manifest": manifest} if _accepts_manifest(to_lean_fn) else {}
                    lean_text = to_lean_fn(ast, use_dsl=getattr(args, "use_dsl", False), **kwargs)
                if lean_text is not None and getattr(args, "emit_lean", None):
                    args.emit_lean.write_text(lean_text, encoding="utf-8")
                report = {
                    "verdict": prc_ir.VERDICT_PASSED_TYPECHECK,
                    "source_style": getattr(ast, "source_style", "auto"),
                    "declarations": resolved["declarations"],
                    "v_set_map": resolved["v_set_map"],
                    "wen": wen_text,
                    "ascii": ascii_text,
                }
                if lean_text is not None:
                    report["lean"] = lean_text
                if getattr(args, "format", "ast") == "bundle":
                    stage = args.stage or "compile"
                    selected_id = args.sub if is_surface else None
                    lowered = _lower_surface(ast, raw_text, manifest, stage, selected_id=selected_id)
                    if lowered.get("verdict") == "LOWERED_OK":
                        _require_prc_typecheck(lowered["bundle_dict"])
                        report["bundle"] = lowered["bundle_dict"]
                    elif lowered.get("verdict") == prc_ir.VERDICT_UNBOUNDED_DELEGATE:
                        report["bundle"] = _call_surface_lowerer(prc_surface.ast_to_bundle, ast, manifest,
                                                                 stage, selected_id)
                    else:
                        report = lowered
            else:
                check_rt_fn = getattr(prc_surface, "check_roundtrip", None)
                if callable(check_rt_fn):
                    if _accepts_manifest(check_rt_fn):
                        rt = check_rt_fn(ast, manifest=manifest)
                    else:
                        try:
                            rt = check_rt_fn(ast)
                        except TypeError:
                            rt = check_rt_fn(raw_text)
                else:
                    ast_from_wen = _parse_surface_ast(wen_text, args, manifest)
                    ast_from_ascii = _parse_surface_ast(ascii_text, args, manifest)
                    ascii_via_wen = to_ascii_fn(ast_from_wen)
                    wen_via_ascii = to_wen_fn(ast_from_ascii)
                    ascii_eq = ascii_via_wen == ascii_text
                    alpha_wen = prc_surface.alpha_equiv(ast, ast_from_wen, manifest)
                    alpha_ascii = prc_surface.alpha_equiv(ast, ast_from_ascii, manifest)
                    rt = {
                        "ok": bool(ascii_eq and alpha_wen and alpha_ascii),
                        "ascii_roundtrip_equal": ascii_eq,
                        "alpha_equiv_wen": alpha_wen,
                        "alpha_equiv_ascii": alpha_ascii,
                        "wen": wen_text,
                        "ascii": ascii_text,
                        "ascii_via_wen": ascii_via_wen,
                        "wen_via_ascii": wen_via_ascii,
                    }
                ok = bool(rt.get("ok", rt.get("passed", rt.get("roundtrip_ok", False))))
                report = {
                    "verdict": prc_ir.VERDICT_PASSED_TYPECHECK if ok else "INVALID_INPUT",
                    **rt,
                }
                if not ok:
                    report.setdefault("reason", "Surface round-trip check failed")
        else:
            raw: dict[str, Any] | None = None
            manifest = None
            if is_surface:
                target_stage = args.stage or args.command
                manifest = _load_surface_manifest(args)
                ast = _parse_surface_ast(raw_text, args, manifest)
                resolved = prc_surface.resolve_surface(ast, manifest)
                if args.command == "refute":
                    for decl in resolved.get("declarations", ()):
                        for entry in decl.get("manifest_bindings", ()):
                            _check_target_b_reason(entry)
                target_decl = _resolve_cli_surface_target(args.command, resolved, args.sub)
                if args.command == "refute" and target_decl is not None:
                    for entry in target_decl.get("manifest_bindings", ()):
                        if "target_b" not in entry.get("supported_backends", ()):
                            if target_decl["kind"] in {"law", "claim"}:
                                check_res = _call_surface_lowerer(
                                    prc_surface.build_manifest_bundle_from_surface,
                                    ast,
                                    manifest,
                                    "compile",
                                    target_decl["id"],
                                )
                                base_dict = check_res["bundle_dict"]
                            else:
                                base_dict = _call_surface_lowerer(
                                    prc_surface.ast_to_bundle,
                                    ast,
                                    manifest,
                                    target_stage,
                                    target_decl["id"],
                                )
                            checked = prc_ir.compile_check_bundle(prc_ir.parse_prc_bundle(base_dict))
                            if not checked.ok:
                                report = checked.to_dict()
                            else:
                                report = {
                                    "verdict": prc_ir.VERDICT_UNBOUNDED_DELEGATE,
                                    "manifest_entry": entry,
                                    "noncomputable": entry.get("noncomputable", True),
                                    "supported_backends": entry.get("supported_backends", ()),
                                    "resolved": resolved,
                                }
                            break
                if report is None:
                    selected_id = target_decl["id"] if target_decl is not None else args.sub
                    lowered = _lower_surface(ast, raw_text, manifest, target_stage, selected_id=selected_id)
                    verdict = lowered.get("verdict")
                    if verdict == "LOWERED_OK":
                        raw = lowered["bundle_dict"]
                        if raw.get("stage") != target_stage:
                            raw = {**raw, "stage": target_stage}
                    elif args.command == "refute" and not (
                        verdict in (prc_ir.VERDICT_UNBOUNDED_DELEGATE, "INVALID_INPUT")
                        or isinstance(verdict, str) and verdict.startswith(("COMPILE_ERROR:", "REJECTED_TAMPER:"))
                    ):
                        raise prc_ir.PrcCompileError(
                            prc_ir.TAMPER_FORGED_CERTIFICATION,
                            f"Surface lowering returned an invalid Target B verdict {verdict!r}",
                        )
                    else:
                        report = lowered
            else:
                if args.manifest is not None:
                    manifest = _load_surface_manifest(args)
                raw = _select_subcase(prc_ir.loads_exact_json(raw_text), args.sub)
                if args.stage:
                    raw = {**raw, "stage": args.stage}

            if report is None and raw is not None:
                if args.command in {"run", "monitor"}:
                    forged_raw = _find_forged_certification(raw)
                    if forged_raw is not _UNSET:
                        raise prc_ir.PrcCompileError(
                            prc_ir.TAMPER_FORGED_CERTIFICATION,
                            f"Forged overall_certification {forged_raw!r}; must be {ANTI_GREEN_LIGHT_CERTIFICATION!r}",
                        )
                if isinstance(args.trace, Path):
                    trace = prc_ir.load_exact_json_file(args.trace)
                    forged_trace = _find_forged_certification(trace)
                    if forged_trace is not _UNSET:
                        raise prc_ir.PrcCompileError(
                            prc_ir.TAMPER_FORGED_CERTIFICATION,
                            f"Forged overall_certification {forged_trace!r} in --trace; must be {ANTI_GREEN_LIGHT_CERTIFICATION!r}",
                        )
                    rows = trace.get("trajectory", trace.get("trace")) if isinstance(trace, dict) else trace
                    if not isinstance(rows, list):
                        raise ValueError("Expected a trajectory array in --trace")
                    declarations = [dict(d) for d in raw.get("declarations", ())]
                    query = raw.get("query")
                    if query is None:
                        query = {}
                    elif not isinstance(query, Mapping):
                        raise ValueError("query must be a mapping")
                    selected = query.get("monitor_id", query.get("run_id"))
                    monitors = [d for d in declarations if d.get("kind") == "run_monitor"
                                and (selected is None or d.get("id") == selected)]
                    if len(monitors) != 1:
                        raise ValueError("--trace requires one run_monitor declaration")
                    monitors[0]["trajectory"] = rows
                    raw = {**raw, "declarations": declarations, "query": query}
                bundle = prc_ir.parse_prc_bundle(raw)
                backend_mode = getattr(args, "backend", "python")
                if backend_mode == "wasm":
                    from .wasm_dispatch import run_prc_via_wasm

                    report = run_prc_via_wasm(args.command, raw, repo_root=repo_root)
                    if args.command == "run":
                        report = _promote_run_report(report, bundle, prc_ir, _decl)
                    compiler_exit = report["exit_code"]
                else:
                    if args.command == "run":
                        forged = _check_bundle_certification_tamper(bundle)
                        if forged is not _UNSET:
                            raise prc_ir.PrcCompileError(
                                prc_ir.TAMPER_FORGED_CERTIFICATION,
                                f"Forged overall_certification {forged!r}; must be {ANTI_GREEN_LIGHT_CERTIFICATION!r}",
                            )
                        checked = prc_ir.compile_check_bundle(bundle)
                        if not checked.ok:
                            report = {**checked.to_dict(), "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}
                        else:
                            steps_limit = None
                            if getattr(args, "steps", None) is not None:
                                steps_limit = prc_ir.to_exact_int(args.steps, "steps")
                                if steps_limit < 0:
                                    raise ValueError("steps must be nonnegative")
                            if steps_limit == 0:
                                report = _promote_run_report(
                                    {"verdict": prc_ir.VERDICT_WITNESS_FOUND, "exit_code": 0, "steps_executed": 0, "bound_exceeded": False},
                                    bundle,
                                    prc_ir,
                                    _decl,
                                )
                            else:
                                from .wasm_dispatch import run_prc_via_wasm
                                run_raw = raw
                                if steps_limit is not None:
                                    run_raw = {
                                        **raw,
                                        "declarations": [
                                            {**d, "trajectory": d["trajectory"][: steps_limit + 1]}
                                            if d.get("kind") == "run_monitor" and isinstance(d.get("trajectory"), list)
                                            else d
                                            for d in raw.get("declarations", ())
                                        ],
                                    }
                                report = _promote_run_report(
                                    run_prc_via_wasm("run", run_raw, repo_root=repo_root),
                                    bundle,
                                    prc_ir,
                                    _decl,
                                )
                        compiler_exit = report["exit_code"]
                    elif args.command == "monitor":
                        report = evaluate_target_c_monitor(bundle, verify_lean=args.verify_lean, repo_root=repo_root)
                    elif args.command == "compile":
                        from .target_a import compile_target_a

                        opts = {k: getattr(args, k) for k in ("bound_n", "bound_k") if getattr(args, k) is not None}
                        if args.manifest is not None:
                            opts["manifest"] = manifest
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
                        compiler_exit = report["exit_code"]
                    else:
                        from .target_b import evaluate_target_b

                        opts = {k: getattr(args, k) for k in ("bound_n", "bound_k") if getattr(args, k) is not None}
                        report = evaluate_target_b(bundle, smt_mode=args.smt, verify_lean=args.verify_lean,
                                                   repo_root=repo_root, **opts)
                    if backend_mode == "both":
                        from .wasm_dispatch import check_wasm_parity, run_prc_via_wasm

                        py_rc = compiler_exit if compiler_exit is not None else prc_ir.verdict_exit_code(report["verdict"])
                        wasm_rep = run_prc_via_wasm(args.command, raw, repo_root=repo_root)
                        parity = check_wasm_parity({**report, "exit_code": py_rc}, wasm_rep)
                        report = {**report, "wasm_parity": parity}
                        if not parity["matched"]:
                            report["verdict"] = "COMPILE_ERROR:WASM_DIFFERENTIAL_MISMATCH"
                            compiler_exit = 4
    except prc_ir.PrcCompileError as exc:
        diag_fields = _surface_diag_fields(exc, raw_text)
        report = {"verdict": exc.code, "reason": exc.detail, **exc.to_dict(), **diag_fields}
    except (ValueError, TypeError, OSError, KeyError) as exc:
        report = {"verdict": "INVALID_INPUT", "reason": str(exc)}
    if args.command in {"run", "monitor"} and "overall_certification" not in report:
        report["overall_certification"] = ANTI_GREEN_LIGHT_CERTIFICATION
    report["exit_code"] = compiler_exit if compiler_exit is not None else prc_ir.verdict_exit_code(report["verdict"])
    serialized = json.dumps(prc_ir.json_safe(report), indent=2, ensure_ascii=False, allow_nan=False)
    if args.trace_out:
        try:
            args.trace_out.write_text(serialized + "\n", encoding="utf-8")
        except OSError as exc:
            print(str(exc), file=sys.stderr)
            return 2
    if args.json or args.trace or grammar_request is not None:
        print(serialized)
    elif args.command == "parse" and getattr(args, "format", "ast") in {"wen", "ascii", "lean"} and getattr(args, "format", "ast") in report:
        print(str(report[args.format]).rstrip("\n"))
    else:
        print(report.get("reason", report["verdict"]))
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

    if args.command in {"refute", "monitor", "compile", "parse", "roundtrip"} or (
        args.command == "run"
        and (
            args.sub is not None
            or getattr(args, "surface", False)
            or Path(args.target).suffix.lower() in {".json", ".wen", ".prc"}
            or (args.target != "all" and args.target not in specs and Path(args.target).is_file())
        )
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
