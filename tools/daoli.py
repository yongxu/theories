#!/usr/bin/env python3
"""Unified 道理 / Wisdom formal runtime & Rosetta IR CLI (`python3 -B tools/daoli.py`).

AI-written (28 November 2026). Pure Python 3 standard library (`-O`-safe, no `assert`).
Provides one single command-line entry point unifying:
  - `check <spec.json> [--verify-lean] [--json]`
      Auto-dispatches both `guarded_alignment` pipeline/proposal specs AND 6-slot
      `structural_case` specs, always parsing JSON decimals with `parse_float=Fraction`.
  - `diagnose [case|example|all|cases|examples|list] [--verify-lean] [--json]`
      Runs built-in cross-domain structural cases AND built-in guarded-alignment examples.
  - `audit-trajectory`, `audit-demo`, `audit-real`, `audit-llm`
      Delegates directly to `guarded_alignment.cli`.
  - `ir <verify|render|check>` (also accepts `--verify`, `--render`, `--check`)
      Delegates cleanly to `tools/research/wisdom_ir.py` if present, falling back to
      `tools/research/daoli_rosetta.py`.

Rule 2 boundary: Exact rational checks and receipt-verified Lean anchors check model
premises and exact declaration provenance only; they NEVER certify real-world truth.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType
from typing import Any, Sequence

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
RUNTIME_DIR: Path = REPO_ROOT / "experiments" / "guarded-alignment-runtime"

for _p in (str(RUNTIME_DIR), str(REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from guarded_alignment.cli import main as guarded_cli_main  # noqa: E402
from guarded_alignment.diagnostics import (  # noqa: E402
    DiagnosticReport,
    collect_report_lean_anchors,
    evaluate_pipeline_spec,
)
from guarded_alignment.examples import builtin_example_specs, run_builtin_example  # noqa: E402
from guarded_alignment.structural_cases import (  # noqa: E402
    STRUCTURAL_CASES,
    DiagnosisReport,
    collect_diagnosis_lean_anchors,
    diagnose_case,
    format_anchor_verification_text,
    format_diagnosis_text,
    get_structural_case,
    is_structural_case_spec,
    load_exact_json_file,
    load_verified_anchor_index,
    verify_lean_anchors_detailed,
)

AUDIT_SUBCOMMANDS: frozenset[str] = frozenset(
    {"audit-trajectory", "audit-demo", "audit-real", "audit-llm"}
)


def _format_diag_item(
    rep: DiagnosisReport,
    *,
    verify_lean: bool,
    repo_root: Path,
    anchor_index: dict[str, Any] | None = None,
    source_cache: dict[str, str] | None = None,
) -> tuple[dict[str, Any], str, bool]:
    ver: dict[str, Any] | None = None
    missing = False
    if verify_lean:
        anchors = collect_diagnosis_lean_anchors(rep)
        ver = verify_lean_anchors_detailed(
            anchors,
            repo_root=repo_root,
            anchor_index=anchor_index,
            source_cache=source_cache,
        )
        missing = bool(ver["missing"])
    data = rep.to_dict()
    if ver is not None:
        data["lean_anchor_verification"] = ver
    text = format_diagnosis_text(rep, anchor_verification=ver)
    return data, text, missing


def _format_pipeline_item(
    rep: DiagnosticReport,
    *,
    verify_lean: bool,
    repo_root: Path,
    anchor_index: dict[str, Any] | None = None,
    source_cache: dict[str, str] | None = None,
) -> tuple[dict[str, Any], str, bool]:
    ver: dict[str, Any] | None = None
    missing = False
    if verify_lean:
        anchors = collect_report_lean_anchors(rep)
        ver = verify_lean_anchors_detailed(
            anchors,
            repo_root=repo_root,
            anchor_index=anchor_index,
            source_cache=source_cache,
        )
        missing = bool(ver["missing"])
    data = rep.to_dict()
    if ver is not None:
        data["lean_anchor_verification"] = ver
    text = rep.format_text()
    if ver is not None:
        text = text + "\n" + format_anchor_verification_text(ver)
    return data, text, missing


def _load_script_module(module_name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(module_name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load module from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _run_ir(rest: list[str], repo_root: Path) -> int:
    wisdom_ir_path = repo_root / "tools" / "research" / "wisdom_ir.py"
    wisdom_ir_data = repo_root / "theories" / "becoming" / "results" / "data" / "wisdom-ir.json"
    rosetta_path = repo_root / "tools" / "research" / "daoli_rosetta.py"

    explicit_data = any(tok == "--data" or tok.startswith("--data=") for tok in rest)
    if wisdom_ir_path.is_file() and (wisdom_ir_data.is_file() or explicit_data):
        target_path = wisdom_ir_path
        mod_name = "_daoli_cli_wisdom_ir"
    elif rosetta_path.is_file():
        target_path = rosetta_path
        mod_name = "_daoli_cli_daoli_rosetta"
    else:
        print(
            "Neither tools/research/wisdom_ir.py nor tools/research/daoli_rosetta.py was found.",
            file=sys.stderr,
        )
        return 2

    src_text = target_path.read_text(encoding="utf-8")
    uses_subparsers = "add_subparsers" in src_text

    forwarded: list[str] = []
    if not rest:
        forwarded = ["check"] if uses_subparsers else ["--check"]
    else:
        for idx, tok in enumerate(rest):
            if idx == 0 and tok in ("verify", "render", "check"):
                forwarded.append(tok if uses_subparsers else f"--{tok}")
            elif idx == 0 and tok in ("--verify", "--render", "--check") and uses_subparsers:
                forwarded.append(tok[2:])
            else:
                forwarded.append(tok)

    mod = _load_script_module(mod_name, target_path)
    main_fn = getattr(mod, "main", None)
    if not callable(main_fn):
        print(f"IR module {target_path} does not expose a callable main(argv).", file=sys.stderr)
        return 2
    rc = main_fn(forwarded)
    return int(rc) if isinstance(rc, int) else 0


def _handle_check(args: argparse.Namespace, repo_root: Path) -> int:
    path = Path(args.spec_path)
    try:
        data = load_exact_json_file(path)
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        print(f"Failed to load spec {path}: {exc}", file=sys.stderr)
        return 2

    if not isinstance(data, dict):
        print(f"Spec {path} must be a JSON object, got {type(data).__name__}", file=sys.stderr)
        return 2

    try:
        if is_structural_case_spec(data):
            diag = diagnose_case(data)
            payload, text, missing = _format_diag_item(
                diag,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
            )
        else:
            rep = evaluate_pipeline_spec(data)
            payload, text, missing = _format_pipeline_item(
                rep,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
            )
    except (KeyError, ValueError) as exc:
        print(f"Spec validation failed for {path}: {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(text)
    if missing:
        return 1
    verdict = payload.get("verdict", payload.get("overall_structural_status"))
    return 3 if verdict == "OBSTRUCTED" else 0


def _handle_diagnose(args: argparse.Namespace, repo_root: Path) -> int:
    target: str = args.target
    example_specs = builtin_example_specs()

    if target == "list":
        if args.as_json:
            listing = {
                "structural_cases": [
                    {
                        "case_id": cid,
                        "domain": spec["domain"],
                        "title": spec["title"],
                    }
                    for cid, spec in STRUCTURAL_CASES.items()
                ],
                "alignment_examples": [
                    {
                        "name": name,
                        "kind": example_specs[name]["kind"],
                    }
                    for name in sorted(example_specs)
                ],
            }
            print(json.dumps(listing, indent=2, ensure_ascii=False))
            return 0
        print(f"Cross-domain structural cases ({len(STRUCTURAL_CASES)}):")
        for cid, spec in STRUCTURAL_CASES.items():
            print(f"  {cid:34s} | {spec['domain']:32s} | {spec['title']}")
        print()
        print(f"Guarded alignment examples ({len(example_specs)}):")
        for name in sorted(example_specs):
            print(f"  {name:46s} ({example_specs[name]['kind']})")
        return 0

    if target == "all":
        case_dicts: list[dict[str, Any]] = []
        case_texts: list[str] = []
        ex_dicts: list[dict[str, Any]] = []
        ex_texts: list[str] = []
        any_missing = False
        anchor_index = load_verified_anchor_index(repo_root) if args.verify_lean else None
        source_cache: dict[str, str] = {}

        for cid in STRUCTURAL_CASES:
            rep = diagnose_case(get_structural_case(cid))
            d, t, miss = _format_diag_item(
                rep,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            case_dicts.append(d)
            case_texts.append(t)
            if miss:
                any_missing = True

        for name in sorted(example_specs):
            rep_p = run_builtin_example(name)
            d, t, miss = _format_pipeline_item(
                rep_p,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            ex_dicts.append(d)
            ex_texts.append(t)
            if miss:
                any_missing = True

        if args.as_json:
            print(
                json.dumps(
                    {
                        "structural_cases": case_dicts,
                        "alignment_examples": ex_dicts,
                    },
                    indent=2,
                    ensure_ascii=False,
                )
            )
        else:
            print("=== CROSS-DOMAIN STRUCTURAL CASES ===")
            print("\n\n".join(case_texts))
            print("\n=== GUARDED ALIGNMENT EXAMPLES ===")
            print("\n\n".join(ex_texts))
        return 1 if any_missing else 0

    if target == "cases":
        case_dicts = []
        case_texts = []
        any_missing = False
        anchor_index = load_verified_anchor_index(repo_root) if args.verify_lean else None
        source_cache = {}
        for cid in STRUCTURAL_CASES:
            rep = diagnose_case(get_structural_case(cid))
            d, t, miss = _format_diag_item(
                rep,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            case_dicts.append(d)
            case_texts.append(t)
            if miss:
                any_missing = True
        if args.as_json:
            print(json.dumps(case_dicts, indent=2, ensure_ascii=False))
        else:
            print("\n\n".join(case_texts))
        return 1 if any_missing else 0

    if target == "examples":
        ex_dicts = []
        ex_texts = []
        any_missing = False
        anchor_index = load_verified_anchor_index(repo_root) if args.verify_lean else None
        source_cache = {}
        for name in sorted(example_specs):
            rep_p = run_builtin_example(name)
            d, t, miss = _format_pipeline_item(
                rep_p,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            ex_dicts.append(d)
            ex_texts.append(t)
            if miss:
                any_missing = True
        if args.as_json:
            print(json.dumps(ex_dicts, indent=2, ensure_ascii=False))
        else:
            print("\n\n".join(ex_texts))
        return 1 if any_missing else 0

    if target in STRUCTURAL_CASES:
        rep = diagnose_case(get_structural_case(target))
        d, t, miss = _format_diag_item(rep, verify_lean=args.verify_lean, repo_root=repo_root)
        if args.as_json:
            print(json.dumps(d, indent=2, ensure_ascii=False))
        else:
            print(t)
        return 1 if miss else 0

    if target in example_specs:
        rep_p = run_builtin_example(target)
        d, t, miss = _format_pipeline_item(rep_p, verify_lean=args.verify_lean, repo_root=repo_root)
        if args.as_json:
            print(json.dumps(d, indent=2, ensure_ascii=False))
        else:
            print(t)
        return 1 if miss else 0

    print(
        f"Unknown target {target!r}. Use 'list', 'all', 'cases', 'examples', a structural case ID "
        f"({', '.join(sorted(STRUCTURAL_CASES))}), or a built-in alignment example name.",
        file=sys.stderr,
    )
    return 2


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="daoli",
        description=(
            "Unified 道理 / Wisdom CLI: exact-rational structural case & alignment proposal "
            "checker, anytime-valid Ville trajectory auditor, and Rosetta/Wisdom IR verifier."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_check = sub.add_parser(
        "check",
        help="Auto-dispatch and check a pipeline, alignment proposal, or structural_case JSON spec.",
        description=(
            "Exit codes: 0 top-level verdict not OBSTRUCTED, 3 OBSTRUCTED, "
            "1 a Lean anchor missing from passed receipts, 2 bad input."
        ),
    )
    p_check.add_argument("spec_path", help="Path to JSON specification file.")
    p_check.add_argument("--verify-lean", action="store_true", help="Verify Lean anchors against passed receipts.")
    p_check.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_diag = sub.add_parser(
        "diagnose",
        help="Run built-in structural cases and alignment examples ('list', 'all', 'cases', 'examples', or name).",
    )
    p_diag.add_argument(
        "target",
        nargs="?",
        default="list",
        help="Case ID, example name, 'all', 'cases', 'examples', or 'list' (default: list).",
    )
    p_diag.add_argument("--verify-lean", action="store_true", help="Verify Lean anchors against passed receipts.")
    p_diag.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    sub.add_parser("audit-trajectory", add_help=False, help="Delegate to guarded_alignment audit-trajectory.")
    sub.add_parser("audit-demo", add_help=False, help="Delegate to guarded_alignment audit-demo.")
    sub.add_parser("audit-real", add_help=False, help="Delegate to guarded_alignment audit-real.")
    sub.add_parser("audit-llm", add_help=False, help="Delegate to guarded_alignment audit-llm.")
    sub.add_parser("ir", add_help=False, help="Delegate to wisdom_ir.py (or daoli_rosetta.py fallback): verify|render|check.")
    return parser


def main(argv: Sequence[str] | None = None, *, repo_root: Path = REPO_ROOT) -> int:
    arg_list = list(sys.argv[1:] if argv is None else argv)

    # Direct clean pass-through for delegated subcommands so their own flags and --help work verbatim.
    if arg_list and arg_list[0] in AUDIT_SUBCOMMANDS:
        return guarded_cli_main(arg_list)
    if arg_list and arg_list[0] == "ir":
        return _run_ir(arg_list[1:], repo_root)

    parser = build_parser()
    args = parser.parse_args(arg_list)

    if args.command == "check":
        return _handle_check(args, repo_root)
    if args.command == "diagnose":
        return _handle_diagnose(args, repo_root)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
