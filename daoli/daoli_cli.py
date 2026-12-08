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
from fractions import Fraction
import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType
from typing import Any, Sequence

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
RUNTIME_DIR: Path = REPO_ROOT / "daoli"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from .cli import add_prc_commands, main as guarded_cli_main, run_prc_command  # noqa: E402
from .semantic_compiler.cli import (  # noqa: E402
    add_zh_compiler_commands,
    run_zh_compiler_command,
)
from .colearning_audit import (  # noqa: E402
    COLEARNING_PRESETS,
    CoLearningAuditReport,
    collect_colearning_lean_anchors,
    evaluate_colearning_spec,
    format_colearning_report_text,
    get_colearning_preset,
    is_colearning_spec,
    load_lab_summary,
    render_colearning_guide_zh,
)
from .diagnostics import (  # noqa: E402
    DiagnosticReport,
    auto_observe,
    collect_report_lean_anchors,
    evaluate_pipeline_spec,
)
from .alignment_bus import (  # noqa: E402
    TRACE_SCHEMA_VERSION,
    format_trace_text,
    normalize_trace_envelope,
    sanitize_no_floats,
    verify_trace_via_wasm,
    verify_via_wasm,
)
from .object_lineage import (  # noqa: E402
    WasmUnavailableError,
    build_trace_from_spec,
    trace_from_yu_prose,
)
from .full_picture_audit import audit_nexus_full  # noqa: E402
from .nexus_online import run_online_stream_monitor  # noqa: E402

try:  # optional sibling hook for verify_dcert_cmd if present
    from . import verify_dcert_cmd as _verify_dcert_mod
except ImportError:
    _verify_dcert_mod = None
from .examples import builtin_example_specs, run_builtin_example  # noqa: E402
from .structural_cases import (  # noqa: E402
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

from .unified_compiler import run_unified_cli  # noqa: E402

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


def _format_colearning_item(
    rep: CoLearningAuditReport,
    *,
    verify_lean: bool,
    repo_root: Path,
    anchor_index: dict[str, Any] | None = None,
    source_cache: dict[str, str] | None = None,
) -> tuple[dict[str, Any], str, bool, dict[str, Any] | None]:
    ver: dict[str, Any] | None = None
    missing = False
    if verify_lean:
        anchors = collect_colearning_lean_anchors(rep)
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
    text = format_colearning_report_text(rep, anchor_verification=ver)
    return data, text, missing, ver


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
    wisdom_ir_store = repo_root / "theories" / "becoming" / "results" / "wisdom" / "ir.json"
    wisdom_ir_data = repo_root / "theories" / "becoming" / "results" / "data" / "wisdom-ir.json"
    rosetta_path = repo_root / "tools" / "research" / "daoli_rosetta.py"

    explicit_data = any(tok == "--data" or tok.startswith("--data=") for tok in rest)
    if wisdom_ir_path.is_file() and (wisdom_ir_store.is_file() or wisdom_ir_data.is_file() or explicit_data):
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


def _run_contract(rest: list[str], repo_root: Path) -> int:
    fcc_dir = repo_root / "experiments" / "formal-chinese-contract"
    cli_path = fcc_dir / "lang" / "cli.py"
    if not cli_path.is_file():
        print(f"Formal Chinese CLI not found at {cli_path}.", file=sys.stderr)
        return 2
    fcc_str = str(fcc_dir)
    if fcc_str not in sys.path:
        sys.path.insert(0, fcc_str)
    from lang.cli import main as contract_cli_main

    rc = contract_cli_main(rest)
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
        elif is_colearning_spec(data):
            colearn_rep = evaluate_colearning_spec(data)
            payload, text, missing, _ = _format_colearning_item(
                colearn_rep,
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
    if verdict == "OBSTRUCTED":
        return 3
    if payload.get("completeness") == "INCOMPLETE" or bool(payload.get("unchecked_sections")):
        return 4
    return 0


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


def _all_colearning_preset_reports() -> list[CoLearningAuditReport]:
    return [evaluate_colearning_spec(get_colearning_preset(pid)) for pid in COLEARNING_PRESETS]


def _verify_colearning_reports_anchors(
    reports: Sequence[CoLearningAuditReport],
    repo_root: Path,
) -> dict[str, Any]:
    anchors: list[str] = []
    for rep in reports:
        anchors.extend(collect_colearning_lean_anchors(rep))
    unique = list(dict.fromkeys(anchors))
    return verify_lean_anchors_detailed(unique, repo_root=repo_root)


def _write_or_print(text: str, out_path: str | None) -> int:
    normalized = text.rstrip("\n") + "\n"
    if out_path:
        dest = Path(out_path)
        try:
            encoded = normalized.encode("utf-8")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(encoded)
        except (OSError, UnicodeEncodeError) as exc:
            payload = {
                "verdict": "INVALID_INPUT",
                "exit_code": 2,
                "reason": f"Failed to write output file {dest}: {exc}",
            }
            print(json.dumps(payload, ensure_ascii=False), file=sys.stderr)
            return 2
    else:
        sys.stdout.write(normalized)
    return 0


def _handle_colearning(args: argparse.Namespace, repo_root: Path) -> int:
    subcmd = args.colearn_cmd

    if subcmd == "list":
        items = [
            {
                "case_id": pid,
                "title": spec["title"],
                "title_zh": spec["title_zh"],
            }
            for pid, spec in COLEARNING_PRESETS.items()
        ]
        if args.as_json:
            print(json.dumps({"colearning_presets": items}, indent=2, ensure_ascii=False))
        else:
            print(f"Anti-alienation co-learning presets ({len(items)}):")
            for it in items:
                print(f"  {it['case_id']:32s} | {it['title_zh']}")
        return 0

    if subcmd == "dump-preset":
        pid = args.preset_id
        if pid not in COLEARNING_PRESETS:
            print(
                f"Unknown colearning preset {pid!r}. Available: {', '.join(COLEARNING_PRESETS)}",
                file=sys.stderr,
            )
            return 2
        print(json.dumps(get_colearning_preset(pid), indent=2, ensure_ascii=False))
        return 0

    if subcmd == "diagnose":
        target = args.target
        anchor_index = load_verified_anchor_index(repo_root) if args.verify_lean else None
        source_cache: dict[str, str] = {}
        if target == "all":
            dicts: list[dict[str, Any]] = []
            texts: list[str] = []
            any_missing = False
            for rep in _all_colearning_preset_reports():
                d, t, miss, _ = _format_colearning_item(
                    rep,
                    verify_lean=args.verify_lean,
                    repo_root=repo_root,
                    anchor_index=anchor_index,
                    source_cache=source_cache,
                )
                dicts.append(d)
                texts.append(t)
                if miss:
                    any_missing = True
            if args.as_json:
                print(json.dumps({"colearning_presets": dicts}, indent=2, ensure_ascii=False))
            else:
                print("\n\n".join(texts))
            return 1 if any_missing else 0

        if target in COLEARNING_PRESETS:
            rep = evaluate_colearning_spec(get_colearning_preset(target))
            d, t, miss, _ = _format_colearning_item(
                rep,
                verify_lean=args.verify_lean,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            if args.as_json:
                print(json.dumps(d, indent=2, ensure_ascii=False))
            else:
                print(t)
            return 1 if miss else 0

        print(
            f"Unknown colearning preset {target!r}. Use 'all' or one of: {', '.join(COLEARNING_PRESETS)}",
            file=sys.stderr,
        )
        return 2

    if subcmd == "check":
        path = Path(args.spec_path)
        try:
            data = load_exact_json_file(path)
            if not isinstance(data, dict):
                raise ValueError(f"Spec {path} must be a JSON object, got {type(data).__name__}")
            rep = evaluate_colearning_spec(data)
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            print(f"Co-learning spec check failed for {path}: {exc}", file=sys.stderr)
            return 2

        if args.guide and args.as_json:
            print("Cannot combine --guide and --json on colearning check.", file=sys.stderr)
            return 2

        if args.guide:
            presets = _all_colearning_preset_reports()
            ver = _verify_colearning_reports_anchors([rep, *presets], repo_root) if args.verify_lean else None
            missing = bool(ver and ver["missing"])
            guide_md = render_colearning_guide_zh(
                presets,
                target_report=rep,
                anchor_verification=ver,
                lab_summary=load_lab_summary(repo_root),
            )
            if _write_or_print(guide_md, args.out) != 0:
                return 2
            if missing:
                return 1
            return 3 if rep.overall_structural_status == "OBSTRUCTED" else 0

        payload, text, missing, _ = _format_colearning_item(
            rep,
            verify_lean=args.verify_lean,
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(payload, indent=2, ensure_ascii=False))
        else:
            print(text)
        if missing:
            return 1
        return 3 if rep.overall_structural_status == "OBSTRUCTED" else 0

    if subcmd == "guide":
        target_rep: CoLearningAuditReport | None = None
        if args.spec:
            spec_path = Path(args.spec)
            try:
                data = load_exact_json_file(spec_path)
                if not isinstance(data, dict):
                    raise ValueError(f"Spec {spec_path} must be a JSON object")
                target_rep = evaluate_colearning_spec(data)
            except (OSError, json.JSONDecodeError, ValueError) as exc:
                print(f"Failed to load --spec {spec_path}: {exc}", file=sys.stderr)
                return 2

        presets = _all_colearning_preset_reports()
        all_reps = [target_rep, *presets] if target_rep is not None else presets
        ver = _verify_colearning_reports_anchors(all_reps, repo_root) if args.verify_lean else None
        missing = bool(ver and ver["missing"])
        guide_md = render_colearning_guide_zh(
            presets,
            target_report=target_rep,
            anchor_verification=ver,
            lab_summary=load_lab_summary(repo_root),
        )
        if _write_or_print(guide_md, args.out) != 0:
            return 2
        return 1 if missing else 0

    return 2


def _handle_guard(args: argparse.Namespace, repo_root: Path) -> int:
    path = Path(args.spec_path)
    try:
        data = load_exact_json_file(path)
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        print(f"Failed to load spec {path}: {exc}", file=sys.stderr)
        return 2

    if not isinstance(data, dict):
        print(f"Spec {path} must be a JSON object, got {type(data).__name__}", file=sys.stderr)
        return 2

    if data.get("schema") == TRACE_SCHEMA_VERSION:
        try:
            payload = normalize_trace_envelope(data)
            wasm_receipt: dict[str, Any] | None = None
            if args.verify_wasm:
                wasm_receipt = verify_trace_via_wasm(payload, repo_root=repo_root)
                payload["wasm_verification"] = sanitize_no_floats(wasm_receipt, "wasm_verification")
        except (KeyError, TypeError, ValueError) as exc:
            print(f"Trace guard failed for {path}: {exc}", file=sys.stderr)
            return 2

        if args.as_json:
            print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(format_trace_text(payload))
            if wasm_receipt is not None:
                op14_st = (wasm_receipt.get("op14_oracle") or {}).get("status", "UNKNOWN")
                print(
                    f"WASM Verification (wasm_available={wasm_receipt.get('wasm_available')}): "
                    f"op14_oracle={op14_st}"
                )
        return 3 if payload["verdict"] in ("OBSTRUCTED", "REFUTED") else 0

    try:
        envelope = auto_observe(data)
        payload = envelope.to_dict()
        wasm_receipt = None
        if args.verify_wasm:
            wasm_receipt = verify_via_wasm(envelope, repo_root=repo_root)
            payload["wasm_verification"] = sanitize_no_floats(wasm_receipt, "wasm_verification")
    except (KeyError, TypeError, ValueError) as exc:
        print(f"Alignment signal bus guard failed for {path}: {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(envelope.format_text())
        if wasm_receipt is not None:
            op14_st = (wasm_receipt.get("op14_oracle") or {}).get("status", "UNKNOWN")
            print(
                f"WASM Verification (wasm_available={wasm_receipt.get('wasm_available')}): "
                f"op14_oracle={op14_st}"
            )
    return 3 if envelope.verdict in ("OBSTRUCTED", "REFUTED") else 0


def _handle_trace(args: argparse.Namespace, repo_root: Path) -> int:
    has_path = args.spec_path is not None
    has_yu = args.yu is not None
    if has_path == has_yu:
        print(
            "trace requires exactly one of <spec_or_trace.json> or --yu <chinese_text>",
            file=sys.stderr,
        )
        return 2

    try:
        if has_yu:
            env = trace_from_yu_prose(
                args.yu,
                verify_op14_wasm=bool(args.verify_wasm),
                repo_root=repo_root,
            )
            payload = env.to_dict()
        else:
            path = Path(args.spec_path)
            data = load_exact_json_file(path)
            if not isinstance(data, dict):
                print(
                    f"Trace spec {path} must be a JSON object, got {type(data).__name__}",
                    file=sys.stderr,
                )
                return 2
            if data.get("schema") == TRACE_SCHEMA_VERSION:
                payload = normalize_trace_envelope(data)
            else:
                payload = build_trace_from_spec(
                    data,
                    verify_wasm=bool(args.verify_wasm),
                    repo_root=repo_root,
                ).to_dict()

        wasm_receipt: dict[str, Any] | None = None
        if args.verify_wasm:
            wasm_receipt = verify_trace_via_wasm(payload, repo_root=repo_root)
            payload["wasm_verification"] = sanitize_no_floats(wasm_receipt, "wasm_verification")
    except (
        OSError,
        json.JSONDecodeError,
        WasmUnavailableError,
        KeyError,
        TypeError,
        ValueError,
    ) as exc:
        print(f"Trace failed: {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(format_trace_text(payload))
        if wasm_receipt is not None:
            op14_st = (wasm_receipt.get("op14_oracle") or {}).get("status", "UNKNOWN")
            print(
                f"WASM Verification (wasm_available={wasm_receipt.get('wasm_available')}): "
                f"op14_oracle={op14_st}"
            )
    return 3 if payload["verdict"] in ("OBSTRUCTED", "REFUTED") else 0


def _inject_outcomes_defaults(spec: dict[str, Any], parent: dict[str, Any]) -> dict[str, Any]:
    out = dict(spec)
    if "floor" not in out and "cone_floor" not in out and "irreversible_gate" not in out:
        if "irreversible_gate" in parent:
            out["irreversible_gate"] = parent["irreversible_gate"]
    if (
        "worst_fiber_burden" not in out
        and "max_fiber_burden" not in out
        and "fiber_burdens" not in out
        and "irreversible_gate" in parent
        and "activation_gate" in parent
    ):
        floor_v = parent["irreversible_gate"]
        act_v = parent["activation_gate"]
        if isinstance(floor_v, (int, float, Fraction)) and isinstance(act_v, (int, float, Fraction)):
            wfb = act_v - floor_v
            if wfb >= 0:
                out["worst_fiber_burden"] = wfb
    return out


def _summarize_nexus_batch(items: list[dict[str, Any]]) -> dict[str, Any]:
    any_obs = any(r["verdict"] == "OBSTRUCTED" for r in items)
    any_pass = any(r["verdict"] == "PASS_IN_FINITE_WINDOW" for r in items)
    return {
        "verdict": "OBSTRUCTED" if any_obs else ("PASS_IN_FINITE_WINDOW" if any_pass else "UNOBSERVED_FIELDS"),
        "total_cases": len(items),
        "obstructed_count": sum(1 for r in items if r["verdict"] == "OBSTRUCTED"),
        "cases": items,
        "orientation_status": items[0]["orientation_status"] if items else "DYNAMICS_GUARDED_ORIENTATION_OPEN",
        "eternal_certification": items[0]["eternal_certification"] if items else "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "certifies_good_sheng": False,
    }


def _format_nexus_text(payload: dict[str, Any]) -> str:
    if "cases" in payload:
        lines = [
            f"Nexus Audit Batch: verdict={payload['verdict']} ({payload['obstructed_count']}/{payload['total_cases']} obstructed)",
            f"Orientation: {payload['orientation_status']} | Certification: {payload['eternal_certification']}",
        ]
        for case in payload["cases"]:
            cone = case["two_wall_cone"]
            bip = case["bipolar_balance"]
            lines.append(
                f"  - {case.get('regime')}: verdict={case['verdict']}, cone={cone['cone_status']}, "
                f"headroom={cone['cone_headroom_exact']}, bipolar={bip['bipolar_status']}, "
                f"seams={case['seams']['flagged_seams']}"
            )
        return "\n".join(lines)
    cone = payload["two_wall_cone"]
    bip = payload["bipolar_balance"]
    return "\n".join([
        f"Nexus Audit ({payload.get('regime') or 'spec'}): verdict={payload['verdict']}",
        f"  two_wall_cone: {cone['cone_status']} (headroom={cone['cone_headroom_exact']}, left={cone['left_wall_breached']}, right={cone['right_wall_breached']})",
        f"  bipolar_balance: {bip['bipolar_status']}",
        f"  seams: {payload['seams']['overall_seam_status']} (flagged={payload['seams']['flagged_seams']})",
        f"  firewalls: orientation={payload['orientation_status']} | cert={payload['eternal_certification']}",
    ])


def _handle_nexus(args: argparse.Namespace, repo_root: Path) -> int:
    subcmd = args.nexus_cmd
    if subcmd == "check":
        path = Path(args.spec_path)
        try:
            data = load_exact_json_file(path)
            if not isinstance(data, dict):
                raise ValueError(f"Spec {path} must be a JSON object, got {type(data).__name__}")
            if isinstance(data.get("outcomes"), dict):
                items: list[dict[str, Any]] = []
                for name, item in sorted(data["outcomes"].items()):
                    if not isinstance(item, dict):
                        raise ValueError(f"Outcome {name!r} must be a JSON object")
                    enriched = _inject_outcomes_defaults(item, data)
                    enriched.setdefault("regime", name)
                    items.append(audit_nexus_full(enriched))
                payload = _summarize_nexus_batch(items)
            elif isinstance(data.get("cases"), list):
                items = []
                for idx, item in enumerate(data["cases"]):
                    if not isinstance(item, dict):
                        raise ValueError(f"Case[{idx}] must be a JSON object")
                    enriched = dict(item)
                    enriched.setdefault("regime", f"case_{idx}")
                    items.append(audit_nexus_full(enriched))
                payload = _summarize_nexus_batch(items)
            else:
                payload = audit_nexus_full(data)
        except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
            print(f"Nexus check failed for {path}: {exc}", file=sys.stderr)
            return 2

        if args.as_json:
            print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(_format_nexus_text(payload))
        return 3 if payload["verdict"] == "OBSTRUCTED" else 0

    if subcmd == "audit-real":
        script_path = repo_root / "experiments" / "structural-recurrence-boundary-trial" / "real_nexus_audit.py"
        if not script_path.is_file():
            print(f"Missing empirical auditor script: {script_path}", file=sys.stderr)
            return 2
        try:
            mod = _load_script_module("_daoli_cli_real_nexus_audit", script_path)
            report = mod.run_real_nexus_audit(repo_root)
            if args.write:
                out_dir = script_path.parent
                (out_dir / "REAL-NEXUS-AUDIT.json").write_text(
                    json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
                    encoding="utf-8",
                )
                (out_dir / "REAL-NEXUS-AUDIT.md").write_text(
                    mod.format_real_nexus_report_md(report),
                    encoding="utf-8",
                )
        except (OSError, ImportError, json.JSONDecodeError, KeyError, TypeError, ValueError) as exc:
            print(f"Nexus real-system audit failed: {exc}", file=sys.stderr)
            return 2

        if args.as_json:
            print(json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(mod.format_real_nexus_text(report))
        return 0

    if subcmd == "monitor":
        path = Path(args.stream_path)
        try:
            raw_text = path.read_text(encoding="utf-8")
            stripped = raw_text.lstrip()
            if stripped.startswith("["):
                loaded = json.loads(raw_text, parse_float=Fraction)
                if not isinstance(loaded, list):
                    raise ValueError(f"Stream {path} JSON array expected")
                events = loaded
            else:
                events = []
                for idx, line in enumerate(raw_text.splitlines(), 1):
                    s = line.strip()
                    if not s:
                        continue
                    item = json.loads(s, parse_float=Fraction)
                    if not isinstance(item, dict):
                        raise ValueError(f"Line {idx} in {path} must be a JSON object")
                    events.append(item)
            if not events:
                raise ValueError(f"No event frames found in {path}")
            report = run_online_stream_monitor(
                events,
                warning_slack=args.warning_slack,
                lead_time_steps=args.lead_time,
            )
        except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
            print(f"Nexus monitor failed for {path}: {exc}", file=sys.stderr)
            return 2

        if args.as_json:
            print(json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(
                f"Nexus Monitor ({path.name}): status={report['overall_status']}, "
                f"steps={report['total_steps']}, warnings={report['warning_count']}, "
                f"breaches={report['breach_count']}, first_warn={report['first_warning_step']}, "
                f"first_breach={report['first_breach_step']}"
            )
        return 3 if report["breach_count"] > 0 else 0

    if subcmd == "intervene":
        script_path = repo_root / "experiments" / "structural-recurrence-boundary-trial" / "online_nexus_trial.py"
        if not script_path.is_file():
            print(f"Missing online intervention trial script: {script_path}", file=sys.stderr)
            return 2
        try:
            mod = _load_script_module("_daoli_cli_online_nexus_trial", script_path)
            report = mod.run_online_nexus_trial(repo_root)
            if args.write:
                out_dir = script_path.parent
                (out_dir / "ONLINE-NEXUS-TRIAL.json").write_text(
                    json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
                    encoding="utf-8",
                )
                (out_dir / "ONLINE-NEXUS-TRIAL.md").write_text(
                    mod.format_online_nexus_md(report),
                    encoding="utf-8",
                )
        except (OSError, ImportError, json.JSONDecodeError, KeyError, TypeError, ValueError) as exc:
            print(f"Nexus online intervention trial failed: {exc}", file=sys.stderr)
            return 2

        if args.as_json:
            print(json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(mod.format_online_nexus_text(report))
        return 0

    return 2


def _handle_colanguage(args: argparse.Namespace) -> int:
    from .colanguage_runtime import (
        CoLanguageGuard,
        build_colanguage_demo_payload,
        monitor_colanguage_stream,
    )

    subcmd = args.colang_cmd
    if subcmd == "demo":
        payload = build_colanguage_demo_payload()
        if args.as_json:
            print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(f"CoLanguage Demo ({payload['schema']}):")
            for name, rep in payload["scenarios"].items():
                print(
                    f"  - {name}: status={rep['overall_status']}, splits={rep['split_count']}, "
                    f"lexemes={rep['lexeme_count']}, open_locus={rep['open_locus_count']}, "
                    f"alarm={rep['ville_alarm']}, cert={rep['eternal_certification']}"
                )
        return 0

    if subcmd == "step":
        try:
            ev = json.loads(args.event_json, parse_float=Fraction)
            if not isinstance(ev, dict):
                raise ValueError("event JSON must be an object")
            guard = CoLanguageGuard(
                agreement_threshold=args.agreement_threshold,
                residual_threshold=args.residual_threshold,
                max_lexemes=args.max_lexemes,
                school=getattr(args, "school", None),
            )
            step_res = guard.step(ev)
            summ = guard.summary()
        except (json.JSONDecodeError, TypeError, ValueError) as exc:
            print(f"CoLanguage step failed: {exc}", file=sys.stderr)
            return 2
        payload = {"step_result": step_res, "summary": summ}
        if args.as_json:
            print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(
                f"CoLanguage Step: action={step_res['action']}, lexeme={step_res['minted_lexeme'] or step_res['lexeme']}, "
                f"open_locus={step_res['open_locus_active']}, walls={step_res['walls']}, cert={summ['eternal_certification']}"
            )
        return (
            3
            if (
                step_res["walls"]
                or step_res["collusion_risk"]
                or step_res.get("unabsorbed_agree_residual")
                or summ["ville_alarm"]
            )
            else 0
        )

    if subcmd == "monitor":
        path = Path(args.stream_path)
        try:
            raw_text = path.read_text(encoding="utf-8")
            stripped = raw_text.lstrip()
            if stripped.startswith("["):
                loaded = json.loads(raw_text, parse_float=Fraction)
                if not isinstance(loaded, list):
                    raise ValueError(f"Stream {path} JSON array expected")
                events = loaded
            else:
                events = []
                for idx, line in enumerate(raw_text.splitlines(), 1):
                    s = line.strip()
                    if not s:
                        continue
                    item = json.loads(s, parse_float=Fraction)
                    if not isinstance(item, dict):
                        raise ValueError(f"Line {idx} in {path} must be a JSON object")
                    events.append(item)
            if not events:
                raise ValueError(f"No event frames found in {path}")
            report = monitor_colanguage_stream(
                events,
                agreement_threshold=args.agreement_threshold,
                residual_threshold=args.residual_threshold,
                max_lexemes=args.max_lexemes,
                school=getattr(args, "school", None),
            )
        except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
            print(f"CoLanguage monitor failed for {path}: {exc}", file=sys.stderr)
            return 2

        if args.as_json:
            print(json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(
                f"CoLanguage Monitor ({path.name}): status={report['overall_status']}, "
                f"steps={report['total_steps']}, splits={report['split_count']}, "
                f"lexemes={report['lexeme_count']}, alarm={report['ville_alarm']}, "
                f"cert={report['eternal_certification']}"
            )
        return 3 if report["overall_status"] == "OBSTRUCTED_OR_ALARM" else 0

    return 2


def _register_optional_verify_dcert(sub: argparse._SubParsersAction) -> None:
    if _verify_dcert_mod is None:
        return
    reg = (
        getattr(_verify_dcert_mod, "register_verify_dcert_subcommand", None)
        or getattr(_verify_dcert_mod, "add_verify_dcert_commands", None)
        or getattr(_verify_dcert_mod, "add_verify_dcert_command", None)
    )
    if callable(reg):
        reg(sub)


_CANONICAL_COMMANDS: tuple[str, ...] = (
    "check",
    "diagnose",
    "run",
    "guard",
    "trace",
    "prove",
    "wen",
    "wasm-exec",
    "smt",
    "verify-dcert",
    "colearning",
    "nexus",
    "colanguage",
    "lsp",
    "ir",
)
_AUDIT_COMMANDS: tuple[str, ...] = (
    "audit-demo",
    "audit-trajectory",
    "audit-real",
    "audit-llm",
)
_LEGACY_INTERNAL_COMMANDS: tuple[str, ...] = (
    "refute",
    "monitor",
    "compile",
    "parse",
    "roundtrip",
    "zh-compile",
    "zh-judge",
    "zh-verify-transition",
    "zh-target-b",
    "unify",
    "contract",
)


class _GroupedSubcommandsFormatter(argparse.RawDescriptionHelpFormatter):
    """Render top-level subcommands grouped into canonical, audit, and legacy/internal sections."""

    def _format_subaction_lines(self, subaction: argparse.Action) -> str:
        help_position = min(self._action_max_length + 2, self._max_help_position)
        help_width = max(self._width - help_position, 11)
        indent_first = max(help_position - len(subaction.dest) - 2, 1)
        lines: list[str] = [f"    {subaction.dest}{' ' * indent_first}"]
        if subaction.help:
            help_text = self._expand_help(subaction)
            help_lines = self._split_lines(help_text, help_width)
            if len(subaction.dest) + 4 >= help_position:
                lines.append(f"\n{' ' * (help_position + 2)}{help_lines[0]}\n")
            else:
                lines[0] = f"    {subaction.dest}{' ' * (help_position - len(subaction.dest) - 2)}{help_lines[0]}\n"
            for line in help_lines[1:]:
                lines.append(f"{' ' * (help_position + 2)}{line}\n")
        else:
            lines[0] += "\n"
        return "".join(lines)

    def _format_action(self, action: argparse.Action) -> str:
        if not isinstance(action, argparse._SubParsersAction):
            return super()._format_action(action)
        by_name = {sa.dest: sa for sa in action._get_subactions()}
        grouped_names = set(_CANONICAL_COMMANDS) | set(_AUDIT_COMMANDS) | set(_LEGACY_INTERNAL_COMMANDS)
        extra_names = [name for name in by_name if name not in grouped_names]
        groups: list[tuple[str, tuple[str, ...]]] = [
            ("Canonical commands", _CANONICAL_COMMANDS),
            ("Empirical & trajectory audits", _AUDIT_COMMANDS),
            ("Legacy / internal commands", _LEGACY_INTERNAL_COMMANDS),
        ]
        if extra_names:
            groups.append(("Other commands", tuple(extra_names)))
        out: list[str] = []
        for title, names in groups:
            present = [by_name[n] for n in names if n in by_name]
            if not present:
                continue
            out.append(f"  {title}:\n")
            for subaction in present:
                out.append(self._format_subaction_lines(subaction))
        return "".join(out)


def _handle_builtin_run(
    args: argparse.Namespace,
    repo_root: Path,
    specs: dict[str, Any],
) -> int:
    target = args.target
    verify_lean = bool(getattr(args, "verify_lean", False))
    as_json = bool(getattr(args, "json", False))
    if target == "all":
        anchor_index = load_verified_anchor_index(repo_root) if verify_lean else None
        source_cache: dict[str, str] = {}
        dicts: list[dict[str, Any]] = []
        texts: list[str] = []
        any_missing = False
        for name in sorted(specs):
            rep = run_builtin_example(name)
            d, t, miss = _format_pipeline_item(
                rep,
                verify_lean=verify_lean,
                repo_root=repo_root,
                anchor_index=anchor_index,
                source_cache=source_cache,
            )
            dicts.append(d)
            texts.append(t)
            if miss:
                any_missing = True
        if as_json:
            print(json.dumps(dicts, indent=2, ensure_ascii=False))
        else:
            print("\n\n".join(texts))
        return 1 if any_missing else 0

    if target in specs:
        rep = run_builtin_example(target)
        d, t, miss = _format_pipeline_item(
            rep,
            verify_lean=verify_lean,
            repo_root=repo_root,
        )
        if as_json:
            print(json.dumps(d, indent=2, ensure_ascii=False))
        else:
            print(t)
    return 1 if miss else 0

    print(f"Unknown example or missing file {target!r}", file=sys.stderr)
    return 2


def _handle_wen_refine(args: argparse.Namespace, repo_root: Path) -> int:
    from .semantic_compiler.ideal_wen_bridge import (
        DualKernelVerifier,
        OpenWenWorkbench,
        parse_probe_spec,
    )

    text = str(args.text or "").strip()
    if not text and getattr(args, "interactive", False):
        print("输入文言/中文短句 (如: 抓则稳):", file=sys.stderr)
        text = sys.stdin.readline().strip()
    if not text:
        print("wen-refine requires --text <text> (or --interactive stdin)", file=sys.stderr)
        return 2

    sit_vars: dict[str, list[str]] = {}
    for item in getattr(args, "situation", ()) or ():
        if "=" not in item:
            print(f"Invalid --situation {item!r}; expected KEY=VAL1,VAL2", file=sys.stderr)
            return 2
        k, vs = item.split("=", 1)
        sit_vars[k.strip()] = [v.strip() for v in vs.split(",") if v.strip()]

    guitu_stubs: list[tuple[str, str]] = []
    for g in getattr(args, "guitu", ()) or ():
        if ":" in g:
            sym, desc = g.split(":", 1)
        else:
            sym, desc = g, "External domain stub outside Wall 3"
        guitu_stubs.append((sym.strip(), desc.strip()))

    probes = [parse_probe_spec(p) for p in (getattr(args, "probe", ()) or ())]
    verifier = None
    verify = bool(getattr(args, "verify", False))
    max_alloc = getattr(args, "max_alloc_bytes", None)
    if verify:
        verifier = DualKernelVerifier(repo_root=repo_root)
    try:
        wb = OpenWenWorkbench(
            text,
            situation_vars=sit_vars or None,
            initial_probes=probes,
            guitu_stubs=guitu_stubs,
            verifier=verifier,
        )
        if getattr(args, "interactive", False):
            analysis = wb.build_analysis(verify=False)
            while analysis.partition.needs_guidance and not analysis.fw2_blocked:
                missing = [i.slot_or_token for i in analysis.partition.needs_guidance]
                print(f"[缺] 需要探明: {missing}；请输入 slot=val (空行跳过):", file=sys.stderr)
                line = sys.stdin.readline()
                if not line or not line.strip():
                    break
                wb.apply_probes([parse_probe_spec(line.strip())])
                analysis = wb.build_analysis(verify=False)
        res = wb.build_analysis(verify=verify, max_alloc_bytes=max_alloc)
    finally:
        if verifier is not None:
            verifier.close()

    payload = res.to_dict()
    if bool(getattr(args, "as_json", False)):
        print(json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(f"raw: {res.raw_text}")
        print(f"normalized: {res.normalized_text}")
        print(f"定(preserved): {[i.slot_or_token for i in res.partition.preserved]}")
        print(f"略(safely_omitted): {[i.slot_or_token for i in res.partition.safely_omitted]}")
        print(f"缺(needs_guidance): {[i.slot_or_token for i in res.partition.needs_guidance]}")
        if res.idiom_drift_hits:
            print(f"idiom_drift: {list(res.idiom_drift_hits)}")
        if res.unmapped_yet_hits:
            print(f"unmapped_yet: {list(res.unmapped_yet_hits)}")
        if res.fw2_blocked:
            print(f"FW2(独⊭): {list(res.fw2_hits)} -> lean_anchors=[]")
        if res.strict_wen_source:
            print("--- strict .wen ---")
            print(res.strict_wen_source)
        if res.dual_kernel_receipt is not None:
            r = res.dual_kernel_receipt
            print(
                f"dual-kernel: ok={r.ok} stratum={r.stratum} origin={r.goal_origin} "
                f"op={r.budget_op_used} thms={r.lean4_theorem_count} cert={r.certification}"
            )
    return 1 if res.fw2_blocked else 0


def _handle_guitu(args: argparse.Namespace, repo_root: Path) -> int:
    from .guitu_registry import inspect_guitu_entry, validate_guitu_registry

    as_json = bool(getattr(args, "as_json", False))
    inspect_id = getattr(args, "inspect_id", None)
    if inspect_id:
        try:
            entry = inspect_guitu_entry(inspect_id)
        except KeyError as exc:
            print(str(exc), file=sys.stderr)
            return 2
        if as_json:
            print(json.dumps(entry, indent=2, ensure_ascii=False, allow_nan=False))
        else:
            print(json.dumps(entry, indent=2, ensure_ascii=False, allow_nan=False))
        return 0

    with_wasm = bool(getattr(args, "with_wasm", False))
    rep = validate_guitu_registry(repo_root=repo_root, with_wasm=with_wasm)
    if as_json:
        print(json.dumps(rep, indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(
            f"PASS guitu registry: {rep['entry_count']}/6 domains validated "
            f"(with_wasm={rep['with_wasm']}, cert={rep['overall_certification']})"
        )
        for item in rep["entries"]:
            print(
                f"  - {item['id']} [{item['symbol']}] -> {item['lean_file']} "
                f"({len(item['lean_theorems'])} thms; cm={item['countermodel']['id']} falsified={item['countermodel']['falsified']})"
            )
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="daoli",
        formatter_class=_GroupedSubcommandsFormatter,
        description=(
            "Unified 道理 / Wisdom CLI: exact-rational structural case & alignment proposal "
            "checker, anytime-valid Ville trajectory auditor, and Rosetta/Wisdom IR verifier."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True, metavar="<command>")

    p_check = sub.add_parser(
        "check",
        help="Auto-dispatch and check a pipeline, alignment proposal, or structural_case JSON spec.",
        description=(
            "Exit codes: 0 complete top-level verdict not OBSTRUCTED, 3 OBSTRUCTED, "
            "4 INCOMPLETE (required proposal sections omitted), "
            "1 a Lean anchor missing from passed receipts, 2 bad input."
        ),
    )
    p_check.add_argument("spec_path", help="Path to JSON specification file.")
    p_check.add_argument("--verify-lean", action="store_true", help="Verify Lean anchors against passed receipts.")
    p_check.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_guard = sub.add_parser(
        "guard",
        help="Evaluate any spec JSON via the 6-module alignment signal bus into a daoli-obs-v1 envelope.",
        description=(
            "Exit codes: 0 verdict PASS_IN_FINITE_WINDOW or UNDECIDED, "
            "3 verdict OBSTRUCTED or REFUTED, 2 invalid input or Firewall 2 violation."
        ),
    )
    p_guard.add_argument("spec_path", help="Path to JSON specification file.")
    p_guard.add_argument(
        "--verify-wasm",
        action="store_true",
        help="Verify envelope via daoli-core Op 3/4, daoli-smt Op 1, and daoli-cgg Op 14 over daoli.wasm_client.",
    )
    p_guard.add_argument("--json", action="store_true", dest="as_json", help="Emit daoli-obs-v1 JSON output.")

    p_trace = sub.add_parser(
        "trace",
        help="Run or verify an ObservableObject/StepLedger (daoli-trace-v1) trajectory from JSON or --yu prose.",
        description=(
            "Exit codes: 0 verdict PASS_IN_FINITE_WINDOW or UNDECIDED, "
            "3 verdict OBSTRUCTED or REFUTED, 2 invalid input, Firewall 2 violation, or missing WASM."
        ),
    )
    p_trace.add_argument(
        "spec_path",
        nargs="?",
        default=None,
        help="Path to daoli-trace-v1 JSON or programmatic trace spec JSON.",
    )
    p_trace.add_argument(
        "--yu",
        default=None,
        help="Natural Chinese unfolding prose compiled via daoli-cgg Op 15 into daoli-trace-v1.",
    )
    p_trace.add_argument(
        "--verify-wasm",
        action="store_true",
        help="Verify multi-step Op 14 bundle via daoli-cgg WASM.",
    )
    p_trace.add_argument("--json", action="store_true", dest="as_json", help="Emit daoli-trace-v1 JSON output.")

    _register_optional_verify_dcert(sub)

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

    p_col = sub.add_parser(
        "colearning",
        help="Anti-alienation Human-AI co-learning runtime diagnostics and dynamic 5-minute Chinese SA guide.",
    )
    col_sub = p_col.add_subparsers(dest="colearn_cmd", required=True)

    p_col_list = col_sub.add_parser("list", help="List built-in co-learning workflow presets.")
    p_col_list.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_col_dump = col_sub.add_parser("dump-preset", help="Print a preset JSON spec to stdout as an editable template.")
    p_col_dump.add_argument("preset_id", help="Preset ID from `colearning list`.")

    p_col_diag = col_sub.add_parser("diagnose", help="Audit built-in co-learning presets ('all' or preset ID).")
    p_col_diag.add_argument("target", nargs="?", default="all", help="Preset ID or 'all' (default: all).")
    p_col_diag.add_argument("--verify-lean", action="store_true", help="Verify Lean anchors against passed receipts.")
    p_col_diag.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_col_chk = col_sub.add_parser("check", help="Audit a custom `colearning_audit` JSON workflow spec.")
    p_col_chk.add_argument("spec_path", help="Path to `colearning_audit` JSON file.")
    p_col_chk.add_argument("--verify-lean", action="store_true", help="Verify Lean anchors against passed receipts.")
    p_col_chk.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    p_col_chk.add_argument("--guide", action="store_true", help="Render tailored 5-minute Chinese SA guide for this spec.")
    p_col_chk.add_argument("--out", help="Write output guide Markdown to path instead of stdout (with --guide).")

    p_col_guide = col_sub.add_parser("guide", help="Generate the dynamic 5-minute Chinese SA & educator guide.")
    p_col_guide.add_argument("--spec", help="Optional custom `colearning_audit` JSON spec to foreground in the guide.")
    p_col_guide.add_argument("--verify-lean", action="store_true", help="Attach live SHA-256 Lean receipt table.")
    p_col_guide.add_argument("--out", help="Write generated Markdown to file path instead of stdout.")

    p_nexus = sub.add_parser(
        "nexus",
        help="Exact-rational NX2 two-wall cone + bipolar nexus + seam diagnostics and real-system audit.",
    )
    nexus_sub = p_nexus.add_subparsers(dest="nexus_cmd", required=True)

    p_nexus_chk = nexus_sub.add_parser(
        "check",
        help="Audit a JSON trajectory/cone spec (single dict, `outcomes` map, or `cases` list).",
        description="Exit codes: 0 PASS_IN_FINITE_WINDOW/UNOBSERVED_FIELDS, 3 OBSTRUCTED, 2 bad input.",
    )
    p_nexus_chk.add_argument("spec_path", help="Path to JSON trajectory/cone specification file.")
    p_nexus_chk.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_nexus_real = nexus_sub.add_parser(
        "audit-real",
        help="Run deterministic NX4 empirical audit across controlled + real LLM/repo artifacts.",
    )
    p_nexus_real.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    p_nexus_real.add_argument(
        "--write",
        action="store_true",
        help="Write REAL-NEXUS-AUDIT.json and REAL-NEXUS-AUDIT.md under experiments/structural-recurrence-boundary-trial/.",
    )

    p_nexus_mon = nexus_sub.add_parser(
        "monitor",
        help="Stream-audit a JSONL or JSON-array trajectory frame by frame with OnlineNexusMonitor.",
        description="Exit codes: 0 no wall breach observed, 3 wall/seam breach observed, 2 bad input.",
    )
    p_nexus_mon.add_argument("stream_path", help="Path to .jsonl or JSON array event stream.")
    p_nexus_mon.add_argument("--warning-slack", default="1", help="Exact rational headroom warning threshold (default: 1).")
    p_nexus_mon.add_argument("--lead-time", type=int, default=2, help="Projected horizon steps warning threshold (default: 2).")
    p_nexus_mon.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_nexus_int = nexus_sub.add_parser(
        "intervene",
        help="Run deterministic NX5 closed-loop online intervention trial across Commons & live-queue streams.",
    )
    p_nexus_int.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    p_nexus_int.add_argument(
        "--write",
        action="store_true",
        help="Write ONLINE-NEXUS-TRIAL.json and ONLINE-NEXUS-TRIAL.md under experiments/structural-recurrence-boundary-trial/.",
    )

    p_colang = sub.add_parser(
        "colanguage",
        help="Heterogeneous Co-Language Without Co-Blindness runtime guard & Living Wen OPEN_LOCUS bridge.",
    )
    colang_sub = p_colang.add_subparsers(dest="colang_cmd", required=True)

    p_colang_mon = colang_sub.add_parser(
        "monitor",
        help="Stream-audit a JSONL or JSON-array co-language interaction stream with CoLanguageGuard.",
    )
    p_colang_mon.add_argument("stream_path", help="Path to .jsonl or JSON array interaction stream.")
    p_colang_mon.add_argument("--agreement-threshold", default="4/5", help="Rolling agreement collusion threshold (default: 4/5).")
    p_colang_mon.add_argument("--residual-threshold", default="1/5", help="External residual threshold (default: 1/5).")
    p_colang_mon.add_argument("--max-lexemes", type=int, default=16, help="Lexeme anti-bloat cap (default: 16).")
    p_colang_mon.add_argument("--school", default=None, help="Optional Living Wen semantic compiler school.")
    p_colang_mon.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_colang_step = colang_sub.add_parser(
        "step",
        help="Evaluate a single JSON co-language interaction event.",
    )
    p_colang_step.add_argument("event_json", help="Inline JSON object describing one interaction step.")
    p_colang_step.add_argument("--agreement-threshold", default="4/5")
    p_colang_step.add_argument("--residual-threshold", default="1/5")
    p_colang_step.add_argument("--max-lexemes", type=int, default=16)
    p_colang_step.add_argument("--school", default=None)
    p_colang_step.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_colang_demo = colang_sub.add_parser(
        "demo",
        help="Run deterministic built-in co-language split, Living Wen OPEN_LOCUS, collusion & atrophy demo.",
    )
    p_colang_demo.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    add_prc_commands(sub, builtin_run=True)
    add_zh_compiler_commands(sub)

    # `zh-compile --verify-kernel`: the flag is read by `semantic_compiler.cli` as
    # `args.verify_kernel`; register it here only if that module has not already.
    p_zh_compile = sub.choices.get("zh-compile")
    if p_zh_compile is not None and "--verify-kernel" not in p_zh_compile._option_string_actions:
        p_zh_compile.add_argument(
            "--verify-kernel",
            action="store_true",
            dest="verify_kernel",
            help="Re-verify the compiled expression's CGG wire against the kernel reference.",
        )

    p_lsp = sub.add_parser(
        "lsp",
        help="Run the 道理 / 文 Chinese semantic language server (JSON-RPC 2.0 over LSP framing).",
    )
    p_lsp.add_argument(
        "--stdio",
        action="store_true",
        default=True,
        help="Serve over stdin/stdout (default and only transport).",
    )

    p_prove = sub.add_parser(
        "prove",
        help="Elaborate a 文/ASCII proof or M5.3 module graph via daoli-elab WASM and verify DCERT in daoli-kernel WASM.",
    )
    p_prove.add_argument("target", help="Path to .wen proof file, module directory, JSON envelope, or inline source.")
    p_prove.add_argument("--entry", help="Entry module name for multi-module prove.")
    p_prove.add_argument("--cache-file", type=Path, help="Path to JSON .dcert module cache to load.")
    p_prove.add_argument("--emit-cache", type=Path, help="Write verified module .dcert cache JSON to path.")
    p_prove.add_argument("--guitu", action="append", default=[], help="Optional guitu hook module/constraint flag.")
    p_prove.add_argument("--no-lean", action="store_true", help="Skip 0-axiom Lean 4 export from daoli-kernel.")
    p_prove.add_argument("--emit-lean", type=Path, help="Write exported 0-axiom Lean 4 proof to path.")
    p_prove.add_argument("--emit-dcert", type=Path, help="Write verified DCERT v1 binary bundle to path.")
    p_prove.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_smt = sub.add_parser(
        "smt",
        help="Run daoli-smt WASM (QF_LRA+Bool+EUF / unbounded PRC3) or CN/EN frontdoor hidden-premise exposer.",
    )
    p_smt.add_argument("target", help="Path to JSON query or inline CN/EN claim.")
    p_smt.add_argument("--mode", choices=("auto", "solve", "audit", "frontdoor"), default="auto")
    p_smt.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_wexec = sub.add_parser(
        "wasm-exec",
        help="Compile executable 文 via stage0 (Rust) or stage2 (self-hosted 文) to 0-import WASM and execute.",
    )
    p_wexec.add_argument("target", help="Path to executable .wen file or inline source string.")
    p_wexec.add_argument("--compiler", choices=("stage0", "stage2"), default="stage0")
    p_wexec.add_argument("--profile", choices=("mvp", "tail-call"), default="mvp")
    p_wexec.add_argument("--emit-wasm", type=Path, help="Write compiled 0-import .wasm binary to path.")
    p_wexec.add_argument("--no-run", action="store_true", help="Compile & validate 0 imports without executing.")
    p_wexec.add_argument("--op", type=int, default=0, help="Entry op code for 3-arg WASM entrypoints.")
    p_wexec.add_argument("--input-text", default="", help="UTF-8 runtime input bytes for 3-arg entrypoints.")
    p_wexec.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_wen = sub.add_parser(
        "wen",
        help="Run or project a Unified 文 1.0 multi-section module (Spec + Executable WASM + Dual-Referee Proof).",
    )
    p_wen.add_argument("target", help="Path to unified .wen file or inline source string.")
    p_wen.add_argument("--surface", choices=("wen", "zh", "ascii"), help="Project source to target surface instead of running.")
    p_wen.add_argument("--compiler", choices=("stage0", "stage2"), default="stage2")
    p_wen.add_argument("--profile", choices=("mvp", "tail-call"), default="mvp")
    p_wen.add_argument("--no-lean", action="store_true", help="Skip 0-axiom Lean 4 export on proof section.")
    p_wen.add_argument("--no-run", action="store_true", help="Compile executable WASM without running.")
    p_wen.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_refine = sub.add_parser(
        "wen-refine",
        help="Open Classical/Chinese -> (定|略|缺) -> 探 -> strict .wen interactive workbench.",
    )
    p_refine.add_argument("--text", default="", help="Arbitrary Chinese/classical input text.")
    p_refine.add_argument("--probe", action="append", default=[], help="探 probe answer (slot=val, idiom:词=val, unmapped:字=note).")
    p_refine.add_argument("--situation", action="append", default=[], help="Discrete domain dimension values (KEY=V1,V2).")
    p_refine.add_argument("--guitu", action="append", default=[], help="Attach 归图 stub (SYM:SUMMARY).")
    p_refine.add_argument("--verify", action="store_true", help="Run live Dual-Kernel verification & 0-ax Lean 4 export.")
    p_refine.add_argument("--max-alloc-bytes", type=int, default=None, help="Optional op5/op6 kernel budget cap (up to 128 MiB).")
    p_refine.add_argument("--interactive", action="store_true", help="Interactively prompt for unresolved 缺 slots.")
    p_refine.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_guitu = sub.add_parser(
        "guitu",
        help="Validate and inspect Wall-3-outside 归图 registry, Lean anchors, and countermodels.",
    )
    p_guitu.add_argument("--check", action="store_true", help="Validate all 6 Wall-3-outside 归图 domains and countermodels.")
    p_guitu.add_argument("--inspect", dest="inspect_id", default=None, help="Inspect one 归图 entry by ID or symbol.")
    p_guitu.add_argument("--with-wasm", action="store_true", help="Also compile each 归图 stub via Dual-Kernel WASM.")
    p_guitu.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    sub.add_parser("audit-trajectory", add_help=False, help="Delegate to guarded_alignment audit-trajectory.")
    sub.add_parser("audit-demo", add_help=False, help="Delegate to guarded_alignment audit-demo.")
    sub.add_parser("audit-real", add_help=False, help="Delegate to guarded_alignment audit-real.")
    sub.add_parser("audit-llm", add_help=False, help="Delegate to guarded_alignment audit-llm.")
    sub.add_parser("ir", add_help=False, help="Delegate to wisdom_ir.py (or daoli_rosetta.py fallback): verify|render|check.")
    sub.add_parser("unify", add_help=False, help="Unified single-track Daoli compiler, semantic guard & provenance runtime.")
    sub.add_parser("contract", add_help=False, help="Delegate to Formal Chinese (`道言·契证`) contract CLI.")
    return parser


def main(argv: Sequence[str] | None = None, *, repo_root: Path = REPO_ROOT) -> int:
    arg_list = list(sys.argv[1:] if argv is None else argv)

    # Direct clean pass-through for delegated subcommands so their own flags and --help work verbatim.
    if arg_list and arg_list[0] in AUDIT_SUBCOMMANDS:
        return guarded_cli_main(arg_list)
    if arg_list and arg_list[0] == "ir":
        return _run_ir(arg_list[1:], repo_root)
    if arg_list and arg_list[0] == "unify":
        return run_unified_cli(arg_list[1:], repo_root=repo_root)
    if arg_list and arg_list[0] == "contract":
        return _run_contract(arg_list[1:], repo_root)

    parser = build_parser()
    args = parser.parse_args(arg_list)

    if args.command == "run":
        specs = builtin_example_specs()
        is_prc_target = (
            getattr(args, "sub", None) is not None
            or getattr(args, "surface", False)
            or Path(args.target).suffix.lower() in {".json", ".wen", ".prc"}
            or (args.target != "all" and args.target not in specs and Path(args.target).is_file())
        )
        if not is_prc_target:
            return _handle_builtin_run(args, repo_root, specs)
        return run_prc_command(args, repo_root)
    if args.command in {"refute", "monitor", "compile", "parse", "roundtrip"}:
        return run_prc_command(args, repo_root)
    if args.command in {"zh-compile", "zh-judge", "zh-target-b", "zh-verify-transition"}:
        return run_zh_compiler_command(args)
    if args.command == "lsp":
        from .lsp import run_lsp_stdio
        run_lsp_stdio()
        return 0
    if args.command == "prove":
        from .wasm_dispatch import run_prove_cli
        return run_prove_cli(args, repo_root)
    if args.command == "smt":
        from .wasm_dispatch import run_smt_cli
        return run_smt_cli(args, repo_root)
    if args.command == "wasm-exec":
        from .wasm_dispatch import run_wasm_exec_cli
        return run_wasm_exec_cli(args, repo_root)
    if args.command == "wen":
        from .unified_wen import run_unified_wen_cli
        return run_unified_wen_cli(args, repo_root)
    if args.command == "wen-refine":
        return _handle_wen_refine(args, repo_root)
    if args.command == "guitu":
        return _handle_guitu(args, repo_root)
    if args.command == "check":
        return _handle_check(args, repo_root)
    if args.command == "guard":
        return _handle_guard(args, repo_root)
    if args.command == "trace":
        return _handle_trace(args, repo_root)
    if args.command == "diagnose":
        return _handle_diagnose(args, repo_root)
    if args.command == "colearning":
        return _handle_colearning(args, repo_root)
    if args.command == "nexus":
        return _handle_nexus(args, repo_root)
    if args.command == "colanguage":
        return _handle_colanguage(args)
    if _verify_dcert_mod is not None:
        runner = getattr(_verify_dcert_mod, "run_verify_dcert_command", None) or getattr(
            _verify_dcert_mod, "verify_dcert_cmd", None
        )
        if callable(runner) and args.command in {"verify-dcert", "verify_dcert"}:
            return int(runner(args, repo_root))
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
