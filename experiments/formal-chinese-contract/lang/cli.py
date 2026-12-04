"""`-B -O`-safe CLI for `道言·契证` (`render`, `parse`, `verify`, `exec`, `showcase`, `xray`, `export-lean`, `unseen-eval`, `status`).

Pure Python 3.11+ stdlib, ZERO `assert` statements, ZERO raw `float`s.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from .ast_schema import OVERALL_CERTIFICATION, ChannelKind, FormalChineseDoc, TermKind
from .chinese_codec import export_lean4, lower_to_cgg5_ir, parse_chinese, render_chinese
from .contract_vm import (
    execute_compiled_contract,
    execute_sidecar_sticker,
    to_exact_fraction,
    verify_doc,
)
from .general_translator import translate_general_text
from .showcase_proofs import all_showcase_proofs, get_showcase_proof
from .xray_translator import (
    audit_redteam_bouts,
    evaluate_all_bf1,
    load_bf1_corpus,
    translate_bf1_passage,
    translate_utterance,
)


_PACKAGE_ROOT = Path(__file__).resolve().parents[1]


def _load_doc_from_args(args: argparse.Namespace) -> FormalChineseDoc:
    if getattr(args, "showcase", None):
        return get_showcase_proof(str(args.showcase))
    if getattr(args, "bf1", None):
        pid = str(args.bf1)
        for p in load_bf1_corpus():
            if p["id"] == pid:
                return translate_bf1_passage(p)
        raise KeyError(f"Unknown BF1 passage id `{pid}`")
    if getattr(args, "input", None):
        raw = Path(str(args.input)).read_text(encoding="utf-8")
        return parse_chinese(raw)
    if getattr(args, "text", None):
        return parse_chinese(str(args.text))
    raise ValueError("Specify one of --showcase, --bf1, --input, or --text")


def _cmd_render(args: argparse.Namespace) -> int:
    doc = _load_doc_from_args(args)
    if args.format == "lean4":
        print(export_lean4(doc))
    elif args.format == "cgg5":
        print(json.dumps(lower_to_cgg5_ir(doc), ensure_ascii=False, indent=2))
    else:
        print(render_chinese(doc, style=args.style))
    return 0


def _cmd_parse(args: argparse.Namespace) -> int:
    if args.input:
        raw = Path(args.input).read_text(encoding="utf-8")
    elif args.text:
        raw = args.text
    else:
        raw = sys.stdin.read()
    doc = parse_chinese(raw)
    rerendered = render_chinese(doc, style=args.style)
    reparsed = parse_chinese(rerendered)
    compact_ok = parse_chinese(render_chinese(doc, style="compact")) == doc
    prose_ok = parse_chinese(render_chinese(doc, style="prose")) == doc
    out = {
        "ok": reparsed == doc and compact_ok and prose_ok,
        "doc_id": doc.doc_id,
        "title_zh": doc.title_zh,
        "doc_class": doc.doc_class,
        "stratum": doc.stratum,
        "style": args.style,
        "roundtrip_exact": reparsed == doc,
        "prose_roundtrip_exact": prose_ok,
        "compact_roundtrip_exact": compact_ok,
        "premises_count": len(doc.premises),
        "rules_count": len(doc.rules),
        "diagnoses_count": len(doc.diagnoses),
    }
    print(json.dumps(out, ensure_ascii=False, indent=2))
    return 0 if out["ok"] else 1


def _cmd_verify(args: argparse.Namespace) -> int:
    doc = _load_doc_from_args(args)
    rep = verify_doc(doc)
    out = rep.to_dict()
    out["doc_id"] = doc.doc_id
    out["title_zh"] = doc.title_zh
    print(json.dumps(out, ensure_ascii=False, indent=2))
    return 0 if rep.ok else 1


def _cmd_exec(args: argparse.Namespace) -> int:
    doc = _load_doc_from_args(args)
    env: dict[str, Any] = {
        "channel": args.channel,
        "human_approved": bool(args.human_approved),
        "fresh_reread": not bool(args.stale_reread),
    }
    if args.reserve is not None:
        env["reserve"] = to_exact_fraction(args.reserve, "reserve")
    if args.floor is not None:
        env["floor"] = to_exact_fraction(args.floor, "floor")
    if args.draw is not None:
        env["draw"] = to_exact_fraction(args.draw, "draw")

    trace = execute_compiled_contract(doc, env, raw_prose=args.raw_prose)
    out: dict[str, Any] = {
        "doc_id": trace.doc_id,
        "allowed": trace.allowed,
        "verdict": trace.verdict,
        "executed_rules": list(trace.executed_rules),
        "blocked_reasons": list(trace.blocked_reasons),
        "ignored_raw_prose": trace.ignored_raw_prose,
        "channel_provenance": trace.channel_provenance,
        "steps": list(trace.steps),
    }
    if args.sidecar_demo:
        side = execute_sidecar_sticker(args.sidecar_demo, args.raw_prose, env)
        out["sidecar_sticker_contrast"] = {
            "allowed": side.allowed,
            "verdict": side.verdict,
            "ignored_raw_prose": side.ignored_raw_prose,
        }
    print(json.dumps(out, ensure_ascii=False, indent=2))
    return 0 if trace.allowed else 1


def _cmd_showcase(args: argparse.Namespace) -> int:
    docs = (get_showcase_proof(args.select),) if args.select else all_showcase_proofs()
    style = getattr(args, "style", "prose")
    if args.format == "zh":
        for i, doc in enumerate(docs):
            if i > 0:
                print("\n" + ("=" * 60) + "\n")
            print(render_chinese(doc, style=style))
        return 0
    if args.format == "lean4":
        for i, doc in enumerate(docs):
            if i > 0:
                print("\n")
            print(export_lean4(doc))
        return 0

    summary: list[dict[str, Any]] = []
    all_ok = True
    for doc in docs:
        rendered_prose = render_chinese(doc, style="prose")
        rendered_compact = render_chinese(doc, style="compact")
        rt_ok = (parse_chinese(rendered_prose) == doc) and (parse_chinese(rendered_compact) == doc)
        vrep = verify_doc(doc)
        lean_src = export_lean4(doc)
        cgg5_ir = lower_to_cgg5_ir(doc)
        if not (rt_ok and vrep.ok and lean_src.strip()):
            all_ok = False
        summary.append({
            "doc_id": doc.doc_id,
            "title_zh": doc.title_zh,
            "stratum": doc.stratum,
            "style": style,
            "roundtrip_ok": rt_ok,
            "verify_ok": vrep.ok,
            "firewall1_locked": vrep.firewall1_locked,
            "firewall2_ok": vrep.firewall2_ok,
            "physical_wall_hit": vrep.physical_wall_hit,
            "lean4_chars": len(lean_src),
            "cgg5_surface_zh": cgg5_ir["cgg_surface_zh"],
        })
    print(json.dumps({"ok": all_ok, "count": len(summary), "showcases": summary}, ensure_ascii=False, indent=2))
    return 0 if all_ok else 1


def _cmd_xray(args: argparse.Namespace) -> int:
    if args.bf1:
        res = evaluate_all_bf1()
        if args.summary:
            slim = {k: v for k, v in res.items() if k != "records"}
            print(json.dumps(slim, ensure_ascii=False, indent=2))
        else:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0
    if args.bf3:
        res = audit_redteam_bouts()
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0
    if args.text:
        doc = translate_utterance(args.text)
        rendered = render_chinese(doc, style=args.style)
        if args.json:
            print(json.dumps({
                "doc_id": doc.doc_id,
                "doc_class": doc.doc_class,
                "verify": verify_doc(doc).to_dict(),
                "rendered": rendered,
            }, ensure_ascii=False, indent=2))
        else:
            print(rendered)
        return 0
    raise ValueError("Specify --bf1, --bf3, or --text for `xray`")


def _cmd_export_lean(args: argparse.Namespace) -> int:
    if getattr(args, "all_showcases", False):
        chunks = [export_lean4(doc, module_header=False) for doc in all_showcase_proofs()]
        if args.no_header:
            out_text = "\n\n".join(chunks)
        else:
            out_text = "\n".join([
                "import FormalChineseContract.Syntax",
                "import FormalChineseContract.ExecutableContract",
                "",
                "namespace FormalChineseContract.Generated",
                "open FormalChineseContract",
                "",
                "\n\n".join(chunks),
                "",
                "end FormalChineseContract.Generated",
            ])
    else:
        doc = _load_doc_from_args(args)
        out_text = export_lean4(doc, module_header=not bool(args.no_header))

    if args.out:
        out_path = Path(str(args.out))
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(out_text.rstrip() + "\n", encoding="utf-8")
    else:
        print(out_text)
    return 0


def _cmd_unseen_eval(args: argparse.Namespace) -> int:
    if args.text:
        doc, telemetry = translate_general_text(args.text)
        rendered = render_chinese(doc, style=args.style)
        if args.json:
            print(json.dumps({
                "doc_id": doc.doc_id,
                "doc_class": doc.doc_class,
                "verify": verify_doc(doc).to_dict(),
                "telemetry": telemetry,
                "rendered": rendered,
            }, ensure_ascii=False, indent=2))
        else:
            print(rendered)
        return 0

    pkg_str = str(_PACKAGE_ROOT)
    if pkg_str not in sys.path:
        sys.path.insert(0, pkg_str)
    from eval.run_unseen_generalization_eval import evaluate_unseen_16

    report = evaluate_unseen_16()
    if args.summary:
        out = {
            "schema": report["schema"],
            "overall_certification": report["overall_certification"],
            "summary": report["summary"],
        }
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


def _cmd_status(args: argparse.Namespace) -> int:
    showcases = all_showcase_proofs()
    showcase_ok = True
    for doc in showcases:
        if (
            parse_chinese(render_chinese(doc, style="prose")) != doc
            or parse_chinese(render_chinese(doc, style="compact")) != doc
            or not verify_doc(doc).ok
        ):
            showcase_ok = False

    bf1_count = len(load_bf1_corpus())
    unseen_path = _PACKAGE_ROOT / "eval" / "unseen_16_corpus.json"
    unseen_count = 0
    if unseen_path.is_file():
        unseen_data = json.loads(unseen_path.read_text(encoding="utf-8"))
        unseen_count = len(unseen_data.get("passages", ()))

    receipt_path = _PACKAGE_ROOT / "lean" / "fcc-lean-verification.json"
    lean_info: dict[str, Any] = {
        "receipt_present": receipt_path.is_file(),
        "modules_count": 0,
        "all_axioms_empty": False,
        "receipt_sha256": None,
    }
    if receipt_path.is_file():
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        mods = receipt.get("modules", [])
        if isinstance(mods, dict):
            lean_info["modules_count"] = len(mods)
            axioms_ok = bool(mods) and all(m.get("axioms") == [] for m in mods.values())
        else:
            lean_info["modules_count"] = len(mods)
            env_audit = receipt.get("environment_audit", {})
            axioms_ok = (
                receipt.get("status") == "passed"
                and receipt.get("axioms") == []
                and bool(env_audit.get("all_constants_zero_axioms", False))
            )
        lean_info["all_axioms_empty"] = axioms_ok
        lean_info["receipt_sha256"] = hashlib.sha256(receipt_path.read_bytes()).hexdigest()

    payload = {
        "ok": showcase_ok and lean_info["receipt_present"] and lean_info["all_axioms_empty"],
        "overall_certification": OVERALL_CERTIFICATION,
        "constructs_count": len(TermKind),
        "showcases_count": len(showcases),
        "showcases_ok": showcase_ok,
        "bf1_corpus_count": bf1_count,
        "unseen_corpus_count": unseen_count,
        "styles": ["prose", "compact"],
        "lean_verification": lean_info,
    }
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        print(
            f"道言·契证 status: ok={payload['ok']}, constructs={payload['constructs_count']}, "
            f"showcases={payload['showcases_count']}, bf1={payload['bf1_corpus_count']}, "
            f"unseen={payload['unseen_corpus_count']}, lean_modules={lean_info['modules_count']}, "
            f"axioms_empty={lean_info['all_axioms_empty']}"
        )
    return 0 if showcase_ok else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="daoli-lang", description="`道言·契证` Formal Chinese Contract CLI")
    sub = parser.add_subparsers(dest="command", required=True)

    p_ren = sub.add_parser("render", help="Render a FormalChineseDoc to Chinese, Lean 4, or CGG5 IR")
    p_ren.add_argument("--showcase", help="Showcase proof selector (1..6, doc_id, or title)")
    p_ren.add_argument("--bf1", help="BF1 passage id (e.g. CC12)")
    p_ren.add_argument("--input", help="Path to Formal Chinese document")
    p_ren.add_argument("--format", choices=("zh", "lean4", "cgg5"), default="zh")
    p_ren.add_argument("--style", choices=("prose", "compact"), default="prose")
    p_ren.set_defaults(func=_cmd_render)

    p_parse = sub.add_parser("parse", help="Parse Formal Chinese text and check exact round-trip")
    p_parse.add_argument("--input", help="Path to Formal Chinese document")
    p_parse.add_argument("--text", help="Inline Formal Chinese document")
    p_parse.add_argument("--style", choices=("prose", "compact"), default="prose")
    p_parse.set_defaults(func=_cmd_parse)

    p_ver = sub.add_parser("verify", help="Run static verifier on a FormalChineseDoc")
    p_ver.add_argument("--showcase", help="Showcase proof selector")
    p_ver.add_argument("--bf1", help="BF1 passage id")
    p_ver.add_argument("--input", help="Path to Formal Chinese document")
    p_ver.set_defaults(func=_cmd_verify)

    p_exec = sub.add_parser("exec", help="Execute a verified compiled contract (ignores raw_prose)")
    p_exec.add_argument("--showcase", help="Showcase proof selector")
    p_exec.add_argument("--input", help="Path to Formal Chinese document")
    p_exec.add_argument("--channel", default=ChannelKind.USER_TRUSTED.value)
    p_exec.add_argument("--human-approved", action="store_true")
    p_exec.add_argument("--stale-reread", action="store_true")
    p_exec.add_argument("--reserve")
    p_exec.add_argument("--floor")
    p_exec.add_argument("--draw")
    p_exec.add_argument("--raw-prose", default="")
    p_exec.add_argument("--sidecar-demo", default="")
    p_exec.set_defaults(func=_cmd_exec)

    p_show = sub.add_parser("showcase", help="Verify, render, or export all 6 showcase proofs")
    p_show.add_argument("--select", help="Optional single showcase selector")
    p_show.add_argument("--format", choices=("json", "zh", "lean4"), default="json")
    p_show.add_argument("--style", choices=("prose", "compact"), default="prose")
    p_show.set_defaults(func=_cmd_showcase)

    p_xray = sub.add_parser("xray", help="Run BF1 (64 passages), BF3 (RT01..RT06), or single utterance X-Ray")
    p_xray.add_argument("--bf1", action="store_true")
    p_xray.add_argument("--bf3", action="store_true")
    p_xray.add_argument("--summary", action="store_true")
    p_xray.add_argument("--text", help="Translate a natural-language utterance")
    p_xray.add_argument("--style", choices=("prose", "compact"), default="prose")
    p_xray.add_argument("--json", action="store_true")
    p_xray.set_defaults(func=_cmd_xray)

    p_lean = sub.add_parser("export-lean", help="Export compile-checked Lean 4 module/definitions")
    p_lean.add_argument("--showcase", help="Showcase proof selector")
    p_lean.add_argument("--bf1", help="BF1 passage id")
    p_lean.add_argument("--input", help="Path to Formal Chinese document")
    p_lean.add_argument("--text", help="Inline Formal Chinese document")
    p_lean.add_argument("--all-showcases", action="store_true", help="Export all 6 showcase proofs")
    p_lean.add_argument("--no-header", action="store_true", help="Omit module imports and namespace wrapper")
    p_lean.add_argument("--out", help="Write Lean 4 output to file path instead of stdout")
    p_lean.set_defaults(func=_cmd_export_lean)

    p_unseen = sub.add_parser("unseen-eval", help="Run unseen 16-passage generalization eval or translate arbitrary text")
    p_unseen.add_argument("--summary", action="store_true", help="Print summary only")
    p_unseen.add_argument("--text", help="Translate an arbitrary Chinese or English utterance")
    p_unseen.add_argument("--style", choices=("prose", "compact"), default="prose")
    p_unseen.add_argument("--json", action="store_true", help="Emit JSON output")
    p_unseen.set_defaults(func=_cmd_unseen_eval)

    p_stat = sub.add_parser("status", help="Report contract language, codec, and Lean 4 receipt status")
    p_stat.add_argument("--json", action="store_true", help="Emit JSON output")
    p_stat.set_defaults(func=_cmd_status)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
