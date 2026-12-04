"""`-B -O`-safe CLI for `道言·契证` (`render`, `parse`, `verify`, `exec`, `showcase`, `xray`).

Pure Python 3.11+ stdlib, ZERO `assert` statements, ZERO raw `float`s.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from .ast_schema import ChannelKind, FormalChineseDoc
from .chinese_codec import export_lean4, lower_to_cgg5_ir, parse_chinese, render_chinese
from .contract_vm import (
    execute_compiled_contract,
    execute_sidecar_sticker,
    to_exact_fraction,
    verify_doc,
)
from .showcase_proofs import all_showcase_proofs, get_showcase_proof
from .xray_translator import (
    audit_redteam_bouts,
    evaluate_all_bf1,
    load_bf1_corpus,
    translate_bf1_passage,
    translate_utterance,
)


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
        print(render_chinese(doc))
    return 0


def _cmd_parse(args: argparse.Namespace) -> int:
    if args.input:
        raw = Path(args.input).read_text(encoding="utf-8")
    elif args.text:
        raw = args.text
    else:
        raw = sys.stdin.read()
    doc = parse_chinese(raw)
    rerendered = render_chinese(doc)
    reparsed = parse_chinese(rerendered)
    out = {
        "ok": True,
        "doc_id": doc.doc_id,
        "title_zh": doc.title_zh,
        "doc_class": doc.doc_class,
        "stratum": doc.stratum,
        "roundtrip_exact": reparsed == doc,
        "premises_count": len(doc.premises),
        "rules_count": len(doc.rules),
        "diagnoses_count": len(doc.diagnoses),
    }
    print(json.dumps(out, ensure_ascii=False, indent=2))
    return 0 if reparsed == doc else 1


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
    if args.format == "zh":
        for i, doc in enumerate(docs):
            if i > 0:
                print("\n" + ("=" * 60) + "\n")
            print(render_chinese(doc))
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
        rendered = render_chinese(doc)
        rt_ok = parse_chinese(rendered) == doc
        vrep = verify_doc(doc)
        lean_src = export_lean4(doc)
        cgg5_ir = lower_to_cgg5_ir(doc)
        if not (rt_ok and vrep.ok and lean_src.strip()):
            all_ok = False
        summary.append({
            "doc_id": doc.doc_id,
            "title_zh": doc.title_zh,
            "stratum": doc.stratum,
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
        if args.json:
            print(json.dumps({
                "doc_id": doc.doc_id,
                "doc_class": doc.doc_class,
                "verify": verify_doc(doc).to_dict(),
                "rendered": render_chinese(doc),
            }, ensure_ascii=False, indent=2))
        else:
            print(render_chinese(doc))
        return 0
    raise ValueError("Specify --bf1, --bf3, or --text for `xray`")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="daoli-lang", description="`道言·契证` Formal Chinese Contract CLI")
    sub = parser.add_subparsers(dest="command", required=True)

    p_ren = sub.add_parser("render", help="Render a FormalChineseDoc to Chinese, Lean 4, or CGG5 IR")
    p_ren.add_argument("--showcase", help="Showcase proof selector (1..6, doc_id, or title)")
    p_ren.add_argument("--bf1", help="BF1 passage id (e.g. CC12)")
    p_ren.add_argument("--input", help="Path to Formal Chinese document")
    p_ren.add_argument("--format", choices=("zh", "lean4", "cgg5"), default="zh")
    p_ren.set_defaults(func=_cmd_render)

    p_parse = sub.add_parser("parse", help="Parse Formal Chinese text and check exact round-trip")
    p_parse.add_argument("--input", help="Path to Formal Chinese document")
    p_parse.add_argument("--text", help="Inline Formal Chinese document")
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
    p_show.set_defaults(func=_cmd_showcase)

    p_xray = sub.add_parser("xray", help="Run BF1 (64 passages), BF3 (RT01..RT06), or single utterance X-Ray")
    p_xray.add_argument("--bf1", action="store_true")
    p_xray.add_argument("--bf3", action="store_true")
    p_xray.add_argument("--summary", action="store_true")
    p_xray.add_argument("--text", help="Translate a natural-language utterance")
    p_xray.add_argument("--json", action="store_true")
    p_xray.set_defaults(func=_cmd_xray)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
