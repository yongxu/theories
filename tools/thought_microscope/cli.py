"""Command-line interface for Thought Microscope (思微镜 · 情境算子演算)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

from .calculus import (
    CERTIFICATION_FIREWALL,
    ERR_FW2_BLOCK,
    ERR_S1_IMMUTABLE,
    NORMATIVE_FIREWALL,
    VALID_SCRIPTS,
    MicroscopeError,
)
from .web_ui import (
    MicroscopeSession,
    build_html_page,
    parse_csv_items,
    parse_operator_tokens,
    serve_forever,
    to_json_safe,
    validate_loopback_host,
)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="thought-microscope",
        description="思微镜 (Thought Microscope) — Situational Operator Calculus & 6-channel trace inspector.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # scenarios
    p_sc = sub.add_parser("scenarios", help="List built-in flagship & WENLI5 scenarios and registered operators.")
    p_sc.add_argument("--json", action="store_true", dest="as_json")

    # trace
    p_trace = sub.add_parser("trace", help="Run a scenario or custom operator sequence through the 6-channel calculus.")
    p_trace.add_argument(
        "scenario_or_ops",
        nargs="?",
        default=None,
        help="Scenario ID or comma/space-separated operator tokens.",
    )
    p_trace.add_argument("--script", choices=VALID_SCRIPTS, default="zh", help="Surface script: zh | en | sym.")
    p_trace.add_argument("--ops", default=None, help="Explicit comma/space-separated operator sequence.")
    p_trace.add_argument("--variant", default=None, help="Optional named scenario variant.")
    p_trace.add_argument("--json", action="store_true", dest="as_json")

    # isomorphism
    p_iso = sub.add_parser("isomorphism", help="Verify cross-script isomorphism (zh == en == sym) and SHA-256.")
    p_iso.add_argument("scenario", help="Scenario ID to check across zh, en, and sym.")
    p_iso.add_argument("--json", action="store_true", dest="as_json")

    # reify
    p_reify = sub.add_parser(
        "reify",
        help="Register a reified compound operator into GrowingOperatorSet (enforcing E_S1_IMMUTABLE / E_FW2_BLOCK).",
    )
    p_reify.add_argument("--id", required=True, dest="op_id", help="Canonical operator ID.")
    p_reify.add_argument("--zh", required=True, help="Chinese surface token.")
    p_reify.add_argument("--en", required=True, help="English surface token.")
    p_reify.add_argument("--sym", required=True, help="Symbolic surface token.")
    p_reify.add_argument("--literal", required=True, help="Comma-separated literal operator sequence (e.g. '东,西').")
    p_reify.add_argument("--extra", default="", help="Comma-separated extra conditions.")
    p_reify.add_argument("--dropped", default="", help="Comma-separated dropped structure.")
    p_reify.add_argument("--added", default="", help="Comma-separated added effects.")
    p_reify.add_argument("--stratum", default="S2", help="Target epistemic stratum (default: S2).")
    p_reify.add_argument("--provenance", default="cli:reify", help="Provenance tag.")
    p_reify.add_argument("--lean-anchors", default="", help="Comma-separated Lean anchors (blocked on S3/U).")
    p_reify.add_argument("--json", action="store_true", dest="as_json")

    # export-html
    p_exp = sub.add_parser("export-html", help="Write a standalone offline HTML Thought Microscope snapshot.")
    p_exp.add_argument("out_path", help="Destination HTML file path.")
    p_exp.add_argument("--scenario", default=None, help="Initial scenario ID to highlight.")
    p_exp.add_argument("--script", choices=VALID_SCRIPTS, default="zh", help="Initial script: zh | en | sym.")

    # serve
    p_serve = sub.add_parser("serve", help="Start local-only web UI (strictly 127.0.0.1 / localhost).")
    p_serve.add_argument("--host", default="127.0.0.1", help="Must be 127.0.0.1 or localhost.")
    p_serve.add_argument("--port", type=int, default=8765)

    return parser


def _print_json(payload: Mapping[str, Any]) -> None:
    print(json.dumps(to_json_safe(payload), ensure_ascii=False, indent=2, sort_keys=True))


def _format_trace_human(trace: Mapping[str, Any]) -> str:
    lines: list[str] = []
    sha = trace.get("canonical_sha256") or "—"
    lines.append(f"思微镜 · Thought Microscope Trace (script={trace.get('script', '?')})")
    lines.append(f"SHA-256 : {sha}")
    lines.append(
        f"Firewall: {trace.get('overall_certification', CERTIFICATION_FIREWALL)} | "
        f"{trace.get('normative_stance', NORMATIVE_FIREWALL)}"
    )
    lines.append("=" * 72)

    steps = trace.get("steps") or []
    for idx, step in enumerate(steps):
        if not isinstance(step, Mapping):
            lines.append(f"[{idx}] {step}")
            continue
        t_idx = step.get("step_index", idx)
        token = step.get("skin_label") or step.get("op_id") or "?"
        op_id = step.get("op_id") or ""
        cluster = step.get("cluster", "")
        stratum = step.get("stratum", "")
        lines.append(f"\n[t={t_idx}] {token}  ({op_id})  [{cluster} | {stratum}]")

        pre = step.get("preconditions") or {}
        ig = step.get("info_gain") or {}
        il = step.get("info_loss") or {}
        bc = step.get("boundary_cuts") or {}
        dyn = step.get("dynamics_changes") or {}
        res = step.get("open_residual") or {}

        lines.append(
            f"  1. Preconditions   : satisfied={pre.get('satisfied')} | "
            f"suspended={pre.get('suspended_obligations')} | violated={pre.get('violated')}"
        )
        lines.append(
            f"  2. Info Gain       : worlds {ig.get('worlds_before')} -> {ig.get('worlds_after')} | "
            f"ratio={ig.get('narrowing_ratio')} | pruned={ig.get('pruned_world_ids')}"
        )
        if ig.get("backward_disambiguations"):
            lines.append(f"     ↩ BackwardDisamb: {ig.get('backward_disambiguations')}")
        lines.append(
            f"  3. Quotient Loss   : merges={il.get('quotient_merges')} | "
            f"blindness_witnesses={il.get('blindness_witnesses')}"
        )
        lines.append(
            f"  4. Boundary Cuts   : created={bc.get('created')} | split={bc.get('split')} | "
            f"merged={bc.get('merged')} | shifted={bc.get('shifted')}"
        )
        lines.append(
            f"  5. Dynamics/P2/P3  : resources={dyn.get('resource_deltas')} | "
            f"p3_gluing={dyn.get('p3_gluing_status')}"
        )
        if dyn.get("p3_contradiction_witnesses"):
            lines.append(f"     ∞ P3 Witness    : {dyn.get('p3_contradiction_witnesses')}")
        lines.append(
            f"  6. Open / Idiom    : OPEN_LOCUS={res.get('untouched_dimensions')} | "
            f"unmapped={res.get('unmapped_tokens')} | idiom_delta={res.get('idiom_delta')}"
        )
    return "\n".join(lines)


def _cmd_scenarios(session: MicroscopeSession, args: argparse.Namespace) -> int:
    scenarios = session.list_scenarios()
    operators = session.list_operators()
    payload = {
        "scenarios": scenarios,
        "operator_count": len(operators),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
    if args.as_json:
        _print_json(payload)
        return 0
    print("思微镜 · Thought Microscope — Built-in Scenarios")
    print("=" * 72)
    for sc in scenarios:
        sc_id = sc.get("scenario_id") or sc.get("name", "?")
        print(f"- {sc_id}: {sc.get('title_zh', '')} / {sc.get('title_en', '')}")
        if sc.get("summary_zh") or sc.get("summary_en"):
            print(f"    {sc.get('summary_zh', '')} ({sc.get('summary_en', '')})")
    print(f"\nRegistered operators: {len(operators)}")
    print(f"Firewall: {CERTIFICATION_FIREWALL}")
    return 0


def _cmd_trace(session: MicroscopeSession, args: argparse.Namespace) -> int:
    scenario_names = {str(s.get("scenario_id") or s.get("name", "")) for s in session.list_scenarios()}
    scenario: str | None = None
    ops: Sequence[str] | str | None = args.ops
    if ops is None and args.scenario_or_ops is not None:
        if args.scenario_or_ops in scenario_names:
            scenario = args.scenario_or_ops
        else:
            ops = parse_operator_tokens(args.scenario_or_ops)
    trace = session.run_trace(scenario=scenario, ops=ops, script=args.script, variant=args.variant)
    if args.as_json:
        _print_json(trace)
        return 0
    print(_format_trace_human(trace))
    return 0


def _cmd_isomorphism(session: MicroscopeSession, args: argparse.Namespace) -> int:
    report = session.check_isomorphism(scenario=args.scenario)
    if args.as_json:
        _print_json(report)
        return 0
    print(f"Cross-Script Isomorphism Check: {args.scenario}")
    print("=" * 72)
    digests = report.get("all_scripts_sha256") or report.get("digests") or {}
    for scr, digest in digests.items():
        print(f"  {scr:4s} SHA-256 : {digest}")
    print(f"  isomorphic   : {report.get('isomorphic')}")
    print(f"  Firewall     : {report.get('overall_certification')}")
    return 0


def _cmd_reify(session: MicroscopeSession, args: argparse.Namespace) -> int:
    try:
        res = session.reify_operator(
            op_id=args.op_id,
            zh=args.zh,
            en=args.en,
            sym=args.sym,
            literal_sequence=parse_csv_items(args.literal),
            extra_conditions=parse_csv_items(args.extra),
            dropped_structure=parse_csv_items(args.dropped),
            added_effects=parse_csv_items(args.added),
            stratum=args.stratum,
            provenance=args.provenance,
            lean_anchors=parse_csv_items(args.lean_anchors),
        )
    except (MicroscopeError, ValueError) as exc:
        code = getattr(exc, "code", None) or "E_VALIDATION"
        if code == "E_VALIDATION":
            for candidate in (ERR_S1_IMMUTABLE, ERR_FW2_BLOCK, CERTIFICATION_FIREWALL):
                if candidate in str(exc):
                    code = candidate
                    break
        if args.as_json:
            _print_json(
                {
                    "status": "rejected",
                    "error_code": str(code),
                    "error": str(exc),
                    "overall_certification": CERTIFICATION_FIREWALL,
                    "normative_stance": NORMATIVE_FIREWALL,
                }
            )
        else:
            print(f"Rejected [{code}]: {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        _print_json(res)
        return 0
    print(f"Reified operator '{args.op_id}' [{args.stratum}] into GrowingOperatorSet.")
    print(f"Firewall: {CERTIFICATION_FIREWALL}")
    return 0


def _cmd_export_html(session: MicroscopeSession, args: argparse.Namespace) -> int:
    if args.scenario:
        session.op_set.get_scenario(args.scenario)
    snap = session.build_offline_snapshot()
    scenarios = snap.get("scenarios") or []
    init_sc = args.scenario
    if not init_sc and scenarios:
        init_sc = str(scenarios[0].get("scenario_id") or scenarios[0].get("name", ""))
    html_text = build_html_page(
        snap,
        initial_scenario=init_sc,
        initial_script=args.script,
        standalone=True,
    )
    out = Path(args.out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(html_text, encoding="utf-8")
    print(f"Exported standalone Thought Microscope HTML to {out} (scenario={init_sc}, script={args.script})")
    return 0


def _cmd_serve(session: MicroscopeSession, args: argparse.Namespace) -> int:
    validate_loopback_host(args.host)
    serve_forever(host=args.host, port=args.port, session=session)
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        session = MicroscopeSession()
        if args.command == "scenarios":
            return _cmd_scenarios(session, args)
        if args.command == "trace":
            return _cmd_trace(session, args)
        if args.command == "isomorphism":
            return _cmd_isomorphism(session, args)
        if args.command == "reify":
            return _cmd_reify(session, args)
        if args.command == "export-html":
            return _cmd_export_html(session, args)
        if args.command == "serve":
            return _cmd_serve(session, args)
    except (MicroscopeError, ValueError, KeyError, FileNotFoundError, json.JSONDecodeError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    return 0
