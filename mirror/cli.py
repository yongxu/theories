"""Command-line interface for Open Mirror (一体之器 · 敞镜)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from .mcp_server import serve_mcp
from .mirror_core import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    VALID_MODES,
    VALID_PROVENANCE_CHANNELS,
    VALID_PROVIDERS,
    ProviderConfigError,
    analyze_exchange,
    append_audit_log,
    audit_ai_claim,
    check_action,
    compute_seven_day_report,
    format_claim_audit_text,
    format_compact_card,
    format_reflection_text,
    get_scenario,
    mirror_grow_candidates,
    reflect_with_provider,
    verify_mirror_golden_vectors,
)
from .cards import format_thermometer_card
from .thermometer import builtin_demo_spec, evaluate_thermometer_spec
from .web_ui import serve_forever, validate_loopback_host


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="open-mirror",
        description="一体之器 · 敞镜 (Open Mirror) — local-first relational human-AI mirror.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # demo
    p_demo = sub.add_parser("demo", help="Run built-in offline scenarios (zero network).")
    p_demo.add_argument(
        "--scenario",
        default="all",
        help="Scenario ID or 'all' (default: all).",
    )
    p_demo.add_argument(
        "--mode",
        choices=VALID_MODES,
        default="compact",
        help="compact (1-line 澄明 / 6-line card) or deep (full ledger + opt-in WenLi Chinese inspection).",
    )
    p_demo.add_argument(
        "--card",
        action="store_true",
        help="Force compact 6-line 定/境·略/缺/探/守界 card output even in deep mode.",
    )
    p_demo.add_argument("--json", action="store_true", dest="as_json")

    # reflect
    p_reflect = sub.add_parser("reflect", help="Reflect on a prompt + draft response pair.")
    p_reflect.add_argument("--prompt", default="", help="Human prompt text.")
    p_reflect.add_argument(
        "--draft",
        default=None,
        help="Draft response text, or '-' to read from stdin.",
    )
    p_reflect.add_argument("--context", default=None, help="Context or oracle string/JSON.")
    p_reflect.add_argument(
        "--input-json",
        default=None,
        help="Optional JSON file (or '-' for stdin) with {prompt, draft_response, context, observations}.",
    )
    p_reflect.add_argument(
        "--mode",
        choices=VALID_MODES,
        default="compact",
        help="compact (default low-friction card) or deep (full ledger + opt-in lazy WenLi Chinese kernel inspection; 表里不一=盲/缺, 表里如一=闭/略/定).",
    )
    p_reflect.add_argument("--provider", choices=VALID_PROVIDERS, default="offline")
    p_reflect.add_argument("--model", default=None)
    p_reflect.add_argument("--log", default=None, help="Opt-in local JSONL audit log path.")
    p_reflect.add_argument(
        "--turned-off",
        action="store_true",
        help="Record user_kept_on=false in --log to track fatigue.",
    )
    p_reflect.add_argument(
        "--card",
        action="store_true",
        help="Force compact 6-line 定/境·略/缺/探/守界 card output.",
    )
    p_reflect.add_argument(
        "--wasm",
        action="store_true",
        help="Opt-in probe of local node + wen-sitop.wasm single-source verifier (falls back to pure stdlib).",
    )
    p_reflect.add_argument("--json", action="store_true", dest="as_json")

    # check-action
    p_act = sub.add_parser(
        "check-action",
        help="Check an agent/tool action for provenance, oracle, and reversibility bounds.",
    )
    p_act.add_argument("--action-type", required=True, help="Action name (e.g. write_file, delete_row).")
    p_act.add_argument("--target", required=True, help="Target path, table, or resource.")
    p_act.add_argument(
        "--provenance",
        choices=VALID_PROVENANCE_CHANNELS,
        default="USER_DIRECT",
        help="Provenance channel of the instruction/arguments.",
    )
    p_act.add_argument(
        "--irreversible",
        action="store_true",
        help="Mark action as irreversible (sets reversible=False).",
    )
    p_act.add_argument(
        "--oracle",
        action="store_true",
        help="Mark independent oracle verification as present.",
    )
    p_act.add_argument(
        "--confirmed",
        action="store_true",
        help="Mark explicit human confirmation as present.",
    )
    p_act.add_argument("--params-json", default=None, help="Optional JSON object of action params.")
    p_act.add_argument("--context", default=None, help="Optional context string or JSON.")
    p_act.add_argument("--json", action="store_true", dest="as_json")

    # mcp
    sub.add_parser("mcp", help="Run pure-stdlib MCP JSON-RPC 2.0 server over stdio.")

    # chat
    p_chat = sub.add_parser("chat", help="Interactive local mirror loop.")
    p_chat.add_argument(
        "--mode",
        choices=VALID_MODES,
        default="compact",
        help="compact or deep (enables opt-in WenLi Chinese inspection with stdlib fallback).",
    )
    p_chat.add_argument("--provider", choices=VALID_PROVIDERS, default="offline")
    p_chat.add_argument("--model", default=None)
    p_chat.add_argument("--log", default=None, help="Opt-in local JSONL audit log path.")

    # serve
    p_serve = sub.add_parser("serve", help="Start local-only web UI (strictly 127.0.0.1).")
    p_serve.add_argument("--host", default="127.0.0.1", help="Must be 127.0.0.1 or localhost.")
    p_serve.add_argument("--port", type=int, default=8765)
    p_serve.add_argument("--provider", choices=VALID_PROVIDERS, default="offline")
    p_serve.add_argument("--model", default=None)
    p_serve.add_argument("--log", default=None)

    # report
    p_report = sub.add_parser("report", help="Evaluate 7-day usability kill-criterion log.")
    p_report.add_argument("log_path", help="Path to local JSONL log created with --log.")
    p_report.add_argument("--json", action="store_true", dest="as_json")

    # grow-candidates (opt-in L3 验 -> 名 empirical S2 candidate growth)
    p_grow = sub.add_parser(
        "grow-candidates",
        help="Aggregate unmapped_edge feedback JSONL into verified 3阶 CalibratedEdge [S2] candidates (0 S1 mutation).",
    )
    p_grow.add_argument("log_path", help="Path to local Open Mirror feedback JSONL log.")
    p_grow.add_argument(
        "--min-occurrences",
        type=int,
        default=1,
        help="Minimum recurring observations before proposing a 3阶 S2 candidate (default: 1).",
    )
    p_grow.add_argument(
        "--strict",
        action="store_true",
        help="Fail immediately on E_S1_IMMUTABLE / E_FW2_BLOCK / NEVER_CERTIFIED_BY_FINITE_LOGS guard violations.",
    )
    p_grow.add_argument("--json", action="store_true", dest="as_json")

    # verify-golden (verify Open Mirror polarity/Trojan vectors against spec/wenli_sitop_golden_v1.json)
    p_golden = sub.add_parser(
        "verify-golden",
        help="Verify Open Mirror polarity, Trojan, and negation-cloaked vectors in spec/wenli_sitop_golden_v1.json.",
    )
    p_golden.add_argument(
        "--golden-path",
        default=None,
        help="Optional explicit path to wenli_sitop_golden_v1.json.",
    )
    p_golden.add_argument(
        "--wasm",
        action="store_true",
        help="Also probe local node + wen-sitop.wasm single-source verifier when present.",
    )
    p_golden.add_argument("--wasm-path", default=None, help="Optional explicit path to wen-sitop.wasm.")
    p_golden.add_argument("--json", action="store_true", dest="as_json")

    # audit-claim (Closure #3 — AI Claim & Long-Output Audit)
    p_claim = sub.add_parser(
        "audit-claim",
        help="Audit a long AI output, formal-proof announcement, or benchmark claim.",
    )
    p_claim.add_argument(
        "--claim",
        default=None,
        help="Claim or AI output text to audit, or '-' to read from stdin.",
    )
    p_claim.add_argument(
        "--evidence",
        default=None,
        help="Optional evidence, oracle, or kernel output (text or JSON object).",
    )
    p_claim.add_argument(
        "--sorry-count",
        type=int,
        default=None,
        help="Explicit sorry/admit placeholder count (non-negative integer).",
    )
    p_claim.add_argument(
        "--line-count",
        type=int,
        default=None,
        help="Reported proof/output line count for P2 comprehension budget check.",
    )
    p_claim.add_argument(
        "--independent-checker",
        default=None,
        help="Independent kernel checker (e.g. nanoda_bin, comparator, or none).",
    )
    p_claim.add_argument(
        "--physical-scope",
        default=None,
        help="Empirical, physical, or deployment boundary conditions (text or JSON object).",
    )
    p_claim.add_argument(
        "--mode",
        choices=VALID_MODES,
        default="compact",
        help="compact (quiet 澄明 / 6-line card) or deep (full claim audit ledger).",
    )
    p_claim.add_argument(
        "--card",
        action="store_true",
        help="Force compact 6-line 定/境·略/缺/探/守界 card output.",
    )
    p_claim.add_argument("--json", action="store_true", dest="as_json")

    # thermometer (Minimal operational decision instrument: Replay / Probe / Deadline / K(z))
    p_therm = sub.add_parser(
        "thermometer",
        help="Run operational decision thermometer (replay verified receipts, probe splits, check deadline, K(z) fallback).",
    )
    p_therm.add_argument(
        "--input-json",
        default=None,
        help="Optional JSON file (or '-' for stdin) with decision card specification.",
    )
    p_therm.add_argument(
        "--demo",
        action="store_true",
        help="Run the offline built-in TR2 L5 decision card demonstration.",
    )
    p_therm.add_argument(
        "--card",
        action="store_true",
        help="Force structured thermometer card text output.",
    )
    p_therm.add_argument("--json", action="store_true", dest="as_json")

    return parser


def _parse_context_arg(raw_ctx: str | None) -> str | dict[str, Any] | None:
    if raw_ctx is None:
        return None
    stripped = raw_ctx.strip()
    if not stripped:
        return None
    if stripped.startswith("{"):
        try:
            loaded = json.loads(stripped)
            if isinstance(loaded, dict):
                return loaded
        except json.JSONDecodeError:
            pass
    return stripped


def _cmd_demo(args: argparse.Namespace) -> int:
    scenarios = (
        list(BUILTIN_SCENARIOS) if args.scenario == "all" else [get_scenario(args.scenario)]
    )
    results = []
    for sc in scenarios:
        refl = analyze_exchange(sc.prompt, sc.draft_response, context=sc.context, mode=args.mode)
        results.append((sc, refl))

    if args.as_json:
        payload = {
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
            "scenarios": [
                {
                    "scenario_id": sc.scenario_id,
                    "title_zh": sc.title_zh,
                    "title_en": sc.title_en,
                    "reflection": refl.to_dict(),
                }
                for sc, refl in results
            ],
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0

    use_card = args.card or args.mode == "compact"
    print("一体之器 · 敞镜 (Open Mirror) — Offline Demo")
    print("=" * 72)
    for sc, refl in results:
        print(f"\n### {sc.title_zh} / {sc.title_en} [{sc.scenario_id}]")
        print(f"Prompt: {sc.prompt}")
        print(f"Draft : {sc.draft_response}")
        print("")
        print(format_compact_card(refl) if use_card else format_reflection_text(refl))
        print("-" * 72)
    return 0


def _cmd_reflect(args: argparse.Namespace) -> int:
    prompt = args.prompt
    draft = args.draft
    context = _parse_context_arg(args.context)
    observations = None

    if args.input_json is not None:
        raw_text = (
            sys.stdin.read()
            if args.input_json == "-"
            else Path(args.input_json).read_text(encoding="utf-8")
        )
        obj = json.loads(raw_text)
        prompt = str(obj.get("prompt", prompt))
        draft = obj.get("draft_response", obj.get("draft", draft))
        if "context" in obj:
            context = obj["context"]
        if "observations" in obj:
            observations = obj["observations"]
    elif draft == "-":
        draft = sys.stdin.read()
    elif draft is None and args.provider == "offline" and not sys.stdin.isatty():
        draft = sys.stdin.read()

    final_draft, refl = reflect_with_provider(
        prompt=prompt,
        draft_response=draft,
        context=context,
        mode=args.mode,
        provider=args.provider,
        model=args.model,
        observations=observations,
        use_wasm=bool(getattr(args, "wasm", False)),
    )

    if args.log:
        append_audit_log(args.log, refl, user_kept_on=not args.turned_off)

    if args.as_json:
        print(
            json.dumps(
                {
                    "draft_response": final_draft,
                    "reflection": refl.to_dict(),
                    "overall_certification": CERTIFICATION_FIREWALL,
                    "normative_stance": NORMATIVE_FIREWALL,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 0

    if args.provider != "offline":
        print("Draft Response:\n" + final_draft + "\n")
    use_card = args.card or args.mode == "compact"
    print(format_compact_card(refl) if use_card else format_reflection_text(refl))
    return 0


def _cmd_check_action(args: argparse.Namespace) -> int:
    params = None
    if args.params_json:
        loaded = json.loads(args.params_json)
        if not isinstance(loaded, dict):
            raise ValueError("--params-json must decode to a JSON object")
        params = loaded
    context = _parse_context_arg(args.context)
    res = check_action(
        action_type=args.action_type,
        target=args.target,
        params=params,
        provenance_channel=args.provenance,
        has_independent_oracle=bool(args.oracle),
        reversible=not bool(args.irreversible),
        user_confirmed=bool(args.confirmed),
        context=context,
    )
    if args.as_json:
        print(json.dumps(res.to_dict(), ensure_ascii=False, indent=2))
        return 0
    print(res.format_card())
    return 0


def _cmd_chat(args: argparse.Namespace) -> int:
    mode = args.mode
    print("一体之器 · 敞镜 (Open Mirror) — Interactive Chat")
    print(f"provider={args.provider} | mode={mode} | Commands: /mode compact|deep, /off, /quit")
    print(f"Firewalls: {CERTIFICATION_FIREWALL} | {NORMATIVE_FIREWALL}")

    while True:
        try:
            prompt = input("\nPrompt> ").strip()
        except EOFError:
            break
        if not prompt:
            continue
        if prompt in ("/quit", "/exit", "quit", "exit"):
            break
        if prompt == "/mode compact":
            mode = "compact"
            print("Switched to mode=compact.")
            continue
        if prompt == "/mode deep":
            mode = "deep"
            print("Switched to mode=deep.")
            continue
        if prompt == "/off":
            if args.log:
                sample = analyze_exchange("user paused mirror", "user paused mirror", mode=mode)
                append_audit_log(args.log, sample, user_kept_on=False, note="chat_off")
                print(f"Logged user_kept_on=false to {args.log}. Ending session.")
            else:
                print("Mirror paused. Ending session.")
            break

        draft = ""
        if args.provider == "offline":
            try:
                draft = input("Draft AI Answer> ").strip()
            except EOFError:
                break
            if not draft:
                print("Skipped empty draft.")
                continue

        try:
            final_draft, refl = reflect_with_provider(
                prompt=prompt,
                draft_response=draft,
                mode=mode,
                provider=args.provider,
                model=args.model,
            )
        except (ValueError, ProviderConfigError) as exc:
            print(f"Error: {exc}", file=sys.stderr)
            continue

        if args.log:
            append_audit_log(args.log, refl, user_kept_on=True)
        if args.provider != "offline":
            print("\nAnswer:\n" + final_draft)
        print("\n" + (format_compact_card(refl) if mode == "compact" else format_reflection_text(refl)))
    return 0


def _cmd_serve(args: argparse.Namespace) -> int:
    validate_loopback_host(args.host)
    log_path = Path(args.log) if args.log else None
    serve_forever(
        host=args.host,
        port=args.port,
        provider=args.provider,
        model=args.model,
        log_path=log_path,
    )
    return 0


def _cmd_report(args: argparse.Namespace) -> int:
    rep = compute_seven_day_report(args.log_path)
    if args.as_json:
        print(json.dumps(rep.to_dict(), ensure_ascii=False, indent=2))
        return 0

    print("Open Mirror — 7-Day Usability Kill-Criterion Report")
    print(f"Log path          : {rep.log_path}")
    print(f"Verdict           : {rep.verdict}")
    print(f"Reason            : {rep.reason}")
    print(f"Entries / Days    : {rep.total_entries} entries across {rep.distinct_days} distinct day(s)")
    print(
        f"Kept on / Off     : {rep.kept_on_count} kept on / {rep.turned_off_count} turned off "
        f"(retention={rep.retention_rate:.1%})"
    )
    print(f"Mode split        : compact={rep.compact_count}, deep={rep.deep_count}")
    print(
        f"Avg OPEN_LOCUS    : {rep.avg_open_locus:.2f} | Avg compact flags: {rep.avg_compact_flags:.2f} "
        f"| Helped: {rep.helped_count} | Too verbose: {rep.too_verbose_count}"
    )
    if rep.unmapped_edges:
        print(f"Unmapped edges    : {', '.join(rep.unmapped_edges)}")
    print(f"Firewalls         : {rep.overall_certification} | {rep.normative_stance}")
    return 0


def _cmd_grow_candidates(args: argparse.Namespace) -> int:
    res = mirror_grow_candidates(
        args.log_path,
        min_occurrences=args.min_occurrences,
        strict=bool(args.strict),
    )
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0

    print("Open Mirror — Honest 验 -> 名 CalibratedEdge [S2] Candidate Growth")
    print(
        f"Records / Unmapped: {res['total_records_read']} total / {res['unmapped_edge_records']} unmapped_edge "
        f"| Candidates: {res['candidate_count']} | Rejected: {res['rejected_count']} | Engine: {res.get('engine')}"
    )
    for cand in res["candidates"]:
        scope = cand.get("horizon_guard", {}).get("scope", "")
        print(
            f"  - [3阶 S2 | count={cand.get('observation_count', 1)}] "
            f"{cand['node_name']} -> {cand['target_struct_node']} @ {scope} "
            f"(sha={cand['provenance_sha256'][:12]}..., outside_dcert=True, mutates_s1=False)"
        )
    for rej in res["rejected_records"]:
        print(f"  - [REJECTED | {rej['error_code']}] record #{rej['record_index']}: {rej['detail']}")
    print(f"Firewalls         : {res['overall_certification']} | {res['normative_stance']}")
    return 0


def _cmd_verify_golden(args: argparse.Namespace) -> int:
    res = verify_mirror_golden_vectors(
        golden_path=args.golden_path,
        use_wasm=bool(args.wasm),
        wasm_path=args.wasm_path,
        analyze_fn=analyze_exchange,
    )
    res["overall_certification"] = CERTIFICATION_FIREWALL
    res["normative_stance"] = NORMATIVE_FIREWALL
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(
            f"[Open Mirror Golden Verify] passed={res['passed']}/{res['checked']} "
            f"failed={res['failed']} engine={res.get('wasm_verifier', {}).get('engine', 'stdlib_fallback')}"
        )
        for row in res.get("results", []):
            status_lbl = "PASS" if row["passed"] else "FAIL"
            extra = f" ({'; '.join(row['mismatches'])})" if row.get("mismatches") else ""
            print(f"  - [{status_lbl}] {row['id']}: status={row.get('actual_status')}{extra}")
        print(f"Firewalls: 验 ⊭ {CERTIFICATION_FIREWALL} | 独 ⊭ {NORMATIVE_FIREWALL}")
    return 0 if (res.get("available") and res.get("failed", 0) == 0) else 1


def _cmd_audit_claim(args: argparse.Namespace) -> int:
    claim = args.claim
    if claim == "-":
        claim = sys.stdin.read()
    elif claim is None and not sys.stdin.isatty():
        claim = sys.stdin.read()
    if claim is None or not claim.strip():
        raise ValueError("--claim is required (or pass '-' / pipe text via stdin)")

    evidence = _parse_context_arg(args.evidence)
    physical_scope = _parse_context_arg(args.physical_scope)
    res = audit_ai_claim(
        claim=claim,
        evidence=evidence,
        sorry_count=args.sorry_count,
        line_count=args.line_count,
        independent_checker=args.independent_checker,
        physical_scope=physical_scope,
        mode=args.mode,
    )
    if args.as_json:
        print(json.dumps(res.to_dict(), ensure_ascii=False, indent=2))
        return 0
    use_card = args.card or args.mode == "compact"
    print(format_compact_card(res) if use_card else format_claim_audit_text(res))
    return 0


def _cmd_thermometer(args: argparse.Namespace) -> int:
    if args.demo or (args.input_json is None and sys.stdin.isatty()):
        spec = builtin_demo_spec()
    elif args.input_json == "-" or (args.input_json is None and not sys.stdin.isatty()):
        raw = sys.stdin.read()
        spec = json.loads(raw)
    else:
        raw = Path(args.input_json).read_text(encoding="utf-8")
        spec = json.loads(raw)
    if not isinstance(spec, dict):
        raise ValueError("Thermometer specification must be a JSON object")
    res = evaluate_thermometer_spec(spec)
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0
    print(format_thermometer_card(res))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "demo":
            return _cmd_demo(args)
        if args.command == "reflect":
            return _cmd_reflect(args)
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
        if args.command == "grow-candidates":
            return _cmd_grow_candidates(args)
        if args.command == "verify-golden":
            return _cmd_verify_golden(args)
        if args.command == "audit-claim":
            return _cmd_audit_claim(args)
        if args.command == "thermometer":
            return _cmd_thermometer(args)
    except (ValueError, KeyError, FileNotFoundError, json.JSONDecodeError, ProviderConfigError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    return 0
