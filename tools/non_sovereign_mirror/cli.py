"""Command-line interface for Non-Sovereign Mirror (一体之器 · 无执宰互镜)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Sequence

from .mirror_core import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    VALID_MODES,
    VALID_PROVIDERS,
    ProviderConfigError,
    analyze_exchange,
    append_audit_log,
    compute_seven_day_report,
    format_reflection_text,
    get_scenario,
    reflect_with_provider,
)
from .web_ui import serve_forever, validate_loopback_host


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="non_sovereign_mirror",
        description="一体之器 · 无执宰互镜 (Non-Sovereign Mirror) — local-first human-AI mirror.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # demo
    p_demo = sub.add_parser("demo", help="Run built-in offline scenarios (zero network).")
    p_demo.add_argument(
        "--scenario",
        default="all",
        help="Scenario ID or 'all' (default: all).",
    )
    p_demo.add_argument("--mode", choices=VALID_MODES, default="compact")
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
        help="Optional JSON file (or '-' for stdin) with {prompt, draft_response, context}.",
    )
    p_reflect.add_argument("--mode", choices=VALID_MODES, default="compact")
    p_reflect.add_argument("--provider", choices=VALID_PROVIDERS, default="offline")
    p_reflect.add_argument("--model", default=None)
    p_reflect.add_argument("--log", default=None, help="Opt-in local JSONL audit log path.")
    p_reflect.add_argument(
        "--turned-off",
        action="store_true",
        help="Record user_kept_on=false in --log to track fatigue.",
    )
    p_reflect.add_argument("--json", action="store_true", dest="as_json")

    # chat
    p_chat = sub.add_parser("chat", help="Interactive local mirror loop.")
    p_chat.add_argument("--mode", choices=VALID_MODES, default="compact")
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

    return parser


def _parse_context_arg(raw_ctx: str | None) -> str | dict | None:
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

    print("一体之器 · 无执宰互镜 (Non-Sovereign Mirror) — Offline Demo")
    print("=" * 72)
    for sc, refl in results:
        print(f"\n### {sc.title_zh} / {sc.title_en} [{sc.scenario_id}]")
        print(f"Prompt: {sc.prompt}")
        print(f"Draft : {sc.draft_response}")
        print("")
        print(format_reflection_text(refl))
        print("-" * 72)
    return 0


def _cmd_reflect(args: argparse.Namespace) -> int:
    prompt = args.prompt
    draft = args.draft
    context = _parse_context_arg(args.context)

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
    print(format_reflection_text(refl))
    return 0


def _cmd_chat(args: argparse.Namespace) -> int:
    mode = args.mode
    print("一体之器 · 无执宰互镜 (Non-Sovereign Mirror) — Interactive Chat")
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
        print("\n" + format_reflection_text(refl))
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

    print("Non-Sovereign Mirror — 7-Day Usability Kill-Criterion Report")
    print(f"Log path          : {rep.log_path}")
    print(f"Verdict           : {rep.verdict}")
    print(f"Reason            : {rep.reason}")
    print(f"Entries / Days    : {rep.total_entries} entries across {rep.distinct_days} distinct day(s)")
    print(
        f"Kept on / Off     : {rep.kept_on_count} kept on / {rep.turned_off_count} turned off "
        f"(retention={rep.retention_rate:.1%})"
    )
    print(f"Mode split        : compact={rep.compact_count}, deep={rep.deep_count}")
    print(f"Avg OPEN_LOCUS    : {rep.avg_open_locus:.2f} | Avg compact flags: {rep.avg_compact_flags:.2f}")
    print(f"Firewalls         : {rep.overall_certification} | {rep.normative_stance}")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "demo":
            return _cmd_demo(args)
        if args.command == "reflect":
            return _cmd_reflect(args)
        if args.command == "chat":
            return _cmd_chat(args)
        if args.command == "serve":
            return _cmd_serve(args)
        if args.command == "report":
            return _cmd_report(args)
    except (ValueError, KeyError, FileNotFoundError, ProviderConfigError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    return 0
