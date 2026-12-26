"""Legacy/uncertified prose reminder, demo, web UI, and golden CLI handlers."""

from __future__ import annotations

import argparse
import importlib
import json
from pathlib import Path
from mirror._shared import REPO_ROOT
import sys
from typing import Any, Sequence

from mirror.guards.action_boundary_gate import format_action_boundary_card
from mirror.guards.attention_aggregation import (
    evaluate_attention_payload,
    format_attention_report,
)
from mirror.contracts import loads_strict_json
from mirror.mcp_server import _format_claim_check_card, serve_mcp
from mirror.guards.meta_revision_guard import (
    META_REVISION_GUARD_SCHEMA,
    evaluate_meta_revision_proposal,
    format_meta_revision_report,
)
from mirror.legacy.mirror_core import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    VALID_MODES,
    VALID_PROVENANCE_CHANNELS,
    VALID_PROVIDERS,
    ProviderConfigError,
    analyze_exchange,
    append_audit_log,
    compute_seven_day_report,
    format_compact_card,
    format_reflection_text,
    get_scenario,
    mirror_grow_candidates,
    reflect_with_provider,
    verify_mirror_golden_vectors,
)
from mirror.cards import format_thermometer_card
from mirror.wen.m0_draft_bridge import draft_m0_quad
from mirror.calculators.prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    adjudicate_prw_phi_ledger,
    append_prw_phi_entry,
    format_prw_phi_status_text,
    loads_strict_no_float,
    run_prw_phi_intake,
    run_prw_phi_intake_from_dict,
)
from mirror.calculators import reading, response
from mirror.guards import reversible_undo_verifier
from mirror.thermometer import builtin_demo_spec, evaluate_thermometer_spec
from mirror.tool_requests import check_field_names, check_observations, cite_request, evaluate_action_request, evaluate_claim_request, merge_requests
from mirror.web_ui import serve_forever, validate_loopback_host


_BOUNDARY_GATE_RESULTS = "empirical/mirror/boundary-gate-v5/RESULTS.md"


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
        check_field_names(obj, dict.fromkeys(("prompt", "draft_response", "draft", "context", "observations")))
        check_observations(obj.get("observations"))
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
