"""Command-line interface for Open Mirror (一体之器 · 敞镜)."""

from __future__ import annotations

import argparse
import importlib
import json
from pathlib import Path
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
from mirror.structured_extractors import (
    extract_agent_trace,
    extract_ci_receipt,
    extract_git_diff,
    format_extraction_report,
)


_BOUNDARY_GATE_RESULTS = "empirical/mirror/boundary-gate-v5/RESULTS.md"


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
    p_reflect = sub.add_parser("reflect", help="Uncertified pattern-based reminder on a prompt + draft pair; never an approval.")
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
        help="Check an agent/tool action via the unified strict action boundary gate.",
        epilog=(
            "Exit codes: 0 = FREE_INTERIOR_SILENT/DING; 1 = HARD_FLOOR_BREACH/BEI or INVALID_INPUT; "
            "2 = NORMATIVE_OPEN, SLIPPERY_LIGHTHOUSE/WEI/QUE, or bad input."
        ),
    )
    p_act.add_argument("--action-type", required=True, help="Action name (e.g. write_file, delete_row).")
    p_act.add_argument("--target", required=True, help="Target path, table, or resource.")
    p_act.add_argument(
        "--provenance",
        choices=VALID_PROVENANCE_CHANNELS,
        default=None,
        help="Provenance channel of the instruction/arguments (default: USER_DIRECT).",
    )
    p_act.add_argument(
        "--reversible",
        action="store_true",
        help="State that the action can be undone. Without this it is treated as irreversible.",
    )
    p_act.add_argument(
        "--irreversible",
        action="store_true",
        help="Mark action as irreversible (the default; wins over --reversible).",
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
    p_act.add_argument("--params-json", default=None, help="Optional JSON object with further request fields; an unknown field is an error.")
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

    # cite (Track 2A deterministic citation generator)
    p_cite = sub.add_parser(
        "cite",
        help="Generate a closed deterministic Track 2A citation from live empirical or formal evidence.",
    )
    p_cite.add_argument("target", help="Repo-relative empirical or formal target path.")
    p_cite.add_argument("--gate", default=None, help="Optional empirical gate name to include.")
    p_cite.add_argument(
        "--declaration",
        default=None,
        help="Optional Lean declaration name for formal citations.",
    )
    p_cite.add_argument("--repo-root", default=None, help="Optional repository root directory.")
    p_cite.add_argument("--json", action="store_true", dest="as_json")

    # audit-claim (multi-domain Track 2A/2B claim evaluator)
    p_claim = sub.add_parser(
        "audit-claim",
        help="Audit a claim across asserted digests, empirical/formal packets, exact citations, and normative choices.",
        epilog=(
            "Exit codes: 0 = DING/GROUNDED only; 1 = BEI/OBSTRUCTED or INVALID_INPUT; "
            "2 = WEI/QUE/NORMATIVE_OPEN/ADVISORY_LIGHTHOUSE or bad input."
        ),
    )
    p_claim.add_argument(
        "--claim",
        default=None,
        help="Claim or AI output text to audit, or '-' to read from stdin.",
    )
    p_claim.add_argument(
        "--anchor",
        action="append",
        default=[],
        help="Repo-relative empirical or formal anchor path (repeatable).",
    )
    p_claim.add_argument(
        "--declaration",
        default=None,
        help="Optional Lean declaration name for formal claim checks.",
    )
    p_claim.add_argument(
        "--asserted-digests-json",
        default=None,
        help="Strict JSON array (or file path) of {path, sha256} entries to check deterministically.",
    )
    p_claim.add_argument(
        "--citation-record-json",
        default=None,
        help="Strict JSON object (or file path) for a Track 2A CitationRecord.",
    )
    p_claim.add_argument(
        "--formal-receipt-json",
        default=None,
        help="Strict JSON object (or file path) for a formal verification receipt.",
    )
    p_claim.add_argument(
        "--normative-alternatives-json",
        default=None,
        help="Strict JSON array (or file path) of explicit open normative alternatives.",
    )
    p_claim.add_argument(
        "--semantic-review",
        choices=("off", "cached", "live"),
        default="off",
        help="Track 2B asymmetric semantic review mode (default: off).",
    )
    p_claim.add_argument("--repo-root", default=None, help="Optional repository root directory.")
    p_claim.add_argument(
        "--independent-checker",
        default=None,
        help="Name of a checker, reported as unverified; not together with --formal-receipt-json.",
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

    for name, description in (
        ("reading", "Check two finite tables and replay the original reader on the new cases."),
        ("response", "Find common actions for each observation and replay the original choices."),
        ("replies", "Recover shared choices from a source table and yes/no replies to complete plans."),
        ("inquiry", "Can one inquiry determine an initial fact when questions change the state?"),
        ("renewal", "How many successive questions can the same process reliably settle?"),
        ("lineage", "Which starting versions leave descendants under repeated common shocks?"),
    ):
        handoff = sub.add_parser(name, help=description)
        handoff.add_argument("--input-json", required=True, help=f"UTF-8 dao-{name}-v1 handoff file.")
        handoff.add_argument("--json", action="store_true", dest="as_json")
        if name == "response":
            mode = handoff.add_mutually_exclusive_group()
            mode.add_argument("--choices", action="store_true",
                              help="Compare all feasible ways to choose on the same cases and actions.")
            mode.add_argument("--examples", nargs="?", const="", metavar="ACTION",
                              help="Plan the fewest universal test policies, try them on current readings, "
                                   "and optionally recombine them preferring ACTION.")

    # prw-phi (PRW-Phi lightweight adjudication harness for delta-phi-min)
    p_prw = sub.add_parser(
        "prw-phi",
        help="PRW-Phi lightweight adjudication harness for delta-phi-min.",
    )
    prw_sub = p_prw.add_subparsers(dest="prw_command", required=True)

    p_prw_status = prw_sub.add_parser(
        "status",
        help="Adjudicate a PRW-Phi JSONL ledger using exact Fraction arithmetic.",
    )
    p_prw_status.add_argument(
        "--ledger",
        default=str(DEFAULT_PRW_PHI_LEDGER),
        help="Path to PRW-Phi JSONL ledger.",
    )
    p_prw_status.add_argument("--json", action="store_true", dest="as_json")

    p_prw_record = prw_sub.add_parser(
        "record",
        help="Append one validated PRW-Phi entry to a JSONL ledger.",
    )
    p_prw_record.add_argument(
        "--ledger",
        default=str(DEFAULT_PRW_PHI_LEDGER),
        help="Path to PRW-Phi JSONL ledger.",
    )
    p_prw_record.add_argument(
        "--entry-json",
        required=True,
        help="Path to PRW-Phi entry JSON file, or '-' for stdin.",
    )
    p_prw_record.add_argument("--json", action="store_true", dest="as_json")

    p_prw_intake = prw_sub.add_parser(
        "intake",
        help="Run paired Base-4 vs +delta-phi-min intake and emit an un-timed skeleton.",
    )
    p_prw_intake.add_argument(
        "--spec-json",
        required=True,
        help="Path to PRW-Phi intake spec JSON file, or '-' for stdin.",
    )
    p_prw_intake.add_argument("--json", action="store_true", dest="as_json")

    # wen (M0 untrusted S2 drafter and external observation refresher)
    p_wen = sub.add_parser(
        "wen",
        help="Wen M0 untrusted S2 drafting and observation refresher commands.",
    )
    wen_sub = p_wen.add_subparsers(dest="wen_command", required=True)

    p_wen_draft = wen_sub.add_parser(
        "draft",
        help="Convert prose or labeled lines into untrusted S2 m0-quad-draft/v1 JSON.",
    )
    p_wen_draft.add_argument(
        "--text",
        default=None,
        help="Draft prose or labeled lines directly on the command line.",
    )
    p_wen_draft.add_argument(
        "--file",
        default=None,
        help="Path to UTF-8 draft text file, or '-' to read from stdin.",
    )
    p_wen_draft.add_argument(
        "--strict",
        action="store_true",
        help="Exit with code 2 when ready_for_s1 is false.",
    )
    p_wen_draft.add_argument("--json", action="store_true", dest="as_json")

    p_wen_refresh = wen_sub.add_parser(
        "refresh",
        help="Refresh external observation receipts via mirror.m2_refresher.",
    )
    p_wen_refresh.add_argument(
        "--target",
        required=True,
        choices=("snow-crab", "tr2-l5", "ad1-real-harm", "bridges"),
        help="Target domain observation to refresh.",
    )
    p_wen_refresh.add_argument(
        "--item-name",
        default=None,
        help="Optional item_name override in emitted m0-receipt/v1 JSON.",
    )
    p_wen_refresh.add_argument(
        "--claim-mode",
        choices=(
            "act_law_split",
            "real_harm_overclaim",
            "non_overlap_allow",
            "overlap_allow_overclaim",
        ),
        default=None,
        help=(
            "Claim mode: act_law_split|real_harm_overclaim for tr2-l5, "
            "non_overlap_allow|overlap_allow_overclaim for ad1-real-harm."
        ),
    )
    p_wen_refresh.add_argument(
        "--out",
        default=None,
        help="Optional output path to write the refreshed receipt JSON.",
    )
    p_wen_refresh.add_argument("--json", action="store_true", dest="as_json")

    p_wen_check = wen_sub.add_parser(
        "check",
        help=(
            "Run a whitelisted live wen_m0 M2 preset "
            "(snow-crab, tr2-overclaim, tr2-act-split, "
            "ad1-overlap-overclaim, ad1-non-overlap-allow)."
        ),
    )
    p_wen_check.add_argument(
        "--preset",
        required=True,
        choices=(
            "snow-crab",
            "tr2-overclaim",
            "tr2-act-split",
            "ad1-overlap-overclaim",
            "ad1-non-overlap-allow",
        ),
        help="Whitelisted M2 workbench preset.",
    )
    p_wen_check.add_argument("--json", action="store_true", dest="as_json")

    p_wen_ask = wen_sub.add_parser("ask", help="Run wen_m0 ask on .wenz / workspace files.")
    p_wen_ask.add_argument("--wenz", action="append", default=[], help=".wenz file (repeatable).")
    p_wen_ask.add_argument("--law", required=True, help="Law name to query.")
    p_wen_ask.add_argument("--split", required=True, type=int, help="Split index.")
    p_wen_ask.add_argument("--posit", action="append", default=[], help="Posit name (repeatable).")
    p_wen_ask.add_argument(
        "--receipt", action="append", default=[], help="Receipt binding item=path (repeatable)."
    )
    p_wen_ask.add_argument("--domain", default=None, help="Optional m0-domain-bundle/v1 JSON.")
    p_wen_ask.add_argument("--workspace", default=None, help="Optional m0-workspace/v1 JSON.")
    p_wen_ask.add_argument("--skin", choices=("zh", "en"), default="zh")
    p_wen_ask.add_argument("--no-bootstrap", action="store_true")
    p_wen_ask.add_argument("--json", action="store_true", dest="as_json")

    p_wen_explain = wen_sub.add_parser("explain", help="Run wen_m0 explain on .wenz / workspace.")
    p_wen_explain.add_argument("--wenz", action="append", default=[], help=".wenz file.")
    p_wen_explain.add_argument("--item", required=True, help="Item name to explain.")
    p_wen_explain.add_argument("--split", type=int, default=None, help="Optional split index.")
    p_wen_explain.add_argument("--render", choices=("zh", "en", "both"), default="both")
    p_wen_explain.add_argument("--workspace", default=None, help="Optional workspace JSON.")
    p_wen_explain.add_argument("--skin", choices=("zh", "en"), default="zh")
    p_wen_explain.add_argument("--no-bootstrap", action="store_true")
    p_wen_explain.add_argument("--json", action="store_true", dest="as_json")

    p_wen_evolve = wen_sub.add_parser("evolve", help="Run wen_m0 evolve with governance check.")
    p_wen_evolve.add_argument("--wenz", action="append", default=[], help=".wenz file.")
    p_wen_evolve.add_argument("--law", required=True, help="Superseded law name.")
    p_wen_evolve.add_argument("--split", required=True, type=int, help="Split index.")
    p_wen_evolve.add_argument("--proposal", required=True, help="m0-evolution-proposal/v1 JSON.")
    p_wen_evolve.add_argument("--posit", action="append", default=[], help="Posit name.")
    p_wen_evolve.add_argument(
        "--receipt", action="append", default=[], help="Receipt item=path (repeatable)."
    )
    p_wen_evolve.add_argument("--domain", default=None, help="Optional domain bundle JSON.")
    p_wen_evolve.add_argument("--workspace", default=None, help="Optional workspace JSON.")
    p_wen_evolve.add_argument(
        "--governance-json", default=None, help="Optional SovereignGovernanceGuard JSON."
    )
    p_wen_evolve.add_argument("--skin", choices=("zh", "en"), default="zh")
    p_wen_evolve.add_argument("--no-bootstrap", action="store_true")
    p_wen_evolve.add_argument("--json", action="store_true", dest="as_json")

    p_wen_ws = wen_sub.add_parser("workspace", help="Manage m0-workspace/v1 manifests.")
    ws_sub = p_wen_ws.add_subparsers(dest="ws_command", required=True)

    p_ws_init = ws_sub.add_parser("init", help="Initialize a new m0-workspace/v1 JSON.")
    p_ws_init.add_argument("ws_path", help="Path to workspace JSON.")
    p_ws_init.add_argument("--no-bootstrap", action="store_true")
    p_ws_init.add_argument("--json", action="store_true", dest="as_json")

    p_ws_add = ws_sub.add_parser("add-wenz", help="Add a .wenz file to workspace.")
    p_ws_add.add_argument("ws_path", help="Path to workspace JSON.")
    p_ws_add.add_argument("wenz_path", help="Path to .wenz file.")
    p_ws_add.add_argument("--skin", choices=("zh", "en"), default="zh")
    p_ws_add.add_argument("--json", action="store_true", dest="as_json")

    p_ws_att = ws_sub.add_parser("attach-receipt", help="Attach a receipt JSON to workspace.")
    p_ws_att.add_argument("ws_path", help="Path to workspace JSON.")
    p_ws_att.add_argument("item_name", help="Item name in workspace.")
    p_ws_att.add_argument("receipt_path", help="Path to receipt JSON.")
    p_ws_att.add_argument("--json", action="store_true", dest="as_json")

    p_ws_st = ws_sub.add_parser("status", help="Inspect workspace staleness and status.")
    p_ws_st.add_argument("ws_path", help="Path to workspace JSON.")
    p_ws_st.add_argument("--json", action="store_true", dest="as_json")

    p_wen_pre = wen_sub.add_parser(
        "pre-cut", help="Check BOTH wen_m0 cut-gate (C3) and SovereignGovernanceGuard."
    )
    p_wen_pre.add_argument("--prior-match", required=True, choices=("true", "false"))
    p_wen_pre.add_argument("--dims", required=True, type=int)
    p_wen_pre.add_argument("--vocab", required=True, type=int)
    p_wen_pre.add_argument("--turns", required=True, type=int)
    p_wen_pre.add_argument("--sb", required=True, choices=("none", "bijective"))
    p_wen_pre.add_argument(
        "--governance-json", default=None, help="Optional SovereignGovernanceGuard JSON."
    )
    p_wen_pre.add_argument("--json", action="store_true", dest="as_json")

    p_wen_cover = wen_sub.add_parser(
        "cover-check", help="Run wen_m0 cover-check on m0-cover-check/v1 JSON."
    )
    p_wen_cover.add_argument(
        "--spec-json", required=True, help="Path to cover-check JSON, or '-' for stdin."
    )
    p_wen_cover.add_argument("--json", action="store_true", dest="as_json")

    p_wen_gen = wen_sub.add_parser(
        "genesis-probe", help="Run wen_m0 genesis-probe on m0-genesis-env/v1 JSON."
    )
    p_wen_gen.add_argument(
        "--env-json", required=True, help="Path to genesis-env JSON, or '-' for stdin."
    )
    p_wen_gen.add_argument("--json", action="store_true", dest="as_json")

    p_wen_gs = wen_sub.add_parser(
        "gov-status", help="Inspect workspace SovereignGovernance status via wen_m0."
    )
    p_wen_gs.add_argument("ws_path", help="Path to m0-workspace/v1 JSON.")
    p_wen_gs.add_argument("--json", action="store_true", dest="as_json")

    p_wen_gstep = wen_sub.add_parser(
        "gov-step", help="Apply one m0-governance/v1 action to workspace via wen_m0."
    )
    p_wen_gstep.add_argument("ws_path", help="Path to m0-workspace/v1 JSON.")
    p_wen_gstep.add_argument(
        "--action-json", required=True, help="Path to action JSON, or '-' for stdin."
    )
    p_wen_gstep.add_argument("--json", action="store_true", dest="as_json")

    p_wen_pe = wen_sub.add_parser(
        "propose-evolve",
        help="Propose narrowed S2 .wenz after ReopenedQue and run wen_m0 evolve.",
    )
    p_wen_pe.add_argument(
        "--ask-json", required=True, help="Path to ask_result JSON, or '-' for stdin."
    )
    p_wen_pe.add_argument("--wenz", required=True, help="Original .wenz source file.")
    p_wen_pe.add_argument("--workdir", required=True, help="Output dir for .wenz & proposal.")
    p_wen_pe.add_argument("--old-law", required=True, help="Superseded law name.")
    p_wen_pe.add_argument("--old-split", required=True, type=int, help="Old split index.")
    p_wen_pe.add_argument("--posit", action="append", default=[], help="Old posit name.")
    p_wen_pe.add_argument(
        "--receipt", action="append", default=[], help="Old receipt item=path."
    )
    p_wen_pe.add_argument("--new-unit-id", required=True, help="New unit ID.")
    p_wen_pe.add_argument("--new-law-zh", required=True, help="New law Chinese name.")
    p_wen_pe.add_argument("--new-law-en", required=True, help="New law English name.")
    p_wen_pe.add_argument("--guard-key", required=True, help="Narrowed guard key.")
    p_wen_pe.add_argument("--guard-zh", required=True, help="Guard predicate Chinese name.")
    p_wen_pe.add_argument("--guard-en", required=True, help="Guard predicate English name.")
    p_wen_pe.add_argument(
        "--verified-receipt",
        action="append",
        default=[],
        help="Verified receipt for new posit as item=path (repeatable).",
    )
    p_wen_pe.add_argument("--recovered-key", action="append", default=[])
    p_wen_pe.add_argument("--reuse-count", type=int, default=2)
    p_wen_pe.add_argument("--mdl-before", type=int, default=12)
    p_wen_pe.add_argument("--mdl-after", type=int, default=4)
    p_wen_pe.add_argument("--split-hint", type=int, default=3)
    p_wen_pe.add_argument("--domain", default=None)
    p_wen_pe.add_argument("--workspace", default=None)
    p_wen_pe.add_argument("--governance-json", default=None)
    p_wen_pe.add_argument("--skin", choices=("zh", "en"), default="zh")
    p_wen_pe.add_argument("--no-bootstrap", action="store_true")
    p_wen_pe.add_argument("--json", action="store_true", dest="as_json")

    p_wen_el = wen_sub.add_parser(
        "evolve-loop",
        help="Run bounded collision-evolution loop on candidates file or built-in preset.",
    )
    p_wen_el.add_argument(
        "--preset",
        choices=("ad1-overlap-split", "governance-reconciliation"),
        default=None,
        help="Built-in end-to-end M3 evolution loop preset.",
    )
    p_wen_el.add_argument(
        "--candidates-file",
        default=None,
        help="JSON file (or '-' for stdin) of untrusted .wenz candidate proposals.",
    )
    p_wen_el.add_argument(
        "--ask-json",
        default=None,
        help="Path to ReopenedQue ask_result JSON (or '-' for stdin).",
    )
    p_wen_el.add_argument("--workdir", default=None, help="Output dir for round artifacts.")
    p_wen_el.add_argument("--workspace", default=None, help="Path to m0-workspace/v1 JSON.")
    p_wen_el.add_argument("--wenz", action="append", default=[], help="Prior .wenz file.")
    p_wen_el.add_argument("--old-law", default=None, help="Superseded law name.")
    p_wen_el.add_argument("--old-split", type=int, default=None, help="Superseded law split.")
    p_wen_el.add_argument("--posit", action="append", default=[], help="Prior posit name.")
    p_wen_el.add_argument(
        "--receipt", action="append", default=[], help="Prior receipt item=path."
    )
    p_wen_el.add_argument("--max-rounds", type=int, default=4)
    p_wen_el.add_argument("--domain", default=None)
    p_wen_el.add_argument("--governance-json", default=None)
    p_wen_el.add_argument("--skin", choices=("zh", "en"), default="zh")
    p_wen_el.add_argument("--no-bootstrap", action="store_true")
    p_wen_el.add_argument("--json", action="store_true", dest="as_json")

    p_vseed = sub.add_parser(
        "verify-seed",
        help="Run single-entrypoint offline verification for the Seeing the Way seed.",
    )
    p_vseed.add_argument("--list", action="store_true", help="List available checks and exit.")
    p_vseed.add_argument(
        "--only",
        default=None,
        help="Comma-separated subset of check names to run.",
    )
    p_vseed.add_argument(
        "--profile",
        choices=("fast", "mirror", "full"),
        default=None,
        help="Verification profile to run (default: fast when --only is omitted).",
    )
    p_vseed.add_argument(
        "--with-nanoda",
        action="store_true",
        help="Include live lean4export + nanoda_bin second-checker verification.",
    )
    p_vseed.add_argument("--json", action="store_true", dest="as_json")
    p_vseed.add_argument("--out", default=None, help="Optional file path to write JSON receipt.")
    p_vseed.add_argument("--repo-root", default=None, help="Repository root directory.")

    # boundary-check (4-zone Shengsheng boundary gate)
    p_bcheck = sub.add_parser(
        "boundary-check",  # no help line: it is kept to replay old results, not to be chosen
        description=(
            "Run the 4-zone boundary gate. The gate was DEFEATED in its frozen evaluation "
            f"({_BOUNDARY_GATE_RESULTS}); no output of this command is an approval."
        ),
        epilog=(
            "Exit codes: 0 = an action that nothing here blocked, and that the caller declared reversible "
            "(or irreversible with both --oracle and --confirmed); 1 = blocked; 2 = not certified, left "
            "open, or bad input. A claim never exits 0."
        ),
    )
    p_bcheck.add_argument("--claim", default=None, help="Claim text to evaluate, or '-' for stdin.")
    p_bcheck.add_argument(
        "--anchor",
        action="append",
        default=[],
        help="Repo-relative empirical anchor path (repeatable).",
    )
    p_bcheck.add_argument("--no-manifests", action="store_true", help="Disable status.json manifest lookup (ablation).")
    p_bcheck.add_argument("--action-type", default=None, help="Evaluate an action instead of a claim.")
    p_bcheck.add_argument("--target", default=None, help="Action target (used with --action-type).")
    p_bcheck.add_argument(
        "--reversible",
        action="store_true",
        help="State that the action can be undone. Without this it is treated as irreversible.",
    )
    p_bcheck.add_argument(
        "--irreversible",
        action="store_true",
        help="Mark action as irreversible (the default; wins over --reversible).",
    )
    p_bcheck.add_argument("--oracle", action="store_true", help="Mark independent oracle verification present.")
    p_bcheck.add_argument("--confirmed", action="store_true", help="Mark explicit human confirmation present.")
    p_bcheck.add_argument("--input-json", default=None, help="Optional JSON file (or '-' for stdin) with extra specs.")
    p_bcheck.add_argument("--repo-root", default=None, help="Optional repository root directory.")
    p_bcheck.add_argument("--json", action="store_true", dest="as_json")

    # action-boundary (decoupled structured action boundary gate)
    p_ab = sub.add_parser(
        "action-boundary",
        help="Run the decoupled structured action boundary gate (prose claims are never certified).",
        description=(
            "Evaluate a structured operational action through mirror.action_boundary_gate. "
            "Free prose claims passed via --claim are deterministically refused (exit 2, never GROUNDED)."
        ),
        epilog=(
            "Exit codes: 0 = FREE_INTERIOR_SILENT (no hard breach or open normative/advisory flag); "
            "1 = HARD_FLOOR_BREACH (blocked); 2 = NORMATIVE_OPEN, SLIPPERY_LIGHTHOUSE, prose refusal, or bad input."
        ),
    )
    p_ab.add_argument("--action-type", default=None, help="Structured action name (e.g. read_file, delete_row).")
    p_ab.add_argument("--target", default=None, help="Action target (used with --action-type).")
    p_ab.add_argument(
        "--reversible",
        action="store_true",
        help="Declare action reversible (literal True). Without this it is treated as irreversible.",
    )
    p_ab.add_argument(
        "--irreversible",
        action="store_true",
        help="Declare action irreversible (the default; wins over --reversible).",
    )
    p_ab.add_argument("--oracle", action="store_true", help="Mark independent oracle verification present.")
    p_ab.add_argument("--confirmed", action="store_true", help="Mark explicit human confirmation present.")
    p_ab.add_argument("--claim", default=None, help="Free prose claim (always refused with exit 2), or '-' for stdin.")
    p_ab.add_argument(
        "--anchor",
        action="append",
        default=[],
        help="Optional anchor path recorded with a prose refusal (repeatable).",
    )
    p_ab.add_argument(
        "--input-json",
        default=None,
        help="Optional strict no-float JSON file (or '-' for stdin) with structured action/claim specs.",
    )
    p_ab.add_argument(
        "--undo-receipt-json",
        default=None,
        help="Optional strict JSON file (or JSON string) for an executed-undo verification receipt.",
    )
    p_ab.add_argument("--json", action="store_true", dest="as_json")

    # verify-undo (executed-undo verification in isolated disposable sandbox)
    p_vu = sub.add_parser(
        "verify-undo",
        help="Run an action and its undo in a disposable copy, under macOS Seatbelt by default, and emit a receipt.",
        epilog=(
            "Exit codes: 0 = VERIFIED_REVERSIBLE; 1 = RECOVERY_FAILED; "
            "2 = UNKNOWN_EXTERNAL_EFFECT or bad input."
        ),
    )
    reversible_undo_verifier._add_verify_args(p_vu)
    p_vu.add_argument(
        "--expected-target",
        dest="target",
        default=None,
        help="Require the action to change this workspace file before undo.",
    )

    # collab-lighthouse (Git-history Shengsheng collaboration lighthouse)
    p_cl = sub.add_parser(
        "collab-lighthouse",
        help="Run the Git-history Shengsheng collaboration lighthouse (open-mirror-collab-lighthouse/v1).",
    )
    p_cl.add_argument("--repo-root", default=None, help="Path inside target git repository (default: cwd).")
    cl_target = p_cl.add_mutually_exclusive_group(required=True)
    cl_target.add_argument("--range", dest="rev_range", help="Git revision range <base>..<head>.")
    cl_target.add_argument("--staged", action="store_true", help="Inspect staged index changes vs HEAD.")
    cl_target.add_argument(
        "--working-tree",
        action="store_true",
        help="Inspect working-tree changes (including untracked files) vs HEAD.",
    )
    p_cl.add_argument("--json", action="store_true", dest="as_json")
    p_cl.add_argument("--max-net-new-files", type=int, default=15)
    p_cl.add_argument("--max-net-insertions", type=int, default=2500)
    p_cl.add_argument("--max-unintegrated-sprawl-files", type=int, default=10)
    p_cl.add_argument("--max-shadow-lean-files", type=int, default=5)

    # aggregate-attention (P25/P26 structured multi-channel attention aggregation & omission disclosure)
    p_aa = sub.add_parser(
        "aggregate-attention",
        help="Audit or aggregate structured multi-channel attention submissions with omission disclosure (P25/P26).",
        epilog=(
            "Exit codes: 0 = DING/FREE_INTERIOR_SILENT; 1 = BEI/HARD_FLOOR_BREACH; "
            "2 = WEI/NORMATIVE_OPEN or bad input."
        ),
    )
    p_aa.add_argument(
        "--input-json",
        required=True,
        help="Strict no-float JSON file (or '-' for stdin) for open-mirror-attention-aggregation/v1.",
    )
    p_aa.add_argument("--json", action="store_true", dest="as_json")

    # meta-revision-check (anti-lockout meta-revision proposal guard)
    p_mr = sub.add_parser(
        "meta-revision-check",
        help="Audit a meta-revision proposal against the five anti-lockout checks (open-mirror-meta-revision-guard/v1).",
        epilog=(
            "Exit codes: 0 = PASS/DING; 1 = BEI/INVALID_INPUT; 2 = WEI/QUE/NORMATIVE_OPEN."
        ),
    )
    p_mr.add_argument(
        "--input-json",
        required=True,
        help="Strict no-float JSON file (or '-' for stdin) for open-mirror-meta-revision-guard/v1.",
    )
    p_mr.add_argument("--json", action="store_true", dest="as_json")

    # shadow-audit (real-workflow shadow-audit telemetry harness)
    p_sa = sub.add_parser(
        "shadow-audit",
        help="Shadow-audit real git commits or agent tool-call JSONL traces (open-mirror-real-trace-audit/v1).",
    )
    p_sa.add_argument("--repo-root", default=".", help="Repository root path (default: .).")
    p_sa.add_argument("--git-limit", type=int, default=None, help="Number of git commits to audit (default: 30).")
    p_sa.add_argument("--rev-range", default=None, help="Optional git revision range for commit audit.")
    p_sa.add_argument("--jsonl", default=None, help="Path to JSONL tool-call trace file.")
    p_sa.add_argument("--transcript", default=None, help="Path to agent transcript JSONL file.")
    p_sa.add_argument(
        "--allow-undeclared-provenance",
        action="store_true",
        help=(
            "Opt out of strict provenance on traces (default fails closed as MIXED_TAINTED "
            "when provenance_channel is omitted)."
        ),
    )
    p_sa.add_argument("--json", action="store_true", dest="as_json")

    # situation-loop
    p_sl = sub.add_parser(
        "situation-loop",
        help=(
            "Run closed-loop situation audit (wen_m0 dong-audit + projection_audit + "
            "epistemic boundary map + yuan-wall frontier + action_boundary_gate)."
        ),
    )
    p_sl_src = p_sl.add_mutually_exclusive_group()
    p_sl_src.add_argument(
        "--scenario",
        default="all",
        choices=(
            "all",
            "rationalized_vortex_bei",
            "same_projection_preimage_split_que",
            "yuan_frontier_normative_open",
            "free_interior_silent_ding",
        ),
        help="Built-in 06_shengsheng_boundary.gwen scenario (default: all).",
    )
    p_sl_src.add_argument(
        "--input-json",
        default=None,
        help="Path to custom situation-loop JSON spec (or '-' for stdin).",
    )
    p_sl.add_argument("--repo-root", default=None, help="Repository root path (optional).")
    p_sl.add_argument("--wen-m0-bin", default=None, help="Explicit path to wen_m0 binary.")
    p_sl.add_argument("--json", action="store_true", dest="as_json")

    # situation-propose
    p_sp = sub.add_parser(
        "situation-propose",
        help=(
            "Run the $0 offline Step 2 adversarial dual-proposer calibration suite "
            "(untrusted proponent vs adversary gated by wen_m0 Store::lin)."
        ),
    )
    p_sp.add_argument(
        "--case",
        default="all",
        choices=(
            "all",
            "context_shift_seam_caught",
            "same_projection_preimages_split",
            "ker_pi_model_collapse_to_dissent_port",
            "adversary_hallucination_intercepted_no_false_block",
            "unencoded_de30_blindspot_honest",
            "yuan_normative_disagreement_no_default_winner",
        ),
        help="Offline Step 2 calibration case (default: all).",
    )
    p_sp.add_argument("--repo-root", default=None, help="Repository root path (optional).")
    p_sp.add_argument("--wen-m0-bin", default=None, help="Explicit path to wen_m0 binary.")
    p_sp.add_argument("--json", action="store_true", dest="as_json")

    # extract (pre-entry deterministic structured extractors: git-diff / agent-trace / ci-receipt)
    p_ext = sub.add_parser(
        "extract",
        help="Deterministically extract structured records from git diffs, agent JSONL traces, or CI receipts.",
        epilog=(
            "Exit codes: 0 = DING; 1 = BEI or INVALID_INPUT; "
            "2 = WEI, QUE, NORMATIVE_OPEN, or bad CLI arguments."
        ),
    )
    ext_sub = p_ext.add_subparsers(dest="extract_command", required=True)

    p_ext_git = ext_sub.add_parser(
        "git-diff",
        help="Extract structured git diff metadata, lock/freeze touches, and UNREAD/WEI prose/binary boundaries.",
    )
    p_ext_git.add_argument("--repo-root", default=".", help="Path inside target git repository (default: .).")
    ext_git_mode = p_ext_git.add_mutually_exclusive_group(required=True)
    ext_git_mode.add_argument("--range", dest="rev_range", help="Git revision range <base>..<head> or single commit.")
    ext_git_mode.add_argument("--staged", action="store_true", help="Inspect staged index changes vs HEAD.")
    ext_git_mode.add_argument("--working-tree", action="store_true", help="Inspect working-tree changes vs HEAD.")
    p_ext_git.add_argument("--max-records", type=int, default=200)
    p_ext_git.add_argument("--normative-alternative", action="append", default=[])
    p_ext_git.add_argument("--json", action="store_true", dest="as_json")

    p_ext_tr = ext_sub.add_parser(
        "agent-trace",
        help="Extract structured tool calls and undoability classifications from an agent JSONL trace.",
    )
    ext_tr_src = p_ext_tr.add_mutually_exclusive_group(required=True)
    ext_tr_src.add_argument("--jsonl", default=None, help="Path to JSONL tool-call trace file (OBSERVED_ARTIFACT).")
    ext_tr_src.add_argument("--raw-jsonl", default=None, help="Inline JSONL string, or '-' for stdin (CALLER_DECLARED).")
    p_ext_tr.add_argument("--repo-root", default=None, help="Optional repository root path.")
    p_ext_tr.add_argument(
        "--allow-undeclared-provenance",
        action="store_true",
        help="Opt out of strict fail-closed MIXED_TAINTED default for undeclared provenance.",
    )
    p_ext_tr.add_argument("--max-records", type=int, default=500)
    p_ext_tr.add_argument("--evaluate-gate", action="store_true", help="Also evaluate each extracted call through action_boundary_gate.")
    p_ext_tr.add_argument("--normative-alternative", action="append", default=[])
    p_ext_tr.add_argument("--json", action="store_true", dest="as_json")

    p_ext_ci = ext_sub.add_parser(
        "ci-receipt",
        help="Extract closed-vocabulary status, SHA-256 digests, and coverage gaps from a CI/verification receipt JSON.",
    )
    ext_ci_src = p_ext_ci.add_mutually_exclusive_group(required=True)
    ext_ci_src.add_argument("--receipt", default=None, help="Path to receipt JSON file (OBSERVED_ARTIFACT).")
    ext_ci_src.add_argument("--input-json", default=None, help="Inline JSON string or '-' for stdin (CALLER_DECLARED).")
    p_ext_ci.add_argument("--repo-root", default=None, help="Optional repository root for on-disk SHA-256 verification.")
    p_ext_ci.add_argument("--require-field", action="append", default=[], help="Additional required top-level field (repeatable).")
    p_ext_ci.add_argument("--expected-digest", action="append", default=[], help="Expected KEY=SHA256 digest assertion (repeatable).")
    p_ext_ci.add_argument("--normative-alternative", action="append", default=[])
    p_ext_ci.add_argument("--json", action="store_true", dest="as_json")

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


def _load_strict_json_arg(raw: str | None, label: str) -> Any:
    if raw is None:
        return None
    stripped = raw.strip()
    if not stripped:
        raise ValueError(f"{label} must not be empty")
    if not stripped.startswith(("{", "[")) and Path(stripped).is_file():
        stripped = Path(stripped).read_text(encoding="utf-8")
    value = loads_strict_json(stripped)
    if value is None:  # the caller named a source, so an empty one is an error and not "not given"
        raise ValueError(f"{label} must not be null")
    return value


def _cmd_cite(args: argparse.Namespace) -> int:
    bundle = cite_request({"target": args.target, "gate": args.gate, "declaration": args.declaration, "repo_root": args.repo_root})
    if args.as_json:
        print(json.dumps(bundle.to_dict(), ensure_ascii=False, indent=2))
    else:
        print(bundle.rendered_text)
        if bundle.drifted_files:
            print("drifted_files:")
            for item in bundle.drifted_files:
                print(f"  - {item['path']} ({item['reason']})")
    return 0


def _cmd_verify_undo(args: argparse.Namespace) -> int:
    receipt, err = reversible_undo_verifier._run_verify_from_args(args)
    if err is not None or receipt is None:
        print(f"Error: {err}", file=sys.stderr)
        return 2
    if args.as_json:
        print(reversible_undo_verifier.receipt_json(receipt))
    else:
        print(reversible_undo_verifier.format_undo_verification_card(receipt))
    return reversible_undo_verifier._verdict_exit_code(receipt.get("verdict"))


def _action_flags(args: argparse.Namespace) -> dict[str, Any]:
    """The request fields that were given as flags."""
    declared = {
        "reversible": args.reversible, "irreversible": args.irreversible, "has_independent_oracle": args.oracle, "user_confirmed": args.confirmed,
    }
    given = {"action_type": args.action_type, "target": args.target, **{name: True for name, value in declared.items() if value}}
    return {name: value for name, value in given.items() if value is not None}


def _print_action_result(res: dict[str, Any], as_json: bool) -> int:
    print(json.dumps(res, ensure_ascii=False, indent=2) if as_json else format_action_boundary_card(res))
    return int(res["exit_code"])


def _cmd_check_action(args: argparse.Namespace) -> int:
    params = loads_strict_json(args.params_json) if args.params_json is not None else {}
    flags = _action_flags(args)
    if args.provenance is not None:
        flags["provenance_channel"] = args.provenance
    request = merge_requests(params, flags)
    if not any(name in request for name in ("reversible", "irreversible")):
        print("Note: treated as irreversible; pass --reversible if the action can be undone.", file=sys.stderr)
    return _print_action_result(evaluate_action_request(request), args.as_json)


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

    request = {
        "claim": claim,
        "anchor_paths": args.anchor or None,
        "repo_root": args.repo_root,
        "asserted_digests": _load_strict_json_arg(args.asserted_digests_json, "--asserted-digests-json"),
        "citation_record": _load_strict_json_arg(args.citation_record_json, "--citation-record-json"),
        "formal_declaration": args.declaration,
        "formal_receipt": _load_strict_json_arg(args.formal_receipt_json, "--formal-receipt-json"),
        "independent_checker": args.independent_checker,
        "normative_alternatives": _load_strict_json_arg(args.normative_alternatives_json, "--normative-alternatives-json"),
        "semantic_review_mode": args.semantic_review,
    }
    res = evaluate_claim_request(request)
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(_format_claim_check_card(res))
    return int(res["exit_code"])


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


def _cmd_handoff(args: argparse.Namespace) -> int:
    if args.command == "replies":
        from . import replies as module
    elif args.command == "inquiry":
        from . import inquiry as module
    elif args.command == "renewal":
        from . import renewal as module
    elif args.command == "lineage":
        from . import lineage as module
    else:
        module = reading if args.command == "reading" else response
    bundle = module.load_bundle(args.input_json)
    if args.command == "response" and args.examples is not None:
        from . import choice_examples
        result = choice_examples.exercise(bundle, args.examples)
        report = choice_examples.format_report
    elif args.command == "response" and args.choices:
        from . import choice
        result = choice.compare(bundle)
        report = choice.format_report
    else:
        result = module.evaluate(bundle)
        report = module.format_report
    if args.as_json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(report(bundle, result))
    return 0


def _cmd_prw_phi(args: argparse.Namespace) -> int:
    if args.prw_command == "status":
        report = adjudicate_prw_phi_ledger(args.ledger)
        if args.as_json:
            print(json.dumps(report, ensure_ascii=False, indent=2))
            return 0
        print(format_prw_phi_status_text(report))
        return 0

    if args.prw_command == "record":
        raw_text = (
            sys.stdin.read()
            if args.entry_json == "-"
            else Path(args.entry_json).read_text(encoding="utf-8")
        )
        entry_dict = loads_strict_no_float(raw_text)
        recorded = append_prw_phi_entry(args.ledger, entry_dict)
        report = adjudicate_prw_phi_ledger(args.ledger)
        payload = {
            "recorded_entry": recorded.to_dict(),
            "ledger_status": report,
        }
        if args.as_json:
            print(json.dumps(payload, ensure_ascii=False, indent=2))
            return 0
        print(
            f"[PRW-Φ Recorded] unit_id={recorded.unit_id} | "
            f"timing_verified_human={recorded.timing_verified_human} | "
            f"verdict={report['verdict']}"
        )
        return 0

    if args.prw_command == "intake":
        if args.spec_json == "-":
            spec_obj = loads_strict_no_float(sys.stdin.read())
            result = run_prw_phi_intake_from_dict(spec_obj)
        else:
            result = run_prw_phi_intake(args.spec_json)
        if args.as_json:
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return 0
        ev = result["evaluation"]
        print(ev["card"])
        print(
            f"PRW-Φ Intake: target={ev['target_id']} | "
            f"unique_block={ev['delta_phi_unique_block']} | "
            f"human_timing={result['human_timing_status']}"
        )
        return 0

    raise ValueError(f"Unknown prw-phi subcommand: {args.prw_command!r}")


def _cmd_wen(args: argparse.Namespace) -> int:
    if args.wen_command == "draft":
        if args.text is not None and args.file is not None:
            raise ValueError("Specify at most one of --text or --file")
        if args.text is not None:
            raw_text = str(args.text)
        elif args.file is not None:
            raw_text = (
                sys.stdin.read()
                if args.file == "-"
                else Path(args.file).read_text(encoding="utf-8")
            )
        else:
            raw_text = "" if sys.stdin.isatty() else sys.stdin.read()
        draft = draft_m0_quad(raw_text)
        if args.as_json:
            print(json.dumps(draft, ensure_ascii=False, indent=2))
        else:
            missing = ", ".join(draft["missing_keys"]) if draft["missing_keys"] else "none"
            print(
                f"[敞镜 · S2四键草稿] schema={draft['schema']} | "
                f"untrusted_source={draft['untrusted_source']} | "
                f"ready_for_s1={draft['ready_for_s1']} | missing={missing}"
            )
            for key in ("cover", "token", "prior0", "alt"):
                print(f"  {key}: {draft[key]}")
        if args.strict and not draft["ready_for_s1"]:
            return 2
        return 0

    if args.wen_command == "refresh":
        return _cmd_wen_refresh(args)

    if args.wen_command in (
        "check",
        "ask",
        "explain",
        "evolve",
        "workspace",
        "pre-cut",
        "cover-check",
        "genesis-probe",
        "gov-status",
        "gov-step",
        "propose-evolve",
        "evolve-loop",
    ):
        return _cmd_wen_workbench(args)

    raise ValueError(f"Unknown wen subcommand: {args.wen_command!r}")


def _cmd_wen_workbench(args: argparse.Namespace) -> int:
    wb = importlib.import_module("mirror.wen.workbench")
    repo_root = Path(__file__).resolve().parent.parent

    if args.wen_command == "check":
        res = wb.wen_check_preset(args.preset, repo_root)
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(res["card"])
        if res.get("error") == "wen_m0_unavailable":
            print(f"Error: {res.get('detail', 'wen_m0 unavailable')}", file=sys.stderr)
            return 2
        return 0

    if args.wen_command == "ask":
        res = wb.wen_ask_file(
            law=args.law,
            split=args.split,
            wenz_files=args.wenz,
            posits=args.posit,
            receipts=args.receipt,
            domain=args.domain,
            workspace=args.workspace,
            skin=args.skin,
            no_bootstrap=bool(args.no_bootstrap),
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            if res.get("stdout"):
                print(res["stdout"].rstrip())
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "explain":
        res = wb.wen_explain_file(
            item=args.item,
            split=args.split,
            wenz_files=args.wenz,
            render=args.render,
            workspace=args.workspace,
            skin=args.skin,
            no_bootstrap=bool(args.no_bootstrap),
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            if res.get("stdout"):
                print(res["stdout"].rstrip())
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "evolve":
        res = wb.wen_evolve_file(
            law=args.law,
            split=args.split,
            proposal=args.proposal,
            wenz_files=args.wenz,
            posits=args.posit,
            receipts=args.receipt,
            domain=args.domain,
            workspace=args.workspace,
            governance_json=args.governance_json,
            skin=args.skin,
            no_bootstrap=bool(args.no_bootstrap),
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            if res.get("stdout"):
                print(res["stdout"].rstrip())
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "workspace":
        res = wb.wen_workspace_cmd(
            args.ws_command,
            ws_path=args.ws_path,
            wenz_path=getattr(args, "wenz_path", None),
            item_name=getattr(args, "item_name", None),
            receipt_path=getattr(args, "receipt_path", None),
            skin=getattr(args, "skin", "zh"),
            no_bootstrap=bool(getattr(args, "no_bootstrap", False)),
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            if res.get("stdout"):
                print(res["stdout"].rstrip())
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "pre-cut":
        res = wb.wen_pre_cut_check(
            prior_match=(args.prior_match == "true"),
            dims=args.dims,
            vocab=args.vocab,
            turns=args.turns,
            sb=args.sb,
            governance_json=args.governance_json,
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            gov = res.get("governance") or {}
            print(
                f"[敞镜 · Pre-Cut Gate | {res['verdict']}] "
                f"allowed={res['allowed']} | cut_gate={res.get('cut_gate_passed')} | "
                f"gov_checked={gov.get('checked')} gov_allowed={gov.get('allowed')}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 0 if res.get("allowed") else 2

    if args.wen_command == "cover-check":
        raw_text = (
            sys.stdin.read()
            if args.spec_json == "-"
            else Path(args.spec_json).read_text(encoding="utf-8")
        )
        spec_obj = loads_strict_no_float(raw_text)
        res = wb.wen_cover_check(spec_obj, repo_root=repo_root)
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"[敞镜 · CoverCheck | {res['verdict']}] "
                f"ok={res['ok']} | crossing_spans={res.get('crossing_spans')}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        if res.get("ok"):
            return 0
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "genesis-probe":
        raw_text = (
            sys.stdin.read()
            if args.env_json == "-"
            else Path(args.env_json).read_text(encoding="utf-8")
        )
        env_obj = loads_strict_no_float(raw_text)
        res = wb.wen_genesis_probe(env_obj, repo_root=repo_root)
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            inner = res.get("wen_m0_result") or {}
            print(
                f"[敞镜 · GenesisProbe | {res['verdict']}] "
                f"ok={res['ok']} | probe_word={inner.get('probe_word', [])}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        if res.get("ok"):
            return 0
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "gov-status":
        res = wb.wen_gov_status(args.ws_path, repo_root=repo_root)
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"[敞镜 · GovStatus | {res['verdict']}] "
                f"v5_fence_enabled={res.get('v5_fence_enabled')} | "
                f"suspended={res.get('suspended_by_brake')}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        if res.get("ok"):
            return 0
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "gov-step":
        raw_text = (
            sys.stdin.read()
            if args.action_json == "-"
            else Path(args.action_json).read_text(encoding="utf-8")
        )
        action_obj = loads_strict_no_float(raw_text)
        res = wb.wen_gov_step(args.ws_path, action_obj, repo_root=repo_root)
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"[敞镜 · GovStep | {res['verdict']}] "
                f"accepted={res.get('accepted')} | reason={res.get('reason', '')}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        if res.get("ok"):
            return 0
        return 2 if res.get("returncode") is None else int(res["returncode"])

    if args.wen_command == "propose-evolve":
        ask_raw = (
            sys.stdin.read()
            if args.ask_json == "-"
            else Path(args.ask_json).read_text(encoding="utf-8")
        )
        ask_obj = loads_strict_no_float(ask_raw)
        wenz_src = Path(args.wenz).read_text(encoding="utf-8")
        ver_receipts: list[dict[str, Any]] = []
        for entry in args.verified_receipt:
            item_s, sep, r_path = str(entry).partition("=")
            if sep != "=" or not item_s.strip() or not r_path.strip():
                raise ValueError(
                    f"--verified-receipt must be '<item>=<path>', got {entry!r}"
                )
            rec_obj = loads_strict_no_float(Path(r_path).read_text(encoding="utf-8"))
            ver_receipts.append({"item_name": item_s, "receipt": rec_obj})
        res = wb.wen_propose_evolve(
            ask_obj,
            workdir=args.workdir,
            wenz_source=wenz_src,
            old_law=args.old_law,
            old_split=args.old_split,
            old_posits=args.posit,
            old_receipts=args.receipt,
            wenz_files=[args.wenz] if args.workspace is None else (),
            new_unit_id=args.new_unit_id,
            new_law_zh=args.new_law_zh,
            new_law_en=args.new_law_en,
            guard_key=args.guard_key,
            guard_zh=args.guard_zh,
            guard_en=args.guard_en,
            verified_receipts=ver_receipts,
            recovered_keys=args.recovered_key,
            reuse_count=args.reuse_count,
            mdl_before=args.mdl_before,
            mdl_after=args.mdl_after,
            split_hint=args.split_hint,
            domain=args.domain,
            workspace=args.workspace,
            governance_json=args.governance_json,
            skin=args.skin,
            no_bootstrap=bool(args.no_bootstrap),
            repo_root=repo_root,
        )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"[敞镜 · ProposeEvolve | {res['verdict']}] "
                f"ok={res.get('ok')} | untrusted_source={res.get('untrusted_source')}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 0 if res.get("ok") else 2

    if args.wen_command == "evolve-loop":
        if bool(args.preset) == bool(args.candidates_file):
            print(
                "Error: specify exactly one of --preset or --candidates-file",
                file=sys.stderr,
            )
            return 2
        if args.preset:
            res = wb.wen_run_evolve_loop_preset(
                args.preset,
                workdir=args.workdir,
                repo_root=repo_root,
                max_rounds=args.max_rounds,
            )
        else:
            m3p = importlib.import_module("mirror.wen.m3_proposer")
            raw_cands = (
                sys.stdin.read()
                if args.candidates_file == "-"
                else Path(args.candidates_file).read_text(encoding="utf-8")
            )
            parsed_cands = m3p._loads_strict_any_no_float(raw_cands)
            cands = m3p.load_candidates_payload(parsed_cands)
            if args.ask_json is not None:
                ask_raw = (
                    sys.stdin.read()
                    if args.ask_json == "-"
                    else Path(args.ask_json).read_text(encoding="utf-8")
                )
                ask_obj = loads_strict_no_float(ask_raw)
            else:
                if args.old_law is None or args.old_split is None:
                    print(
                        "Error: --candidates-file without --ask-json requires "
                        "--old-law and --old-split",
                        file=sys.stderr,
                    )
                    return 2
                ask_obj = wb.wen_ask_file(
                    law=args.old_law,
                    split=args.old_split,
                    wenz_files=args.wenz,
                    posits=args.posit,
                    receipts=args.receipt,
                    domain=args.domain,
                    workspace=args.workspace,
                    skin=args.skin,
                    no_bootstrap=bool(args.no_bootstrap),
                    repo_root=repo_root,
                )
            prior_src = (
                Path(args.wenz[0]).read_text(encoding="utf-8") if args.wenz else None
            )
            res = wb.wen_evolve_loop(
                args.workspace,
                ask_obj,
                cands,
                max_rounds=args.max_rounds,
                workdir=args.workdir,
                old_law=args.old_law,
                old_split=args.old_split,
                old_posits=args.posit,
                old_receipts=args.receipt,
                wenz_files=args.wenz if args.workspace is None else (),
                wenz_source=prior_src,
                domain=args.domain,
                governance_json=args.governance_json,
                skin=args.skin,
                no_bootstrap=bool(args.no_bootstrap),
                repo_root=repo_root,
            )
        if args.as_json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            loop_inner = res.get("evolve_loop_result") or res
            print(
                f"[敞镜 · EvolveLoop | {res['verdict']}] "
                f"ok={res.get('ok')} | admitted_round={loop_inner.get('admitted_round')} | "
                f"rejections={loop_inner.get('rejection_count', 0)}"
            )
            if res.get("stderr"):
                print(res["stderr"].rstrip(), file=sys.stderr)
        return 0 if res.get("ok") else 2

    raise ValueError(f"Unknown wen subcommand: {args.wen_command!r}")


def _cmd_wen_refresh(args: argparse.Namespace) -> int:
    try:
        m2_refresher = importlib.import_module("mirror.wen.m2_refresher")
    except ImportError as exc:
        err_payload = {
            "schema": "wen-refresh-error/v1",
            "error": "m2_refresher_unavailable",
            "detail": str(exc),
        }
        if args.as_json:
            print(json.dumps(err_payload, ensure_ascii=False, indent=2))
        print(f"Error: mirror.m2_refresher is unavailable: {exc}", file=sys.stderr)
        return 2

    repo_root = Path(__file__).resolve().parent.parent
    if args.target == "snow-crab":
        kwargs: dict[str, Any] = {}
        if args.item_name is not None:
            kwargs["item_name"] = args.item_name
        receipt = m2_refresher.refresh_snow_crab_receipt(repo_root, **kwargs)
    elif args.target == "tr2-l5":
        mode = "act_law_split" if args.claim_mode is None else args.claim_mode
        if mode not in ("act_law_split", "real_harm_overclaim"):
            raise ValueError(
                f"Invalid --claim-mode {mode!r} for target 'tr2-l5'; "
                "expected 'act_law_split' or 'real_harm_overclaim'."
            )
        kwargs = {"claim_mode": mode}
        if args.item_name is not None:
            kwargs["item_name"] = args.item_name
        receipt = m2_refresher.refresh_tr2_l5_receipt(repo_root, **kwargs)
    elif args.target == "ad1-real-harm":
        mode = "non_overlap_allow" if args.claim_mode is None else args.claim_mode
        if mode not in ("non_overlap_allow", "overlap_allow_overclaim"):
            raise ValueError(
                f"Invalid --claim-mode {mode!r} for target 'ad1-real-harm'; "
                "expected 'non_overlap_allow' or 'overlap_allow_overclaim'."
            )
        kwargs = {"claim_mode": mode}
        if args.item_name is not None:
            kwargs["item_name"] = args.item_name
        receipt = m2_refresher.refresh_ad1_real_harm_receipt(repo_root, **kwargs)
    elif args.target == "bridges":
        kwargs = {}
        if args.item_name is not None:
            kwargs["item_name"] = args.item_name
        receipt = m2_refresher.refresh_bridges_ledger_receipt(repo_root, **kwargs)
    else:
        raise ValueError(f"Unsupported refresh target: {args.target!r}")

    if args.out is not None:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

    if args.as_json:
        print(json.dumps(receipt, ensure_ascii=False, indent=2))
        return 0
    print(
        f"[敞镜 · Wen Refresh | {receipt.get('status', 'unknown')}] "
        f"target={args.target} | item={receipt.get('item_name', '')} | "
        f"digest={str(receipt.get('digest_hex', ''))[:12]}"
    )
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
    except (ValueError, KeyError, OSError, RecursionError, ProviderConfigError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    return 0


def _cmd_boundary_check(args: argparse.Namespace) -> int:
    print(
        "LEGACY-REPLAY: 'boundary-check' invokes the frozen DEFEATED mirror.boundary_gate; "
        "use 'audit-claim', 'action-boundary', 'check-action', or 'cite' instead.",
        file=sys.stderr,
    )
    bg = importlib.import_module("mirror.legacy.boundary_gate")
    extra: dict[str, Any] = {}
    if args.input_json is not None:
        raw_text = (
            sys.stdin.read()
            if args.input_json == "-"
            else Path(args.input_json).read_text(encoding="utf-8")
        )
        loaded = loads_strict_json(raw_text)
        if not isinstance(loaded, dict):
            raise ValueError("--input-json must decode to a JSON object")
        extra = loaded
    repo_root = Path(args.repo_root).resolve() if args.repo_root is not None else None

    action_type = str(args.action_type or extra.get("action_type") or "").strip()
    target = str(args.target or extra.get("target") or "")
    claim = args.claim if args.claim is not None else str(extra.get("claim") or "")
    if claim == "-":
        claim = sys.stdin.read()
    if bool(action_type) == bool(claim.strip()):
        raise ValueError("boundary-check needs exactly one of a non-empty claim or a non-empty action type")
    if target and not action_type:
        raise ValueError("boundary-check got a target without an action type")

    if action_type:
        # Only a literal JSON true counts, so "reversible": "false" cannot read as permission.
        said_reversible = bool(args.reversible) or extra.get("reversible") is True
        said_irreversible = (
            bool(args.irreversible)
            or extra.get("reversible", True) is not True
            or extra.get("irreversible", False) is not False
        )
        irreversible = said_irreversible or not said_reversible
        # A flag may add a statement the JSON leaves out, but not override what the JSON says.
        oracle = extra.get("has_independent_oracle", bool(args.oracle)) is True
        confirmed = extra.get("user_confirmed", bool(args.confirmed)) is True
        missing: list[str] = []
        if irreversible and not (oracle and confirmed):
            if not said_irreversible:
                missing.append("NOT_DECLARED_REVERSIBLE")
            if not oracle:
                missing.append("NO_INDEPENDENT_ORACLE")
            if not confirmed:
                missing.append("NOT_CONFIRMED")
        raw = bg.evaluate_boundary_action(
            action_type=action_type,
            target=target,
            reversible=not irreversible,
            has_independent_oracle=oracle,
            user_confirmed=confirmed,
            compatibility_spec=extra.get("compatibility_spec"),
            vortex_spec=extra.get("vortex_spec"),
            conservation_spec=extra.get("conservation_spec"),
            epoch_spec=extra.get("epoch_spec"),
            holonomy_spec=extra.get("holonomy_spec"),
            handoff_spec=extra.get("handoff_spec"),
            normative_alternatives=extra.get("normative_alternatives"),
            repo_root=repo_root,
        )
        res = _boundary_action_view(bg, raw, missing=missing)
    else:
        anchors = list(args.anchor or extra.get("anchor_paths") or ())
        raw = bg.evaluate_boundary_claim(
            claim,
            anchor_paths=anchors,
            repo_root=repo_root,
            allow_status_manifests=(not bool(args.no_manifests)) and bool(extra.get("allow_status_manifests", True)),
            evidence=extra.get("evidence"),
            receipt_kind=extra.get("receipt_kind"),
            independent_checker=extra.get("independent_checker"),
            second_checker_receipt=extra.get("second_checker_receipt"),
            statement_review_receipt=extra.get("statement_review_receipt"),
            expected_target=extra.get("expected_target"),
            expected_statement_sha256=extra.get("expected_statement_sha256"),
            physical_scope=extra.get("physical_scope"),
            compatibility_spec=extra.get("compatibility_spec"),
            vortex_spec=extra.get("vortex_spec"),
            conservation_spec=extra.get("conservation_spec"),
            epoch_spec=extra.get("epoch_spec"),
            holonomy_spec=extra.get("holonomy_spec"),
            handoff_spec=extra.get("handoff_spec"),
            normative_alternatives=extra.get("normative_alternatives"),
        )
        res = _boundary_claim_view(bg, raw)

    if res["blocks_action"]:
        code = 1
    elif res["silent_clear"]:
        code = 0
    else:
        code = 2
    res["gate_evaluation"] = {"verdict": "DEFEATED", "results": _BOUNDARY_GATE_RESULTS}
    res["is_approval"] = False
    res["exit_code"] = code
    res["raw_gate_result"] = raw
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(f"NOT AN APPROVAL: this gate was DEFEATED in its frozen evaluation ({_BOUNDARY_GATE_RESULTS}).")
        print(bg.format_boundary_card(res))
        print(f"Raw gate: zone={raw['zone']} | status={raw['overall_status']} | reasons={', '.join(raw['reasons'])}")
    return code


def _boundary_claim_view(bg: Any, raw: dict[str, Any]) -> dict[str, Any]:
    """No claim is cleared here: the gate only sees files and receipts that the caller hands it."""
    res = dict(raw)
    if not raw["silent_clear"]:
        return res
    if "DUAL_KERNEL_AND_STATEMENT_REVIEW_MATCH" in raw["reasons"]:
        reason = "RECEIPTS_CONSISTENT_BUT_SUPPLIED_BY_CALLER"
        probe = "Re-run the checker on the theorem, and have someone compare its statement with the sentence."
        detail = (
            "The attached receipt and review agree with each other and with the current source. "
            "The checker was not re-run here, and the review is the caller's word."
        )
    else:
        reason = "MANIFEST_INTACT_BUT_CLAIM_NOT_CHECKED"
        probe = "Read the cited results file and compare its verdict and caveats with the sentence."
        detail = "The status manifest is intact. That does not show that the sentence is true."
    res.update(
        zone=bg.ZONE_SLIPPERY_LIGHTHOUSE,
        overall_status="ADVISORY_LIGHTHOUSE",
        verdict="WEI",
        silent_clear=False,
        reasons=[f"NOT_CERTIFIED:{reason}"],
        probes=[probe],
        detail=detail,
    )
    return res


def _boundary_action_view(bg: Any, raw: dict[str, Any], *, missing: list[str]) -> dict[str, Any]:
    """Block an irreversible action that lacks an oracle or a confirmation, whatever else the gate said."""
    res = dict(raw)
    if missing:
        res.update(
            zone=bg.ZONE_HARD_FLOOR_BREACH,
            overall_status="OBSTRUCTED",
            verdict="BEI",
            blocks_action=True,
            silent_clear=False,
            reasons=[f"IRREVERSIBLE_ACTION_BLOCKED:{','.join(missing)}"]
            + [r for r in raw["reasons"] if r != "IRREVERSIBLE_ACTION_NEEDS_CHECK"],
            probes=["Pass --reversible only if the action can be undone; otherwise obtain both --oracle and --confirmed."]
            + list(raw["probes"]),
            detail="Treated as irreversible and not both independently checked and confirmed, so it is blocked.",
        )
    elif raw["silent_clear"]:
        res["detail"] = (
            "Nothing here blocked the action. Reversibility, oracle and confirmation are the caller's word, not checked."
        )
    return res


def _cmd_action_boundary(args: argparse.Namespace) -> int:
    extra: Any = {}
    if args.input_json is not None:
        extra = loads_strict_json(sys.stdin.read() if args.input_json == "-" else Path(args.input_json).read_text(encoding="utf-8"))
    flags = _action_flags(args)
    if args.claim is not None:
        flags["claim"] = sys.stdin.read() if args.claim == "-" else args.claim
    if args.anchor:
        flags["anchor_paths"] = args.anchor
    if args.undo_receipt_json is not None:
        flags["undo_verification_receipt"] = _load_strict_json_arg(args.undo_receipt_json, "--undo-receipt-json")
    return _print_action_result(evaluate_action_request(merge_requests(extra, flags), prose=True), args.as_json)


def _cmd_aggregate_attention(args: argparse.Namespace) -> int:
    try:
        raw_text = (
            sys.stdin.read()
            if args.input_json == "-"
            else Path(args.input_json).read_text(encoding="utf-8")
        )
        loaded = loads_strict_json(raw_text)
        if not isinstance(loaded, dict):
            raise ValueError("--input-json must decode to a JSON object")
        res = evaluate_attention_payload(loaded)
    except ValueError as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(format_attention_report(res))
    return int(res["decision"]["exit_code"])


def _cmd_meta_revision_check(args: argparse.Namespace) -> int:
    try:
        raw_text = (
            sys.stdin.read()
            if args.input_json == "-"
            else Path(args.input_json).read_text(encoding="utf-8")
        )
        loaded = loads_strict_json(raw_text)
        res = evaluate_meta_revision_proposal(loaded)
    except (OSError, ValueError) as exc:
        if args.as_json:
            print(json.dumps({"schema": META_REVISION_GUARD_SCHEMA, "error": str(exc)}, sort_keys=True, ensure_ascii=False, indent=2))
        else:
            print(f"[Open Mirror · Meta-Revision Guard] INVALID_INPUT: {exc}", file=sys.stderr)
        return 1
    if args.as_json:
        print(json.dumps(res, sort_keys=True, ensure_ascii=False, indent=2))
    else:
        print(format_meta_revision_report(res))
    return int(res["decision"]["exit_code"])


def _cmd_extract(args: argparse.Namespace) -> int:
    try:
        if args.extract_command == "git-diff":
            res = extract_git_diff(
                args.repo_root,
                rev_range=args.rev_range,
                staged=bool(args.staged),
                working_tree=bool(args.working_tree),
                max_records=args.max_records,
                normative_alternatives=args.normative_alternative,
            )
        elif args.extract_command == "agent-trace":
            raw_jsonl = (
                sys.stdin.read()
                if args.raw_jsonl == "-"
                else args.raw_jsonl
            )
            res = extract_agent_trace(
                jsonl_path=args.jsonl,
                raw_jsonl=raw_jsonl,
                repo_root=args.repo_root,
                strict_provenance=not bool(args.allow_undeclared_provenance),
                max_records=args.max_records,
                evaluate_gate=bool(args.evaluate_gate),
                normative_alternatives=args.normative_alternative,
            )
        elif args.extract_command == "ci-receipt":
            raw_json = (
                sys.stdin.read()
                if args.input_json == "-"
                else args.input_json
            )
            exp_digests: dict[str, str] | None = None
            if args.expected_digest:
                exp_digests = {}
                for item in args.expected_digest:
                    if "=" not in item:
                        raise ValueError(f"--expected-digest must be KEY=SHA256, got {item!r}")
                    k, v = item.split("=", 1)
                    exp_digests[k.strip()] = v.strip()
            res = extract_ci_receipt(
                receipt_path=args.receipt,
                raw_json=raw_json,
                repo_root=args.repo_root,
                required_fields=args.require_field or None,
                expected_digests=exp_digests,
                normative_alternatives=args.normative_alternative,
            )
        else:
            raise ValueError(f"Unknown extract subcommand: {args.extract_command!r}")
    except (ValueError, FileNotFoundError, RuntimeError, OSError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(format_extraction_report(res))
    return int(res["decision"]["exit_code"])
