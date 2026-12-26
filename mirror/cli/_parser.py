"""Argument parser definitions for Open Mirror CLI."""

from __future__ import annotations

import argparse
from mirror.legacy.mirror_core import (
    BUILTIN_SCENARIOS,
    VALID_MODES,
    VALID_PROVENANCE_CHANNELS,
    VALID_PROVIDERS,
)
from mirror.calculators.prw_phi import DEFAULT_PRW_PHI_LEDGER
from mirror.guards import reversible_undo_verifier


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
