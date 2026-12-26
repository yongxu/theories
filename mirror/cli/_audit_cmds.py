"""Structured audit, citation, action-boundary, undo, attention, and meta-revision CLI handlers."""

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
from mirror.guards.structured_extractors import (
    extract_agent_trace,
    extract_ci_receipt,
    extract_git_diff,
    format_extraction_report,
)


_BOUNDARY_GATE_RESULTS = "empirical/mirror/boundary-gate-v5/RESULTS.md"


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
