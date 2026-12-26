"""Tier-2 calculator, thermometer, and PRW-Phi CLI handlers."""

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
        from mirror.calculators import replies as module
    elif args.command == "inquiry":
        from mirror.calculators import inquiry as module
    elif args.command == "renewal":
        from mirror.calculators import renewal as module
    elif args.command == "lineage":
        from mirror.calculators import lineage as module
    else:
        module = reading if args.command == "reading" else response
    bundle = module.load_bundle(args.input_json)
    if args.command == "response" and args.examples is not None:
        from mirror.calculators import choice_examples
        result = choice_examples.exercise(bundle, args.examples)
        report = choice_examples.format_report
    elif args.command == "response" and args.choices:
        from mirror.calculators import choice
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
