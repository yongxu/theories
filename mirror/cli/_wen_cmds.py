"""Native M0/M2/M3 Wen workbench CLI handlers."""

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
    repo_root = REPO_ROOT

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

    repo_root = REPO_ROOT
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
