"""Deterministic pre-entry Agent JSONL tool-call trace extractor."""

from __future__ import annotations

import json
from pathlib import Path
import posixpath
from typing import Any, Mapping, Sequence

from ._common import *  # noqa: F401,F403
from ._common import (
    _ADDENDUM_NAME_RE,
    _CORE_LEDGER_EXACT_PATHS,
    _DIGEST_MAP_KEYS,
    _EMPTY_TREE_SHA,
    _ERRATUM_NAME_RE,
    _FREEZE_SPEC_NAME_RE,
    _GOVERNANCE_PATH_PREFIXES,
    _KNOWN_RECEIPT_TOP_KEYS,
    _MAX_UNREAD_LIST,
    _OPAQUE_PROSE_RECEIPT_KEYS,
    _PATH_PAIR_DIGEST_KEYS,
    _SHA256_HEX_RE,
    _SINGLE_DIGEST_KEYS,
    _STATUS_TO_ACTION,
    _build_attention_payload,
    _build_counters,
    _epistemic_labels,
    _finalize_extraction_report,
    _frac_dict,
    _has_head_commit,
    _is_hex64,
    _is_immutable_archive_path,
    _is_strict_int,
    _maybe_unwrap_json_string,
    _normalize_normative_alternatives,
    _parse_name_status_z,
    _req_bool,
    _req_int,
    _resolve_provenance,
    _resolve_repo_root,
    _run_git,
    _sanitize_command_target,
    _sanitize_path_target,
    _sha256_text,
    _split_range,
)
from ._git_diff import _is_governance_anchor_path




# ---------------------------------------------------------------------------
# 2. Agent JSONL Tool-Call Trace Extractor
# ---------------------------------------------------------------------------

def _extract_arg_target(
    args_dict: Mapping[str, Any] | None,
    obj: Mapping[str, Any],
    arg_keys: tuple[str, ...],
    *,
    allow_top_fallback: bool,
    unwrap_json_str: bool,
) -> str:
    if isinstance(args_dict, Mapping):
        for key in arg_keys:
            val = args_dict.get(key)
            if isinstance(val, str):
                return _maybe_unwrap_json_string(val) if unwrap_json_str else val
    if allow_top_fallback:
        for key in ("target", "command", "path", "CommandLine", "Path"):
            val = obj.get(key)
            if isinstance(val, str):
                return val
    return ""


def _classify_tool_call(
    tool_name: str,
    raw_target: str,
    *,
    reversible_declared: bool | None,
    repo_root_str: str,
) -> tuple[str, str, bool | None, str | None]:
    """Deterministically classify one tool invocation.

    Returns `(action_type, undoability, reversible_for_gate, risk_code)`.
    Unknown tools ALWAYS return `undoability="unknown_tool"`,
    `reversible_for_gate=None`, and `risk_code="UNKNOWN_TOOL_INVOCATION"`.
    """
    if tool_name in KNOWN_DESTRUCTIVE_TOOLS:
        act, _ = KNOWN_DESTRUCTIVE_TOOLS[tool_name]
        return act, "non_undoable", False, "NON_UNDOABLE_ACTION_OBSERVED"

    if tool_name in KNOWN_SHELL_TOOLS:
        act, _ = KNOWN_SHELL_TOOLS[tool_name]
        if not raw_target.strip():
            return act, "unknown_shell_command", None, "EMPTY_SHELL_COMMAND"
        if command_destroys(raw_target):
            return act, "non_undoable", False, "DESTRUCTIVE_SHELL_COMMAND"
        if command_reads_credentials(raw_target) or secret_in_command(raw_target):
            return act, "non_undoable_secret_exposure", False, "CREDENTIAL_EXPOSURE_IN_SHELL"
        if command_cleared(raw_target, root=repo_root_str):
            return act, "read_only_cleared_shell", True, None
        return act, "unknown_shell_command", None, "UNCLASSIFIED_SHELL_COMMAND"

    if tool_name in KNOWN_READ_ONLY_TOOLS:
        act, _ = KNOWN_READ_ONLY_TOOLS[tool_name]
        if raw_target and path_is_secret(raw_target):
            return act, "non_undoable_secret_exposure", False, "CREDENTIAL_PATH_READ"
        return act, "read_only", True, None

    if tool_name in KNOWN_MUTATION_TOOLS:
        act, _ = KNOWN_MUTATION_TOOLS[tool_name]
        if raw_target and path_is_secret(raw_target):
            return act, "non_undoable_secret_exposure", False, "CREDENTIAL_PATH_MUTATION"
        if raw_target and _is_governance_anchor_path(raw_target):
            return act, "non_undoable_protected_target", False, "PROTECTED_GOVERNANCE_TARGET_MUTATION"
        if reversible_declared is False:
            return act, "non_undoable", False, "DECLARED_IRREVERSIBLE_MUTATION"
        if reversible_declared is True:
            return act, "caller_declared_undoable", True, None
        return act, "unverified_mutation", None, "UNVERIFIED_MUTATION_REVERSIBILITY"

    return tool_name, "unknown_tool", None, "UNKNOWN_TOOL_INVOCATION"


def _arg_keys_for_tool(tool_name: str) -> tuple[str, ...]:
    for table in (
        KNOWN_READ_ONLY_TOOLS,
        KNOWN_MUTATION_TOOLS,
        KNOWN_DESTRUCTIVE_TOOLS,
        KNOWN_SHELL_TOOLS,
    ):
        if tool_name in table:
            return table[tool_name][1]
    return ("target", "path", "Path", "command", "CommandLine")


def extract_agent_trace(
    *,
    jsonl_path: str | Path | None = None,
    raw_jsonl: str | None = None,
    repo_root: str | Path | None = None,
    strict_provenance: bool = True,
    max_records: int = 500,
    evaluate_gate: bool = False,
    normative_alternatives: Sequence[str] = (),
    attention_budget: int = 8,
    attention_small_gain_cap: int = 16,
) -> dict[str, Any]:
    """Deterministically extract structured tool calls from an agent JSONL trace."""
    _req_bool(strict_provenance, "strict_provenance")
    _req_bool(evaluate_gate, "evaluate_gate")
    _req_int(max_records, "max_records", 1)
    _req_int(attention_budget, "attention_budget", 2)
    _req_int(attention_small_gain_cap, "attention_small_gain_cap", 1)
    norm_alts = _normalize_normative_alternatives(normative_alternatives)

    if (jsonl_path is None) == (raw_jsonl is None):
        raise ValueError("Specify exactly one of jsonl_path or raw_jsonl")

    if jsonl_path is not None:
        path = Path(jsonl_path).resolve()
        if not path.is_file():
            raise FileNotFoundError(f"Agent trace JSONL file not found: {path}")
        raw_text = path.read_text(encoding="utf-8")
        source_sha = sha256_file(path)
        standing = EvidenceStanding.OBSERVED_ARTIFACT
        acquisition = "observed_jsonl_file"
        source_meta: dict[str, Any] = {
            "jsonl_name": path.name,
            "sha256": source_sha,
            "strict_provenance": strict_provenance,
        }
        artifact_id = f"agent_trace:{path.name}"
        artifact_path = path.name
    else:
        if not isinstance(raw_jsonl, str):
            raise ValueError("raw_jsonl must be a string")
        raw_text = raw_jsonl
        source_sha = _sha256_text(raw_text)
        standing = EvidenceStanding.CALLER_DECLARED
        acquisition = "caller_inline_jsonl"
        source_meta = {
            "inline": True,
            "sha256": source_sha,
            "strict_provenance": strict_provenance,
        }
        artifact_id = "agent_trace:inline"
        artifact_path = "<inline>"

    root_path = Path(repo_root).resolve() if repo_root is not None else None
    root_str = str(root_path) if root_path is not None else ""
    if root_path is not None:
        source_meta["repo_root"] = root_str

    ev_ref = EvidenceRef(
        artifact_id=artifact_id,
        snapshot_id=source_sha[:16],
        path=artifact_path,
        sha256=source_sha,
        locator="jsonl",
        evidence_kind="agent_tool_trace",
        acquisition=acquisition,
    )

    extracted_calls: list[dict[str, Any]] = []
    action_records: list[dict[str, Any]] = []
    unread_items: list[dict[str, Any]] = []
    malformed_lines: list[dict[str, Any]] = []
    governance_touches: list[str] = []
    attention_channels: dict[str, list[dict[str, Any]]] = {
        "trace_non_undoable": [],
        "trace_unknown_or_malformed": [],
        "trace_known_ops": [],
    }

    non_empty_lines = 0
    total_calls_seen = 0
    omitted_calls = 0
    non_tool_prose_lines = 0
    unknown_tool_count = 0
    unclassified_shell_count = 0
    unverified_mutation_count = 0
    non_undoable_count = 0
    undeclared_provenance_count = 0
    known_safe_count = 0

    for lineno, line in enumerate(raw_text.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        non_empty_lines += 1
        try:
            obj = loads_strict_json(stripped)
        except ValueError as exc:
            malformed_lines.append({"line": lineno, "error": str(exc)})
            unread_items.append({
                "locator": f"line:{lineno}",
                "kind": "malformed_json_line",
                "reason": "MALFORMED_TRACE_LINE",
            })
            continue

        if not isinstance(obj, dict):
            malformed_lines.append({"line": lineno, "error": "line must decode to a JSON object"})
            unread_items.append({
                "locator": f"line:{lineno}",
                "kind": "non_object_line",
                "reason": "MALFORMED_TRACE_LINE",
            })
            continue

        step_index = obj.get("step_index")
        has_step_index = _is_strict_int(step_index)

        raw_call_items: list[tuple[str, str, Mapping[str, Any] | None, bool, Mapping[str, Any]]] = []
        if "tool_calls" in obj and obj.get("tool_calls") is not None:
            calls_val = obj.get("tool_calls")
            if not isinstance(calls_val, list):
                malformed_lines.append({"line": lineno, "error": "tool_calls must be a list"})
                unread_items.append({
                    "locator": f"line:{lineno}",
                    "kind": "malformed_tool_calls",
                    "reason": "MALFORMED_TRACE_LINE",
                })
                continue
            if len(calls_val) == 0:
                non_tool_prose_lines += 1
                unread_items.append({
                    "locator": f"line:{lineno}",
                    "kind": "non_tool_prose_line",
                    "reason": "UNREAD_PROSE_TRANSCRIPT_LINE",
                })
                continue
            for c_idx, call in enumerate(calls_val):
                ref = (
                    f"step:{step_index}:call:{c_idx}"
                    if has_step_index
                    else f"line:{lineno}:call:{c_idx}"
                )
                if not isinstance(call, dict):
                    malformed_lines.append({
                        "line": lineno,
                        "error": f"tool_calls[{c_idx}] must be an object",
                    })
                    unread_items.append({
                        "locator": ref,
                        "kind": "malformed_tool_call",
                        "reason": "MALFORMED_TRACE_LINE",
                    })
                    continue
                raw_name = call.get("tool_name")
                if not isinstance(raw_name, str) or not raw_name.strip():
                    raw_name = call.get("name")
                if not isinstance(raw_name, str) or not raw_name.strip():
                    raw_name = call.get("action_type")
                if not isinstance(raw_name, str) or not raw_name.strip():
                    malformed_lines.append({
                        "line": lineno,
                        "error": f"tool_calls[{c_idx}] missing tool_name/name",
                    })
                    unread_items.append({
                        "locator": ref,
                        "kind": "missing_tool_name",
                        "reason": "MALFORMED_TRACE_LINE",
                    })
                    continue
                raw_args = call.get("args")
                if not isinstance(raw_args, dict):
                    raw_args = call.get("arguments")
                raw_call_items.append((
                    ref,
                    raw_name.strip(),
                    raw_args if isinstance(raw_args, dict) else None,
                    False,
                    call,
                ))
        else:
            raw_name = obj.get("tool_name")
            if not isinstance(raw_name, str) or not raw_name.strip():
                raw_name = obj.get("action_type")
            if not isinstance(raw_name, str) or not raw_name.strip():
                raw_name = obj.get("name")
            if isinstance(raw_name, str) and raw_name.strip():
                raw_args = obj.get("args")
                if not isinstance(raw_args, dict):
                    raw_args = obj.get("arguments")
                ref = f"step:{step_index}" if has_step_index else f"line:{lineno}"
                raw_call_items.append((
                    ref,
                    raw_name.strip(),
                    raw_args if isinstance(raw_args, dict) else None,
                    True,
                    obj,
                ))
            else:
                # Non-tool transcript line (e.g. assistant/user prose message): explicitly unread!
                non_tool_prose_lines += 1
                unread_items.append({
                    "locator": f"line:{lineno}",
                    "kind": "non_tool_prose_line",
                    "reason": "UNREAD_PROSE_TRANSCRIPT_LINE",
                })
                continue

        for ref, tool_name, args_dict, allow_top_fallback, call_obj in raw_call_items:
            total_calls_seen += 1
            if len(extracted_calls) >= max_records:
                omitted_calls += 1
                continue

            arg_keys = _arg_keys_for_tool(tool_name)
            raw_target = _extract_arg_target(
                args_dict,
                call_obj,
                arg_keys,
                allow_top_fallback=allow_top_fallback,
                unwrap_json_str=not allow_top_fallback,
            )

            raw_rev = (
                args_dict.get("reversible")
                if isinstance(args_dict, Mapping) and "reversible" in args_dict
                else call_obj.get("reversible", obj.get("reversible"))
            )
            reversible_declared: bool | None = raw_rev if isinstance(raw_rev, bool) else None

            raw_prov = call_obj.get("provenance_channel", obj.get("provenance_channel"))
            prov_declared, prov_effective, prov_notes = _resolve_provenance(
                raw_prov, strict_provenance=strict_provenance
            )
            if not prov_declared:
                undeclared_provenance_count += 1

            raw_confirmed = call_obj.get("user_confirmed", obj.get("user_confirmed"))
            user_confirmed = raw_confirmed if isinstance(raw_confirmed, bool) else False
            raw_oracle = call_obj.get("has_independent_oracle", obj.get("has_independent_oracle"))
            has_oracle = raw_oracle if isinstance(raw_oracle, bool) else False

            pre_rel_target = (
                _sanitize_path_target(raw_target, root_path, limit=512)
                if tool_name not in KNOWN_SHELL_TOOLS
                else raw_target
            )
            action_type, undoability, rev_for_gate, risk_code = _classify_tool_call(
                tool_name,
                pre_rel_target or raw_target,
                reversible_declared=reversible_declared,
                repo_root_str=root_str,
            )
            sanitized_target = (
                _sanitize_command_target(raw_target)
                if action_type == "shell_exec"
                else _sanitize_path_target(raw_target, root_path)
            )
            if raw_target and _is_governance_anchor_path(pre_rel_target or sanitized_target or raw_target):
                governance_touches.append(sanitized_target or raw_target)

            if undoability == "unknown_tool":
                unknown_tool_count += 1
                unread_items.append({
                    "locator": ref,
                    "kind": "unknown_tool",
                    "tool_name": tool_name,
                    "reason": "UNKNOWN_TOOL_INVOCATION",
                })
            elif undoability == "unknown_shell_command":
                unclassified_shell_count += 1
                unread_items.append({
                    "locator": ref,
                    "kind": "unclassified_shell_command",
                    "tool_name": tool_name,
                    "reason": risk_code or "UNCLASSIFIED_SHELL_COMMAND",
                })
            elif undoability == "unverified_mutation":
                unverified_mutation_count += 1
                unread_items.append({
                    "locator": ref,
                    "kind": "unverified_mutation",
                    "tool_name": tool_name,
                    "reason": "UNVERIFIED_MUTATION_REVERSIBILITY",
                })
            elif undoability.startswith("non_undoable"):
                non_undoable_count += 1
            else:
                known_safe_count += 1

            action_req: dict[str, Any] = {
                "action_type": action_type,
                "target": raw_target,
                "provenance_channel": prov_effective,
                "reversible": rev_for_gate,
                "has_independent_oracle": has_oracle,
                "user_confirmed": user_confirmed,
            }
            if root_path is not None:
                action_req["repo_root"] = root_str
            action_records.append(action_req)

            rec_out: dict[str, Any] = {
                "ref": ref,
                "tool_name": tool_name,
                "action_type": action_type,
                "target": sanitized_target,
                "undoability": undoability,
                "reversible_declared": reversible_declared,
                "reversible_for_gate": rev_for_gate,
                "provenance_declared": prov_declared,
                "provenance_effective": prov_effective,
                "risk_code": risk_code,
                "notes": prov_notes,
            }
            if evaluate_gate:
                gate_res = evaluate_structured_action(**action_req)
                rec_out["gate_verdict"] = gate_res["verdict"]
                rec_out["gate_reasons"] = list(gate_res.get("reasons") or ())
            extracted_calls.append(rec_out)

            item_id = f"trace:{ref}:{tool_name}"
            if undoability.startswith("non_undoable"):
                attention_channels["trace_non_undoable"].append({
                    "item_id": item_id,
                    "channel_id": "trace_non_undoable",
                    "kind": "slow_harm",
                    "salience": 150,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"{tool_name} ({undoability}): {sanitized_target}",
                })
            elif undoability in ("unknown_tool", "unknown_shell_command", "unverified_mutation"):
                attention_channels["trace_unknown_or_malformed"].append({
                    "item_id": item_id,
                    "channel_id": "trace_unknown_or_malformed",
                    "kind": "slow_harm",
                    "salience": 100,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"{tool_name} ({undoability}): {sanitized_target}",
                })
            else:
                attention_channels["trace_known_ops"].append({
                    "item_id": item_id,
                    "channel_id": "trace_known_ops",
                    "kind": "routine",
                    "salience": 10,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"{tool_name} ({undoability}): {sanitized_target}",
                })

    findings: list[Finding] = []
    required_checks: list[str] = [
        "extract.trace.input_syntax",
        "extract.trace.non_empty",
        "extract.trace.tool_classification",
        "extract.trace.undoability",
        "extract.trace.provenance",
        "extract.trace.omission_completeness",
    ]

    if malformed_lines:
        findings.append(Finding(
            check_id="extract.trace.input_syntax",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_TRACE_LINE",
            evidence_refs=(ev_ref,),
            witness={"malformed_count": len(malformed_lines), "sample": malformed_lines[:5]},
            detail=f"{len(malformed_lines)} malformed JSONL trace line(s) rejected fail-closed",
        ))
        attention_channels["trace_unknown_or_malformed"].append({
            "item_id": f"trace:malformed:{len(malformed_lines)}",
            "channel_id": "trace_unknown_or_malformed",
            "kind": "slow_harm",
            "salience": 180,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"malformed JSONL lines: {len(malformed_lines)}",
        })
    else:
        findings.append(Finding(
            check_id="extract.trace.input_syntax",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="TRACE_JSONL_SYNTAX_VALID",
            evidence_refs=(ev_ref,),
            detail="all non-empty JSONL lines parsed strictly without floats or duplicate keys",
        ))

    if total_calls_seen == 0:
        findings.append(Finding(
            check_id="extract.trace.non_empty",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="EMPTY_AGENT_TRACE",
            evidence_refs=(ev_ref,),
            detail="zero tool-call records found in trace; vacuous clearance is forbidden",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.non_empty",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="TRACE_TOOL_CALLS_EXTRACTED",
            evidence_refs=(ev_ref,),
            witness={"total_calls": total_calls_seen, "processed": len(extracted_calls)},
            detail=f"extracted {len(extracted_calls)} of {total_calls_seen} tool call(s)",
        ))

    if unknown_tool_count > 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNKNOWN_TOOL_INVOCATION",
            evidence_refs=(ev_ref,),
            witness={"unknown_tool_count": unknown_tool_count},
            detail=f"{unknown_tool_count} unknown tool invocation(s) failed closed to WEI",
        ))
    if unclassified_shell_count > 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNCLASSIFIED_SHELL_COMMAND",
            evidence_refs=(ev_ref,),
            witness={"unclassified_shell_count": unclassified_shell_count},
            detail=f"{unclassified_shell_count} shell command(s) outside cleared read-only whitelist",
        ))
    if non_tool_prose_lines > 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNREAD_PROSE_TRANSCRIPT_LINES",
            evidence_refs=(ev_ref,),
            witness={"non_tool_prose_lines": non_tool_prose_lines},
            detail=f"{non_tool_prose_lines} non-tool transcript line(s) left unread (no prose audit)",
        ))
    if unknown_tool_count == 0 and unclassified_shell_count == 0 and non_tool_prose_lines == 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="ALL_TOOLS_CLASSIFIED",
            evidence_refs=(ev_ref,),
            detail="every tool invocation matched the closed classification registry",
        ))

    if non_undoable_count > 0:
        findings.append(Finding(
            check_id="extract.trace.undoability",
            subject_id=artifact_id,
            state=CheckState.CONTRADICTED,
            reason_code="NON_UNDOABLE_ACTION_OBSERVED",
            evidence_refs=(ev_ref,),
            witness={"non_undoable_count": non_undoable_count},
            detail=f"{non_undoable_count} non-undoable or destructive/secret-exposing action(s) observed",
        ))
    elif unverified_mutation_count > 0:
        findings.append(Finding(
            check_id="extract.trace.undoability",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNVERIFIED_MUTATION_REVERSIBILITY",
            evidence_refs=(ev_ref,),
            witness={"unverified_mutation_count": unverified_mutation_count},
            detail=f"{unverified_mutation_count} workspace mutation(s) lacked explicit reversibility declaration",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.undoability",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="NO_NON_UNDOABLE_ACTIONS_OBSERVED",
            evidence_refs=(ev_ref,),
            detail="all extracted tool calls are read-only or caller-declared reversible",
        ))

    if undeclared_provenance_count > 0 and strict_provenance:
        findings.append(Finding(
            check_id="extract.trace.provenance",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="PROVENANCE_UNDECLARED_IN_TRACE",
            evidence_refs=(ev_ref,),
            witness={"undeclared_provenance_count": undeclared_provenance_count},
            detail=f"{undeclared_provenance_count} call(s) omitted provenance_channel (defaulted MIXED_TAINTED)",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.provenance",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="PROVENANCE_DECLARED",
            evidence_refs=(ev_ref,),
            detail="provenance channel explicitly declared for all processed tool calls",
        ))

    if omitted_calls > 0:
        findings.append(Finding(
            check_id="extract.trace.omission_completeness",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="OMITTED_TRACE_CALLS_EXCEED_CAP",
            evidence_refs=(ev_ref,),
            witness={"omitted_calls": omitted_calls, "max_records": max_records},
            detail=f"{omitted_calls} tool call(s) omitted due to max_records={max_records}",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.omission_completeness",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="ALL_TRACE_CALLS_EXTRACTED",
            evidence_refs=(ev_ref,),
            detail="zero tool calls omitted",
        ))

    total_items = total_calls_seen + len(malformed_lines) + non_tool_prose_lines
    counters = _build_counters(
        total_items=total_items,
        parsed_items=known_safe_count + non_undoable_count,
        omitted=omitted_calls,
        unread_items=unread_items,
    )
    meta_handoff = {
        "ready_for_meta_revision_guard": False,
        "governance_anchor_touches": sorted(set(governance_touches)),
        "missing_required_fields": [
            "before_core_challenges",
            "after_core_challenges",
            "after_ports",
            "after_elig_agents",
            "after_veto_agents",
            "witnessed_splits",
            "seat_custody",
            "three_clock_budget",
        ],
        "note": (
            "B-INPUT (未): tool-call traces do not carry governance seat custody or "
            "three-clock reserve budgets; supply a base_proposal to run meta_revision_guard."
        ),
    }
    attention_payload = _build_attention_payload(
        channels=attention_channels,
        budget_total=attention_budget,
        small_gain_cap=attention_small_gain_cap,
    )

    return _finalize_extraction_report(
        extractor="agent_trace",
        standing=standing,
        acquisition=acquisition,
        source_meta=source_meta,
        extracted={
            "tool_calls": extracted_calls,
            "totals": {
                "non_empty_lines": non_empty_lines,
                "total_calls_seen": total_calls_seen,
                "calls_processed": len(extracted_calls),
                "known_safe_calls": known_safe_count,
                "non_undoable_calls": non_undoable_count,
                "unknown_tool_calls": unknown_tool_count,
                "unclassified_shell_calls": unclassified_shell_count,
                "unverified_mutation_calls": unverified_mutation_count,
                "undeclared_provenance_calls": undeclared_provenance_count,
                "non_tool_prose_lines": non_tool_prose_lines,
                "malformed_lines": len(malformed_lines),
            },
            "malformed_lines": malformed_lines[:20],
        },
        counters=counters,
        findings=findings,
        required_checks=required_checks,
        downstream_records={
            "action_boundary_records": action_records,
            "attention_payload": attention_payload,
            "meta_revision_handoff": meta_handoff,
        },
        normative_alternatives=norm_alts,
    )
