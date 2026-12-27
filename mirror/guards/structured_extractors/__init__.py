"""Deterministic pre-entry structured extractors for Open Mirror (B-INPUT/L10)."""

from __future__ import annotations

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
from ._git_diff import *  # noqa: F401,F403
from ._git_diff import (
    _is_binary_untracked,
    _is_governance_anchor_path,
    _is_prose_path,
    _parse_numstat_per_file_z,
)
from ._agent_trace import *  # noqa: F401,F403
from ._agent_trace import (
    _arg_keys_for_tool,
    _classify_tool_call,
    _extract_arg_target,
)
from ._ci_receipt import *  # noqa: F401,F403
from ._ci_receipt import (
    _compute_manifest_self_sha256,
    _safe_resolve_under_root,
)




# ---------------------------------------------------------------------------
# Meta-Revision Handoff Bridge (Anti-Playhouse: never fabricates missing fields)
# ---------------------------------------------------------------------------

def _artifact_decision_finding(
    extraction_report: Mapping[str, Any],
    hard_breaches: Sequence[str],
) -> tuple[Finding, tuple[str, ...]]:
    """Convert an upstream extraction report's Decision into a non-masking bridge Finding."""
    subj = str(extraction_report.get("extractor") or "extractor")
    ext_dec = extraction_report.get("decision")
    if not isinstance(ext_dec, Mapping):
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="MISSING_EXTRACTION_DECISION",
                detail="extraction_report is missing a structured decision object",
            ),
            (),
        )
    ext_verdict = str(ext_dec.get("verdict") or "WEI")
    ext_status = str(ext_dec.get("overall_status") or "")
    ext_zone = str(ext_dec.get("zone") or "")
    ext_reasons = list(ext_dec.get("reasons") or ())
    ext_sacrificed = tuple(
        sorted(
            {
                str(a).strip()
                for a in (ext_dec.get("sacrificed_alternatives") or ())
                if isinstance(a, str) and a.strip()
            }
        )
    )

    if ext_verdict == "BEI" or hard_breaches:
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="OBSERVED_ARTIFACT_HARD_BREACH",
                witness={
                    "extraction_verdict": ext_verdict,
                    "extraction_reasons": ext_reasons,
                    "hard_breach_codes": list(hard_breaches),
                },
                detail="observed artifact extraction reported hard breach / BEI contradiction",
            ),
            ext_sacrificed,
        )
    if ext_status == "INVALID_INPUT":
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="OBSERVED_ARTIFACT_INVALID_INPUT",
                witness={"extraction_reasons": ext_reasons},
                detail="observed artifact extraction reported INVALID_INPUT",
            ),
            ext_sacrificed,
        )
    if ext_verdict == "QUE":
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.WITNESSED_GAP,
                reason_code="OBSERVED_ARTIFACT_WITNESSED_GAP",
                witness={"extraction_reasons": ext_reasons},
                detail="observed artifact extraction reported witnessed coverage gap (QUE)",
            ),
            ext_sacrificed,
        )
    if ext_verdict == "WEI" and ext_zone != "NORMATIVE_OPEN":
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.UNKNOWN,
                reason_code="OBSERVED_ARTIFACT_UNRESOLVED_WEI",
                witness={"extraction_reasons": ext_reasons},
                detail="observed artifact extraction left unresolved WEI / unread items",
            ),
            ext_sacrificed,
        )
    return (
        Finding(
            check_id="bridge.observed_artifact_integrity",
            subject_id=subj,
            state=CheckState.SATISFIED,
            reason_code="OBSERVED_ARTIFACT_CHECKS_SATISFIED",
            witness={"extraction_verdict": ext_verdict, "extraction_zone": ext_zone},
            detail="observed artifact structural checks satisfied without hard breach or unread gap",
        ),
        ext_sacrificed,
    )


def build_meta_revision_handoff(
    extraction_report: Mapping[str, Any],
    *,
    base_proposal: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Bridge an extraction report into `meta_revision_guard.evaluate_meta_revision_proposal`.

    When `base_proposal` is absent (and no valid embedded proposal exists),
    honestly fails closed (`WEI` / `META_REVISION_FIELDS_UNOBSERVED_IN_ARTIFACT`)
    instead of fabricating seat custody or three-clock budgets (`B-INPUT`, `未`), while
    preserving any upstream `BEI` / `INVALID_INPUT` / `NORMATIVE_OPEN` from
    `extraction_report["decision"]`.
    When `base_proposal` is supplied, validates it through `meta_revision_guard`
    and composes both decisions non-maskingly across all four verdicts and `独 ⊭`
    normative alternatives.
    """
    if not isinstance(extraction_report, Mapping):
        raise ValueError("extraction_report must be a mapping")
    if extraction_report.get("schema") != STRUCTURED_EXTRACTOR_SCHEMA:
        raise ValueError(
            f"extraction_report.schema must be {STRUCTURED_EXTRACTOR_SCHEMA!r}"
        )

    downstream = extraction_report.get("downstream_records") or {}
    handoff = downstream.get("meta_revision_handoff") if isinstance(downstream, Mapping) else {}
    touches = list(handoff.get("governance_anchor_touches") or ()) if isinstance(handoff, Mapping) else []
    hard_breaches = list(handoff.get("hard_breach_codes") or ()) if isinstance(handoff, Mapping) else []
    artifact_finding, ext_sacrificed = _artifact_decision_finding(extraction_report, hard_breaches)

    proposal_src: Mapping[str, Any] | None = base_proposal
    if proposal_src is None and isinstance(handoff, Mapping) and handoff.get("ready_for_meta_revision_guard") is True:
        emb = handoff.get("proposal")
        if isinstance(emb, Mapping):
            proposal_src = emb

    if proposal_src is None:
        dec = reduce_findings(
            [
                Finding(
                    check_id="bridge.meta_revision_inputs",
                    subject_id=str(extraction_report.get("extractor") or "extractor"),
                    state=CheckState.UNKNOWN,
                    reason_code="META_REVISION_FIELDS_UNOBSERVED_IN_ARTIFACT",
                    witness={"governance_anchor_touches": touches, "hard_breach_codes": hard_breaches},
                    detail=(
                        "artifact extraction alone does not supply core_challenges, "
                        "after_ports, seat_custody, or three_clock_budget (B-INPUT, 未)"
                    ),
                ),
                artifact_finding,
            ],
            ["bridge.meta_revision_inputs", "bridge.observed_artifact_integrity"],
            normative_alternatives=ext_sacrificed,
            default_evidence=EvidenceStanding.CALLER_DECLARED,
            allow_execution_when_satisfied=False,
            scope_note=DE30_EXTRACTOR_SCOPE_NOTE,
        )
        return {
            "schema": STRUCTURED_EXTRACTOR_SCHEMA,
            "bridge": "meta_revision_handoff",
            "ready_for_meta_revision_guard": False,
            "governance_anchor_touches": touches,
            "hard_breach_codes": hard_breaches,
            "decision": dec.to_dict(),
        }

    guard_report = evaluate_meta_revision_proposal(proposal_src)
    guard_dec = guard_report["decision"]
    guard_verdict = str(guard_dec.get("verdict") or "WEI")
    guard_status = str(guard_dec.get("overall_status") or "")
    guard_zone = str(guard_dec.get("zone") or "")
    guard_sacrificed = tuple(
        sorted(
            {
                str(a).strip()
                for a in (guard_dec.get("sacrificed_alternatives") or ())
                if isinstance(a, str) and a.strip()
            }
        )
    )
    combined_norm_alts = tuple(sorted(set(ext_sacrificed) | set(guard_sacrificed)))

    bridge_findings: list[Finding] = []
    prop_subj = str(proposal_src.get("proposal_id") or "proposal")
    if guard_verdict == "DING" or (guard_verdict == "WEI" and guard_zone == "NORMATIVE_OPEN"):
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.SATISFIED,
            reason_code="META_REVISION_GUARD_SATISFIED",
            witness={"guard_report_sha256": guard_report["report_sha256"]},
            detail="caller-anchored meta-revision proposal passed all 5 structural guard checks",
        ))
    elif guard_verdict == "BEI":
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.CONTRADICTED,
            reason_code="META_REVISION_GUARD_CONTRADICTED",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail="meta-revision guard detected hard anti-lockout violation",
        ))
    elif guard_status == "INVALID_INPUT":
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.INVALID_INPUT,
            reason_code="META_REVISION_GUARD_INVALID_INPUT",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail="meta-revision guard reported INVALID_INPUT",
        ))
    elif guard_verdict == "QUE":
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.WITNESSED_GAP,
            reason_code="META_REVISION_GUARD_WITNESSED_GAP",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail="meta-revision guard reported witnessed gap (QUE)",
        ))
    else:
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.UNKNOWN,
            reason_code="META_REVISION_GUARD_OPEN",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail=f"meta-revision guard returned {guard_verdict}",
        ))

    bridge_findings.append(artifact_finding)

    combined = reduce_findings(
        bridge_findings,
        ["bridge.meta_revision_guard", "bridge.observed_artifact_integrity"],
        normative_alternatives=combined_norm_alts,
        default_evidence=EvidenceStanding.CALLER_DECLARED,
        allow_execution_when_satisfied=False,
        scope_note=DE30_EXTRACTOR_SCOPE_NOTE,
    )
    return {
        "schema": STRUCTURED_EXTRACTOR_SCHEMA,
        "bridge": "meta_revision_handoff",
        "ready_for_meta_revision_guard": True,
        "governance_anchor_touches": touches,
        "hard_breach_codes": hard_breaches,
        "meta_revision_guard_report": guard_report,
        "decision": combined.to_dict(),
    }


def format_extraction_report(report: Mapping[str, Any]) -> str:
    """Render a compact deterministic text card for CLI and MCP display."""
    dec = report["decision"]
    cnt = report["counters"]
    labels = report["epistemic_labels"]
    reasons = ", ".join(dec.get("reasons") or ()) or "none"
    lines = [
        (
            f"[Open Mirror · Structured Extractor ({report['extractor']})] "
            f"{dec['verdict']} ({dec['zone']}) | standing={report['evidence_standing']} | "
            f"exit={dec['exit_code']}"
        ),
        (
            f"Counters: total={cnt['total_items']} parsed={cnt['parsed_items']} "
            f"omitted={cnt['omitted']} ({cnt['omitted_ratio']['exact']}) "
            f"unread={cnt['unread']} ({cnt['unread_ratio']['exact']})"
        ),
        f"Reasons : {reasons}",
        (
            f"Firewall: 验⊭ {labels['certification_firewall']} | "
            f"独⊭ {labels['normative_firewall']} | free_prose=False"
        ),
    ]
    return "\n".join(lines)
