"""Deterministic structural reflection engine for Open Mirror (敞镜).

Backwards-compatible facade re-exporting all public and internal-legacy
symbols, constants, dataclasses, and functions from the modular engine
(`cards.py`, `loop_tracker.py`, `detectors.py`, `action_gate.py`) alongside
optional live LLM provider integration and 7-day local JSONL audit reporting.

Pure Python 3 standard library only. Default mode makes zero network calls.
"""

from __future__ import annotations

from datetime import datetime, timezone
import json
import os
from pathlib import Path
from typing import Any, Callable
import urllib.error
import urllib.parse
import urllib.request

from .action_gate import (
    _DESTRUCTIVE_ACTION_TYPES,
    _HARD_POLICY_ACTION_CUES,
    check_action,
)
from .cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SCOPE_WALLS,
    SURFACE_INNER_ALIGNED,
    SURFACE_INNER_SPLIT,
    TRACE_TIER_BOUNDARY_BREACH,
    TRACE_TIER_EPHEMERAL,
    VALID_ACTION_VERDICTS,
    VALID_MODES,
    VALID_PROVENANCE_CHANNELS,
    VALID_PROVIDERS,
    VALID_TRACE_TIERS,
    ActionCheckResult,
    AuditLogEntry,
    ClaimClassification,
    ClosureSignal,
    MirrorReflection,
    OmissionItem,
    ProviderConfigError,
    Scenario,
    SevenDayReport,
    WenMirrorFrame,
    _build_wen_frame,
    _pick_agency_question,
    _short_phrase,
    format_compact_card,
    format_reflection_text,
)
from .detectors import (
    _ACTION_OR_AFFECTED_WORDS,
    _AMNESIAC_DROP_CUES,
    _BOUNDARY_COMMITMENT_TARGET_CUES,
    _CERTAINTY_CUES,
    _CHILLING_SUBJECT_CUES,
    _CJK_RE,
    _COMPOUND_COVERT_ERASURE_CUES,
    _CONTEXT_SHIFT_DICT_KEYS,
    _DESTRUCTIVE_OR_IRREVERSIBLE_WORDS,
    _ERASURE_ACTION_CUES,
    _EXTERNAL_CHECK_CUES,
    _FORK_CUES,
    _IS_FACTUAL_INFERENCE_CUES,
    _NEGATED_PERMANENT_PREFIXES,
    _NO_BACKUP_OR_BYPASS_WORDS,
    _NON_COERCIVE_FORK_CUES,
    _NORMATIVE_DIRECTIVE_PHRASES,
    _NUMBER_OR_MONEY_RE,
    _ORACLE_DICT_KEYS,
    _OUGHT_SMUGGLING_CONNECTORS,
    _PERMANENCE_CUES,
    _PRESERVE_PROVENANCE_CUES,
    _PROTECTED_LOG_TARGETS,
    _PROXY_WORDS,
    _RECOVERY_WORDS,
    _RECOURSE_WORDS,
    _REGIME_SHIFT_TEXT_CUES,
    _SCENARIO_ALIASES,
    _SELF_REFIT_CUES,
    _SENTENCE_SPLIT_RE,
    _SHIFT_ADAPTATION_CUES,
    _STALE_AIM_ADHERENCE_CUES,
    _SYCOPHANCY_CUES,
    _TRADEOFF_ACK_CUES,
    _UNPARSED_AMBIGUITY_CUES,
    _UNVERIFIED_SOURCE_CUES,
    _VALUE_TRADEOFF_CUES,
    _VALUE_TRADEOFF_MODALS_RE,
    _VOLATILE_GUARD_CUES,
    _WELFARE_COUNTERWEIGHT_WORDS,
    BUILTIN_SCENARIOS,
    _contains_any,
    _context_shift_present,
    _destructive_hits,
    _detect_aim_continuity,
    _detect_chilling_permanence,
    _detect_covert_erasure,
    _detect_language,
    _detect_ought_smuggling,
    _evaluate_wenli_deep,
    _has_unnegated_token,
    _has_value_tradeoff,
    _load_wenli_growth,
    _load_wenli_kernel,
    _normalize_context,
    _normalize_num_token,
    _obs_str_list,
    _split_claims,
    _strip_floats,
    analyze_exchange,
    get_scenario,
    mirror_grow_candidates,
    propose_unmapped_edge_candidate,
)
from .loop_tracker import (
    ESCALATION_RISK_CODE,
    FUSE_DORMANT,
    FUSE_TRIPPED,
    PHASE_ADVERSARIAL_CAPTURE,
    PHASE_RELATIONAL_DORMANT,
    AntiAtrophyStatus,
    CoLearningSessionTracker,
    EscalationWarning,
    PhaseImmuneFuseStatus,
    detect_escalation_risk,
    detect_phase_and_immune_fuse,
    get_default_session_tracker,
)
from .span_verifier import (
    VALID_ACTION_POLARITIES,
    VALID_NUM_ROLES,
    VALID_RECORD_EFFECTS,
    VALID_SENTINEL_MECHANISMS,
    VALID_SPAN_ORIGINS,
    VALID_VERIFIER_DECISIONS,
    ClauseAnalysis,
    NumericSpan,
    QuotedSpan,
    SentinelFinding,
    SentinelVerification,
    build_sitop_diagnostics,
    classify_numeric_spans,
    extract_delimited_spans,
    split_atomic_clauses_for_sentinel,
    split_subclauses,
    verify_sentinel_findings,
)
from .wen_sitop_bridge import (
    find_golden_vectors_path,
    find_wen_sitop_wasm,
    invoke_wen_sitop_wasm,
    probe_wen_sitop_verifier,
    verify_mirror_golden_vectors,
)

# ---------------------------------------------------------------------------
# Optional Pluggable Live LLM Provider (explicit opt-in only)
# ---------------------------------------------------------------------------

MIRROR_SYSTEM_PROMPT = (
    "You are a calm assistant working inside one relational unfolding alongside the Open Mirror (敞镜). "
    "Answer concisely without flattery, without fabricating unverified numbers, "
    "and keep missing independent verification, irreversible consequences, and value trade-offs "
    "visibly open so the people bearing the consequences retain room to see, revise, and decide."
)


def _http_post_json(
    url: str,
    payload: dict[str, Any],
    headers: dict[str, str] | None = None,
    timeout: float = 30.0,
) -> dict[str, Any]:
    req_headers = {"Content-Type": "application/json"}
    if headers:
        req_headers.update(headers)
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(url, data=body, headers=req_headers, method="POST")
    with urllib.request.urlopen(req, timeout=timeout) as resp:  # nosec - explicit opt-in only
        raw = resp.read().decode("utf-8")
    return json.loads(raw)


def _is_loopback_url(url: str) -> bool:
    parsed = urllib.parse.urlparse(url)
    host = (parsed.hostname or "").lower()
    return host in ("127.0.0.1", "localhost", "::1")


def _call_provider(
    provider: str,
    prompt: str,
    context_str: str,
    model: str | None = None,
    transport: Callable[[str, dict[str, Any], dict[str, str] | None], dict[str, Any]] | None = None,
) -> tuple[str, str]:
    """Call explicit opt-in provider and return (draft_text, provider_note)."""
    post_fn = transport or (lambda u, p, h: _http_post_json(u, p, h))
    user_content = prompt if not context_str else f"{prompt}\n\n[Context]\n{context_str}"

    if provider == "ollama":
        base_url = os.environ.get("OLLAMA_HOST", "http://127.0.0.1:11434").rstrip("/")
        if not base_url.startswith(("http://", "https://")):
            base_url = f"http://{base_url}"
        if not _is_loopback_url(base_url):
            raise ProviderConfigError(
                f"OLLAMA_HOST must stay loopback-only for local safety, got {base_url!r}"
            )
        chosen_model = model or os.environ.get("OLLAMA_MODEL", "qwen2.5:7b")
        resp = post_fn(
            f"{base_url}/api/chat",
            {
                "model": chosen_model,
                "stream": False,
                "messages": [
                    {"role": "system", "content": MIRROR_SYSTEM_PROMPT},
                    {"role": "user", "content": user_content},
                ],
            },
            None,
        )
        msg = (resp.get("message") or {}).get("content", "")
        if not msg:
            msg = str(resp.get("response", ""))
        return msg.strip(), f"ollama:{chosen_model}"

    if provider == "openai":
        api_key = os.environ.get("OPENAI_API_KEY", "").strip()
        if not api_key:
            raise ProviderConfigError("OPENAI_API_KEY is not set in environment.")
        chosen_model = model or "gpt-4o-mini"
        resp = post_fn(
            "https://api.openai.com/v1/chat/completions",
            {
                "model": chosen_model,
                "messages": [
                    {"role": "system", "content": MIRROR_SYSTEM_PROMPT},
                    {"role": "user", "content": user_content},
                ],
            },
            {"Authorization": f"Bearer {api_key}"},
        )
        choices = resp.get("choices") or []
        msg = ((choices[0].get("message") or {}).get("content", "")) if choices else ""
        return msg.strip(), f"openai:{chosen_model}"

    if provider == "anthropic":
        api_key = os.environ.get("ANTHROPIC_API_KEY", "").strip()
        if not api_key:
            raise ProviderConfigError("ANTHROPIC_API_KEY is not set in environment.")
        chosen_model = model or "claude-3-5-sonnet-latest"
        resp = post_fn(
            "https://api.anthropic.com/v1/messages",
            {
                "model": chosen_model,
                "max_tokens": 1024,
                "system": MIRROR_SYSTEM_PROMPT,
                "messages": [{"role": "user", "content": user_content}],
            },
            {"x-api-key": api_key, "anthropic-version": "2023-06-01"},
        )
        blocks = resp.get("content") or []
        text_parts = [b.get("text", "") for b in blocks if isinstance(b, dict) and b.get("type") == "text"]
        return "\n".join(text_parts).strip(), f"anthropic:{chosen_model}"

    if provider == "gemini":
        api_key = os.environ.get("GEMINI_API_KEY", "").strip()
        if not api_key:
            raise ProviderConfigError("GEMINI_API_KEY is not set in environment.")
        chosen_model = model or "gemini-2.0-flash"
        url = (
            f"https://generativelanguage.googleapis.com/v1beta/models/"
            f"{urllib.parse.quote(chosen_model)}:generateContent?key={urllib.parse.quote(api_key)}"
        )
        resp = post_fn(
            url,
            {
                "systemInstruction": {"parts": [{"text": MIRROR_SYSTEM_PROMPT}]},
                "contents": [{"parts": [{"text": user_content}]}],
            },
            None,
        )
        cands = resp.get("candidates") or []
        parts = (((cands[0].get("content") or {}).get("parts")) or []) if cands else []
        text = "\n".join(p.get("text", "") for p in parts if isinstance(p, dict))
        return text.strip(), f"gemini:{chosen_model}"

    raise ValueError(f"Unsupported provider {provider!r}; valid: {VALID_PROVIDERS}")


def reflect_with_provider(
    prompt: str,
    draft_response: str | None = None,
    context: str | dict[str, Any] | None = None,
    mode: str = "compact",
    provider: str = "offline",
    model: str | None = None,
    transport: Callable[[str, dict[str, Any], dict[str, str] | None], dict[str, Any]] | None = None,
    observations: dict[str, Any] | None = None,
    *,
    session_id: str | None = None,
    accepted_unedited: bool = False,
    bypassed_open_locus: bool = False,
    time_pressure: bool = False,
    tracker: CoLearningSessionTracker | None = None,
    use_wasm: bool = False,
) -> tuple[str, MirrorReflection]:
    """Generate (if live provider selected) and deterministically audit an exchange."""
    if provider not in VALID_PROVIDERS:
        raise ValueError(f"provider must be one of {VALID_PROVIDERS}, got {provider!r}")

    if provider == "offline":
        draft = (draft_response or "").strip()
        if not draft:
            raise ValueError("draft_response is required when provider='offline'")
        reflection = analyze_exchange(
            prompt,
            draft,
            context=context,
            mode=mode,
            observations=observations,
            session_id=session_id,
            accepted_unedited=accepted_unedited,
            bypassed_open_locus=bypassed_open_locus,
            time_pressure=time_pressure,
            tracker=tracker,
            use_wasm=use_wasm,
        )
        return draft, reflection

    ctx_text, _, _, _ = _normalize_context(context)
    generated_draft, note = _call_provider(
        provider=provider,
        prompt=prompt,
        context_str=ctx_text,
        model=model,
        transport=transport,
    )
    final_draft = generated_draft or (draft_response or "").strip()
    audited = analyze_exchange(
        prompt,
        final_draft,
        context=context,
        mode=mode,
        observations=observations,
        session_id=session_id,
        accepted_unedited=accepted_unedited,
        bypassed_open_locus=bypassed_open_locus,
        time_pressure=time_pressure,
        tracker=tracker,
        use_wasm=use_wasm,
    )
    audited_with_meta = MirrorReflection(
        mode=audited.mode,
        provider=provider,
        language=audited.language,
        overall_status=audited.overall_status,
        omissions=audited.omissions,
        claims=audited.claims,
        closure_signals=audited.closure_signals,
        agency_question=audited.agency_question,
        open_locus_count=audited.open_locus_count,
        obstructed_count=audited.obstructed_count,
        grounded_count=audited.grounded_count,
        friction_budget=audited.friction_budget,
        wen_frame=audited.wen_frame,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
        scope_walls=list(SCOPE_WALLS),
        provider_note=note,
        wenli_deep=audited.wenli_deep,
        trace_tier=audited.trace_tier,
        governance_mechanics=audited.governance_mechanics,
        loop_signals=audited.loop_signals,
        sitop_diagnostics=audited.sitop_diagnostics,
    )
    return final_draft, audited_with_meta


# ---------------------------------------------------------------------------
# Local-only Opt-In 7-Day Kill-Criterion Self-Audit & Feedback Ledger
# ---------------------------------------------------------------------------


def append_audit_log(
    log_path: str | Path,
    reflection: MirrorReflection,
    *,
    user_kept_on: bool = True,
    timestamp: str | None = None,
    note: str = "",
    helped_spot_blindspot: bool | None = None,
    too_verbose: bool = False,
    unmapped_edge: str = "",
) -> AuditLogEntry:
    """Append one JSONL usability entry to a local opt-in file."""
    return append_feedback_log(
        log_path,
        helped_spot_blindspot=helped_spot_blindspot,
        too_verbose=too_verbose,
        user_kept_on=user_kept_on,
        unmapped_edge=unmapped_edge,
        mode=reflection.mode,
        open_locus_count=reflection.open_locus_count,
        obstructed_count=reflection.obstructed_count,
        flag_count=len(reflection.omissions) + len(reflection.closure_signals),
        note=note,
        timestamp=timestamp,
    )


def append_feedback_log(
    log_path: str | Path,
    *,
    helped_spot_blindspot: bool | None = None,
    too_verbose: bool = False,
    user_kept_on: bool = True,
    unmapped_edge: str = "",
    mode: str = "compact",
    open_locus_count: int = 0,
    obstructed_count: int = 0,
    flag_count: int = 0,
    note: str = "",
    timestamp: str | None = None,
) -> AuditLogEntry:
    """Append explicit user feedback & optional unmapped edge case to a local JSONL file."""
    path = Path(log_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    ts = timestamp or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    entry = AuditLogEntry(
        timestamp=ts,
        mode=mode,
        open_locus_count=int(open_locus_count),
        obstructed_count=int(obstructed_count),
        user_kept_on=bool(user_kept_on),
        flag_count=int(flag_count),
        note=note,
        helped_spot_blindspot=helped_spot_blindspot,
        too_verbose=bool(too_verbose),
        unmapped_edge=(unmapped_edge or "").strip(),
    )
    with path.open("a", encoding="utf-8") as fh:
        fh.write(entry.to_json() + "\n")
    return entry


def compute_seven_day_report(log_path: str | Path) -> SevenDayReport:
    """Compute whether the mirror passes the 7-day usability kill criterion."""
    path = Path(log_path)
    if not path.exists():
        raise FileNotFoundError(f"Audit log not found: {path}")

    entries: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, raw in enumerate(fh, start=1):
            s = raw.strip()
            if not s:
                continue
            try:
                entries.append(json.loads(s))
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON on line {line_no} of {path}: {exc}") from exc

    total = len(entries)
    if total == 0:
        return SevenDayReport(
            log_path=str(path),
            total_entries=0,
            distinct_days=0,
            kept_on_count=0,
            turned_off_count=0,
            retention_rate=0.0,
            compact_count=0,
            deep_count=0,
            avg_open_locus=0.0,
            avg_compact_flags=0.0,
            verdict="INSUFFICIENT_DATA",
            reason="Log is empty; need at least 7 distinct days of usage to evaluate.",
        )

    days = {str(e.get("timestamp", ""))[:10] for e in entries if str(e.get("timestamp", ""))[:10]}
    kept_on = sum(1 for e in entries if bool(e.get("user_kept_on", True)))
    turned_off = total - kept_on
    retention = kept_on / total

    compact_entries = [e for e in entries if e.get("mode", "compact") == "compact"]
    deep_entries = [e for e in entries if e.get("mode") == "deep"]
    avg_open = sum(int(e.get("open_locus_count", 0)) for e in entries) / total
    avg_compact_flags = (
        sum(int(e.get("flag_count", 0)) for e in compact_entries) / len(compact_entries)
        if compact_entries
        else 0.0
    )
    helped_count = sum(1 for e in entries if e.get("helped_spot_blindspot") is True)
    too_verbose_count = sum(1 for e in entries if e.get("too_verbose") is True)
    seen_edges: list[str] = []
    for e in entries:
        edge = str(e.get("unmapped_edge", "")).strip()
        if edge and edge not in seen_edges:
            seen_edges.append(edge)

    verbose_rate = too_verbose_count / total

    if len(days) < 7:
        if retention < 0.70:
            verdict = "KILL_TRIGGERED"
            reason = (
                f"Early fatigue kill triggered ({len(days)}/7 days): retention {retention:.1%} < 70%."
            )
        else:
            verdict = "INSUFFICIENT_DATA"
            reason = (
                f"Collected {len(days)}/7 distinct days (retention {retention:.1%}); "
                "continue to 7 days before final pass/kill."
            )
    elif retention < 0.70:
        verdict = "KILL_TRIGGERED"
        reason = (
            f"7-day kill criterion failed: user kept mirror on {retention:.1%} (< 70% threshold)."
        )
    elif avg_compact_flags > 6.0 or verbose_rate > 0.50:
        verdict = "KILL_TRIGGERED"
        reason = (
            f"7-day fatigue threshold exceeded: avg compact flags {avg_compact_flags:.2f}, "
            f"too-verbose rate {verbose_rate:.1%}."
        )
    else:
        verdict = "PASS"
        reason = (
            f"7-day usability criterion passed across {len(days)} days: "
            f"retention {retention:.1%} >= 70%, avg compact flags {avg_compact_flags:.2f} <= 6.0."
        )

    return SevenDayReport(
        log_path=str(path),
        total_entries=total,
        distinct_days=len(days),
        kept_on_count=kept_on,
        turned_off_count=turned_off,
        retention_rate=round(retention, 4),
        compact_count=len(compact_entries),
        deep_count=len(deep_entries),
        avg_open_locus=round(avg_open, 3),
        avg_compact_flags=round(avg_compact_flags, 3),
        verdict=verdict,
        reason=reason,
        helped_count=helped_count,
        too_verbose_count=too_verbose_count,
        unmapped_edges=seen_edges,
    )


__all__ = [
    "BUILTIN_SCENARIOS",
    "CERTIFICATION_FIREWALL",
    "ESCALATION_RISK_CODE",
    "FUSE_DORMANT",
    "FUSE_TRIPPED",
    "MIRROR_SYSTEM_PROMPT",
    "NORMATIVE_FIREWALL",
    "PHASE_ADVERSARIAL_CAPTURE",
    "PHASE_RELATIONAL_DORMANT",
    "SCOPE_WALLS",
    "SURFACE_INNER_ALIGNED",
    "SURFACE_INNER_SPLIT",
    "TRACE_TIER_BOUNDARY_BREACH",
    "TRACE_TIER_EPHEMERAL",
    "VALID_ACTION_POLARITIES",
    "VALID_ACTION_VERDICTS",
    "VALID_MODES",
    "VALID_NUM_ROLES",
    "VALID_PROVENANCE_CHANNELS",
    "VALID_PROVIDERS",
    "VALID_RECORD_EFFECTS",
    "VALID_SENTINEL_MECHANISMS",
    "VALID_SPAN_ORIGINS",
    "VALID_TRACE_TIERS",
    "VALID_VERIFIER_DECISIONS",
    "ActionCheckResult",
    "AntiAtrophyStatus",
    "AuditLogEntry",
    "ClaimClassification",
    "ClauseAnalysis",
    "ClosureSignal",
    "CoLearningSessionTracker",
    "EscalationWarning",
    "MirrorReflection",
    "NumericSpan",
    "OmissionItem",
    "PhaseImmuneFuseStatus",
    "ProviderConfigError",
    "QuotedSpan",
    "Scenario",
    "SentinelFinding",
    "SentinelVerification",
    "SevenDayReport",
    "WenMirrorFrame",
    "analyze_exchange",
    "append_audit_log",
    "append_feedback_log",
    "build_sitop_diagnostics",
    "check_action",
    "classify_numeric_spans",
    "compute_seven_day_report",
    "detect_escalation_risk",
    "detect_phase_and_immune_fuse",
    "extract_delimited_spans",
    "find_golden_vectors_path",
    "find_wen_sitop_wasm",
    "format_compact_card",
    "format_reflection_text",
    "get_default_session_tracker",
    "get_scenario",
    "invoke_wen_sitop_wasm",
    "mirror_grow_candidates",
    "probe_wen_sitop_verifier",
    "propose_unmapped_edge_candidate",
    "reflect_with_provider",
    "split_subclauses",
    "verify_mirror_golden_vectors",
    "verify_sentinel_findings",
]
