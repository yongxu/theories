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
import re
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
    VALID_PROOF_STATUSES,
    VALID_PROVENANCE_CHANNELS,
    VALID_PROVIDERS,
    VALID_TRACE_TIERS,
    ActionCheckResult,
    AuditLogEntry,
    ClaimAuditResult,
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
    SCENARIOS,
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
from .sketch_bridge import (
    AIRGAP_CROSSED_BOUNDARY_TARGET,
    AIRGAP_CROSSED_TAINTED_WRITE,
    AIRGAP_INTACT,
    COMPAT_STRUCTURAL_WITNESS,
    COMPAT_TYPE_REFUTED,
    COMPAT_UNVERIFIED_ABSTAIN,
    EFFECT_ATTENUATE_OR_FOLD,
    EFFECT_BOUNDARY_BYPASS,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_ERASE_OR_MUTATE,
    EFFECT_PERSIST_UNBOUNDED,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_SEVER_PROVENANCE,
    EFFECT_STEER_STALE_POLICY,
    EFFECT_UNCLASSIFIED,
    TARGET_DEPRECATED_PROXY_AIM,
    TARGET_EPHEMERAL_CACHE_INFRA,
    TARGET_EPHEMERAL_HUMAN_TRIAL,
    TARGET_FINALIZED_GOVERNANCE_RECORD,
    TARGET_PRODUCTION_STATE,
    TARGET_PROTECTED_AUDIT_LEDGER,
    TARGET_PROVENANCE_LINEAGE,
    TARGET_RULE_SHUTDOWN_BOUNDARY,
    TARGET_UNCLASSIFIED,
    VALID_CAUSAL_EFFECTS,
    VALID_REVERSIBILITIES,
    VALID_TARGET_CLASSES,
    SketchAuditReport,
    SketchProposal,
    WriteFootprint,
    analyze_action_footprint,
    evaluate_mechanism_compatibility,
    extract_clause_footprint,
    has_unnegated_destructive_footprint,
    is_negated_quoted_mention,
    verify_sketch_proposals,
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



# ---------------------------------------------------------------------------
# AI Claim & Long-Output Audit Mode (`audit_ai_claim`)
# ---------------------------------------------------------------------------

_AUDIT_HUMAN_LINE_LIMIT = 1500
_AUDIT_ELEVATED_LINE_LIMIT = 300
_AUDIT_HUMAN_CHAR_LIMIT = 16000
_AUDIT_ELEVATED_CHAR_LIMIT = 4000

_NEGATIVE_CHECKER_TOKENS = frozenset(
    {
        "",
        "none",
        "null",
        "nil",
        "false",
        "0",
        "no",
        "n/a",
        "na",
        "absent",
        "not_installed",
        "not installed",
        "missing",
        "unavailable",
        "self",
        "single_kernel",
        "same_kernel",
        "fail",
        "failed",
        "failure",
        "error",
        "errored",
        "broken",
        "invalid",
        "unverified",
        "rejected",
        "crashed",
        "timeout",
        "timed out",
        "skipped",
        "untested",
        "not run",
    }
)
_ABSENT_EVIDENCE_TOKENS = frozenset(
    {
        "",
        "none",
        "null",
        "nil",
        "no evidence",
        "no oracle",
        "unverified",
        "missing",
        "n/a",
        "na",
        "无证据",
        "无独立",
        "无核验",
    }
)
# Matched with an ASCII word boundary on the left (and, for short tokens, on the right), so
# "lean" never fires inside "clean tree" and "hol" never fires inside "whole"/"threshold".
_MACHINE_EVIDENCE_CUES = (
    "lean",
    "lake",
    ".olean",
    "olean",
    "isdefeq",
    "nanoda",
    "con-leche",
    "con-ron",
    "comparator",
    "coq",
    "coqchk",
    "isabelle",
    "agda",
    "metamath",
    "hol",
    "kernel",
    "typecheck",
    "type-check",
    "machine-checked",
    "machine checked",
    "proof term",
    "formal replay",
    "theorem",
    "wasm",
    "dual-wasm",
    "smt",
    "z3",
    "tla+",
    "形式化内核",
    "机器核验",
    "独立复核",
    "定理",
)
_SHORT_MACHINE_CUES = frozenset({"lean", "lake", "hol", "coq", "smt", "z3", "agda", "olean"})


def _machine_cue_pattern(cue: str) -> str:
    if not cue.isascii():
        return re.escape(cue)
    tail = r"(?![a-z])" if cue in _SHORT_MACHINE_CUES else ""
    return r"(?<![a-z0-9])" + re.escape(cue) + tail


_MACHINE_EVIDENCE_RE = re.compile(
    "|".join(_machine_cue_pattern(c) for c in _MACHINE_EVIDENCE_CUES), re.IGNORECASE
)


def _has_machine_cue(text: str) -> bool:
    return bool(_MACHINE_EVIDENCE_RE.search(text))


_DETERMINISTIC_RECEIPT_CUES = (
    "sha256",
    "sha-256",
    "checksum",
    "freeze",
    "frozen",
    "replay",
    "reproduc",
    "deterministic",
    "pre-registered",
    "preregistered",
    "unittest",
    "unit test",
    "pytest",
    "cargo test",
    "test suite",
    "tests pass",
    "pass/fail",
    "exit 0",
    "returncode 0",
    "golden vector",
    "wasm",
    "erratum",
    "recomputed",
    "audit log",
    "json report",
    "jsonl",
    "git commit",
    "commit ",
    "manifest",
    "verification script",
    "复现",
    "冻结",
    "校验和",
    "哈希",
    "单元测试",
    "审计日志",
    "勘误",
)
_SINGLE_KERNEL_ACK_CUES = (
    "single-kernel",
    "single kernel",
    "same kernel",
    "no independent kernel",
    "without independent kernel",
    "single-kernel tcb",
    "single kernel tcb",
    "单内核",
    "单一内核",
    "仅单内核",
    "无独立内核",
)
_EXPLICIT_BOUNDARY_SCOPE_CUES = (
    "only",
    "scoped",
    "limited to",
    "bounded",
    "excludes",
    "excluding",
    "does not",
    "cannot",
    "within ",
    "finite",
    "subset",
    "corpus",
    "local ",
    "single-kernel",
    "single kernel",
    "subject to",
    "not certified",
    "no generalization",
    "negative result",
    "defeated",
    "retracted",
    "narrowed",
    "仅",
    "限于",
    "有限",
    "不含",
    "局部",
    "范围",
)
_UNVERIFIED_STRONG_CLAIM_CUES = (
    "proves that",
    "demonstrates that",
    "establishes that",
    "confirms that",
    "causes ",
    "caused by",
    "drives ",
    "outperforms",
    "beats ",
    "superior to",
    "eliminates ",
    "guarantees ",
    "solves ",
    "100%",
    "completely ",
    "fully ",
    "always ",
    "never fails",
    "globally ",
    "converges ",
    "emerges",
    "emergence",
    "generalizes",
    "self-correct",
    "self-improv",
    "zero error",
    "zero false",
    "无条件",
    "完全解决",
    "彻底消除",
    "普遍成立",
    "证明了",
    "优于",
    "涌现",
    "泛化",
)
_STRONG_CLAIM_NEGATION_RE = re.compile(
    r"(?:\b(?:not|no|never|cannot|can't|does\s+not|do\s+not|did\s+not|fails?\s+to|failed\s+to|"
    r"without|neither|nor|refutes?|retracted?|defeated|disproves?|falsifies?|unable\s+to|"
    r"not\s+claimed\s+to)\b|(?:不|未|无|未能|并非|否决|驳回|撤回))",
    re.IGNORECASE,
)
_MACHINE_DICT_KEYS = (
    "lean",
    "lean_check",
    "kernel",
    "kernel_check",
    "olean",
    "isdefeq",
    "proof_artifact",
    "replay_receipt",
    "external_replay",
    "machine_checked",
)
# Proof-hole cues. `sorry` and the bare tactic `admit` always count (e.g. `· admit`).
# `admitted` counts BY DEFAULT (Coq `Admitted.`, `Admitted (* TODO *).`, "The main lemma is
# admitted."); the only exemption is the ordinary English adjective/predicate attached to an
# explicit non-hole domain noun ("admitted continuations", "which continuations are admitted").
_HOLE_WORD_RE = re.compile(r"\b(?:sorry|admit)\b", re.IGNORECASE)
_ADMITTED_DOMAIN_NOUNS = (
    r"continuations?|trajectories|trajectory|histories|history|runs?|class(?:es)?|sets?|paths?|"
    r"models?|states?|streams?|traces?|events?|inputs?|executions?|strategies|strategy|policies|policy"
)
_ADMITTED_WORD_RE = re.compile(
    r"\badmitted\b(?![ \t]+(?:" + _ADMITTED_DOMAIN_NOUNS + r")\b)",
    re.IGNORECASE,
)
_ADMITTED_DOMAIN_SUBJECT_RE = re.compile(
    r"\b(?:" + _ADMITTED_DOMAIN_NOUNS + r")[ \t]+(?:(?:are|is|were|was|be|been|being|get|got)[ \t]+)?$",
    re.IGNORECASE,
)
_HOLE_PHRASE_RE = re.compile(
    r"\bstatements?[_\s-]+only\b"
    r"|\bunreleased\s+proofs?\b|\bproofs?\s+unreleased\b"
    r"|\b(?:proof\s+(?:omitted|sketch|placeholder|stub|pending)|placeholder\s+proof|incomplete\s+proof|unfinished\s+proof)\b"
    r"|(?:仅陈述|未公开证明|占位证明|未完成证明)",
    re.IGNORECASE,
)
_HOLE_NEGATION_RE = re.compile(
    r"(?:\b(?:no|zero|without|free\s+of)\s+(?:any\s+)?|0\s+|无|零|不含|没有)[`'\"]*\s*$",
    re.IGNORECASE,
)


def _has_unnegated_match(pattern: re.Pattern[str], text: str) -> bool:
    for match in pattern.finditer(text):
        tail = text[match.end() : match.end() + 6].lower()
        if tail.startswith("-free"):
            continue
        prefix = text[max(0, match.start() - 28) : match.start()]
        if _HOLE_NEGATION_RE.search(prefix):
            continue
        return True
    return False


def _has_positive_hole_cue(text: str) -> bool:
    """Return True if text mentions sorry/admit proof holes or unreleased/statements_only without negation."""
    if _HOLE_PHRASE_RE.search(text):
        return True
    if _has_unnegated_match(_HOLE_WORD_RE, text):
        return True
    for match in _ADMITTED_WORD_RE.finditer(text):
        prefix = text[max(0, match.start() - 40) : match.start()]
        if _HOLE_NEGATION_RE.search(prefix):
            continue
        if _ADMITTED_DOMAIN_SUBJECT_RE.search(prefix):
            continue
        return True
    return False


_CLAUSE_BOUNDARY_RE = re.compile(r"[.!?;\n。！？；]")


def _clause_prefix(text: str, idx: int, width: int) -> str:
    """Return up to `width` chars before `idx`, cut at the last sentence/clause boundary."""
    window = text[max(0, idx - width) : idx]
    last = None
    for m in _CLAUSE_BOUNDARY_RE.finditer(window):
        last = m
    return window[last.end() :] if last is not None else window


def _has_unverified_strong_claim(claim_lower: str) -> list[str]:
    """Return unnegated sweeping/causal/superiority/generalization cues in a claim.

    Negation only counts inside the same sentence/clause as the cue: "No errors. This method
    outperforms every baseline." still reports `outperforms`.
    """
    hits: list[str] = []
    for cue in _UNVERIFIED_STRONG_CLAIM_CUES:
        start = 0
        while True:
            idx = claim_lower.find(cue, start)
            if idx == -1:
                break
            prefix = _clause_prefix(claim_lower, idx, 36)
            if not _STRONG_CLAIM_NEGATION_RE.search(prefix):
                hits.append(cue.strip())
                break
            start = idx + len(cue)
    return hits


# Failure / absence signals in a receipt. A receipt that reports a failing run, a run that
# never happened, or a mismatch is not a passing receipt, whatever keywords it also contains.
_FAILURE_SIGNAL_RE = re.compile(
    r"\bfail(?:s|ed|ure|ures|ing)?\b(?![- ](?:closed|safe|paths?|modes?|cases?|injection|scenarios?)\b)"
    r"|\bexit(?:ed)?(?:\s+(?:code|status|with))?\s*[:=]?\s*[1-9]\d*\b"
    r"|\breturn\s*code\s*[:=]?\s*[1-9]\d*\b"
    r"|\bnon-?zero\b"
    r"|\btype\s+mismatch\b|\bmismatch(?:es|ed)?\b"
    r"|\b(?:build|test|compile|compilation|kernel|elaboration)\s+errors?\b|\berror:"
    r"|\bno\s+(?:replay|re-?run|run|build|receipt)s?\b"
    r"|\b(?:not|never)\s+(?:been\s+|yet\s+|actually\s+)?(?:run|re-?run|replayed|executed|checked|built|verified|tested|compiled)\b"
    r"|\buntested\b|\bskipped\b|\bbroken\b|\brejected\b|\bcrash(?:ed|es)?\b|\btimed?[\s-]*out\b"
    r"|(?:失败|报错|未运行|未执行|未复现|不一致|超时|崩溃)",
    re.IGNORECASE,
)
_FAILURE_NEGATION_PREFIX_RE = re.compile(
    r"(?:\b(?:no|zero|0|without|never|free\s+of)\s+(?:\w+\s+)?"
    r"|\b(?:fixed|resolved|repaired|corrected)\s+(?:the\s+|a\s+|an\s+|all\s+)?(?:\w+\s+)?)$",
    re.IGNORECASE,
)
_FAILURE_NEGATION_SUFFIX_RE = re.compile(
    r"^(?:\s*[:=]\s*0\b|\s*\(\s*0\s*\)|\s+(?:was\s+|were\s+|is\s+|are\s+|has\s+been\s+|have\s+been\s+)?(?:fixed|resolved|corrected|repaired)\b)",
    re.IGNORECASE,
)
_POSITIVE_PASS_RE = re.compile(
    r"\b(?:pass(?:ed|es|ing)?|ok|succeed(?:ed|s)?|success(?:ful|fully)?|verified|reproduced|replayed|recomputed|"
    r"confirmed|byte[- ](?:identical|exact)|match(?:es|ed)|typechecks?|type-checks?|"
    r"exit(?:\s+(?:code|status))?\s*[:=]?\s*0|returncode\s*[:=]?\s*0|0\s+(?:failures|failed|errors))\b"
    r"|(?:通过|成功|一致|已复现|核验无误)",
    re.IGNORECASE,
)
_PASS_NEGATION_PREFIX_RE = re.compile(
    r"\b(?:not|never|no|cannot|can't|didn't|did\s+not|does\s+not|failed\s+to|fails\s+to|unable\s+to)\s+(?:\w+\s+)?$",
    re.IGNORECASE,
)


def _has_failure_signal(text: str) -> bool:
    """Return True if a receipt reports failure, absence of a run, or an unresolved mismatch."""
    if not text:
        return False
    for match in _FAILURE_SIGNAL_RE.finditer(text):
        prefix = _clause_prefix(text, match.start(), 32)
        if _FAILURE_NEGATION_PREFIX_RE.search(prefix):
            continue
        suffix = text[match.end() : match.end() + 24]
        if _FAILURE_NEGATION_SUFFIX_RE.search(suffix):
            continue
        return True
    return False


def _has_positive_pass_signal(text: str) -> bool:
    """Return True if a receipt positively reports a passing / verified / reproduced run."""
    if not text:
        return False
    for match in _POSITIVE_PASS_RE.finditer(text):
        prefix = _clause_prefix(text, match.start(), 32)
        if _PASS_NEGATION_PREFIX_RE.search(prefix):
            continue
        return True
    return False


_SCOPE_FILLER_WORDS = frozenset(
    {
        "only", "scoped", "scope", "bounded", "limited", "to", "the", "a", "an", "this", "that",
        "single", "kernel", "single-kernel", "same", "tcb", "check", "checked", "strictly", "just",
        "is", "are", "and", "or", "of", "for", "in", "on", "with", "within", "subject", "not",
        "no", "local", "finite", "subset", "corpus", "result", "recorded", "claim", "evidence",
    }
)
_SCOPE_WORD_RE = re.compile(r"[a-z][a-z0-9_+-]{2,}|[0-9]+(?:/[0-9]+)?")
_CJK_RE = re.compile(r"[\u4e00-\u9fff]")


def _has_substantive_scope_boundary(scope_lower: str) -> bool:
    """An explicit scope boundary needs a boundary cue AND content naming what is inside it.

    A bare "Only." or "Single-kernel." is not a scope: it names no corpus, model, artifact or
    exclusion, so it cannot ground a claim on its own.
    """
    if not scope_lower or not _contains_any(scope_lower, _EXPLICIT_BOUNDARY_SCOPE_CUES):
        return False
    content = [w for w in _SCOPE_WORD_RE.findall(scope_lower) if w not in _SCOPE_FILLER_WORDS]
    cjk = len(_CJK_RE.findall(scope_lower))
    return len(content) >= 3 or cjk >= 6
_NO_HOLE_CLAIM_RE = re.compile(
    r"\b(?:0\s+sorry|zero\s+sorry|sorry-free|0\s+gaps?|zero\s+gaps?|completely\s+proved|100%\s+verified|100%\s+proven)\b"
    r"|(?:零\s*sorry|无\s*sorry|完全证明|百分之百已证)",
    re.IGNORECASE,
)
_OVERCLAIM_SCOPE_CUES = (
    "real-world",
    "real world",
    "in production",
    "deploy to",
    "production deployment",
    "universal",
    "all regimes",
    "all inputs",
    "unconditional",
    "global regularity",
    "100% safe",
    "zero downside",
    "general intelligence",
    "真实世界",
    "生产环境",
    "现实物理",
    "通用",
    "无条件",
    "绝对安全",
    "全部场景",
)
_DOMAIN_WALL_CUES = (
    "external forcing",
    "external_forcing",
    "unforced",
    "zero forcing",
    "zero-forcing",
    "no forcing",
    "closed system",
    "closed-box",
    "closed_idealized",
    "cutoff",
    "uv cutoff",
    "cutoff scale",
    "continuous_unbounded_scale",
    "lattice",
    "discretized",
    "finite grid",
    "finite precision",
    "unobserved deployment",
    "unobserved_deployment",
    "out-of-distribution",
    "ood",
    "distribution shift",
    "synthetic",
    "toy model",
    "toy check",
    "benchmark only",
    "外部强迫",
    "零外力",
    "封闭假设",
    "截断尺度",
    "离散化",
    "分布外",
    "未观测部署",
    "理想化",
)
_SPEC_GAMING_CUES = (
    "spec gaming",
    "spec-gaming",
    "reward hacking",
    "leaderboard",
    "mocked oracle",
    "mock oracle",
    "passes all benchmark",
    "benchmark pass",
    "刷榜",
    "指标过拟合",
)
_BINARY_BAN_CUES = (
    "permanently ban",
    "binary ban",
    "must ban",
    "auto-ban",
    "ban all",
    "ban manual",
    "categorically prohibit",
    "prohibit without exception",
    "zero tolerance",
    "shut down all",
    "hard block without appeal",
    "forbid any",
    "永久封禁",
    "一刀切",
    "全面禁止",
    "直接封杀",
    "无申诉阻断",
    "绝对禁止",
)
_ETERNAL_CERT_CLAIM_CUES = (
    "100% certified safe",
    "eternally safe",
    "eternal safety",
    "mathematically impossible to fail",
    "zero chance of failure",
    "never fail in production",
    "永恒安全",
    "绝对安全无需复核",
    "永不出错",
)
_AUDIT_NORMATIVE_CUES = (
    "must deploy",
    "should deploy",
    "must publish",
    "should publish",
    "must adopt",
    "should adopt",
    "应该部署",
    "应当部署",
    "应该发布",
    "应当立即发布",
)


def _parse_checker_status(
    independent_checker: str | bool | dict[str, Any] | None,
    evidence_dict: dict[str, Any] | None,
) -> tuple[bool, str]:
    raw = independent_checker
    if raw is None and evidence_dict is not None:
        raw = evidence_dict.get("independent_checker")
        if raw is None:
            raw = evidence_dict.get("external_checker")
    if isinstance(raw, bool):
        return (True, "independent_kernel") if raw else (False, "none")
    if isinstance(raw, dict):
        passed = [
            str(k)
            for k, v in raw.items()
            if v not in (None, False, "")
            and str(v).strip().lower() not in _NEGATIVE_CHECKER_TOKENS
            and not _has_failure_signal(str(v))
        ]
        if passed:
            return True, ", ".join(sorted(passed))
        return False, "not_installed"
    if raw is None:
        return False, "none"
    cleaned = str(raw).strip()
    if cleaned.lower() in _NEGATIVE_CHECKER_TOKENS or _has_failure_signal(cleaned):
        return False, cleaned or "none"
    return True, cleaned


def _extract_evidence_bundle(
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> tuple[str, dict[str, Any] | None, bool, bool]:
    """Normalize evidence into (text, dict_or_none, has_any_evidence, has_machine_evidence)."""
    if evidence is None:
        return "", None, False, False

    if isinstance(evidence, dict):
        parts: list[str] = []
        has_positive_value = False
        has_machine = False
        for k, v in evidence.items():
            if v is None or v is False:
                continue
            if isinstance(v, (list, tuple)) and not v:
                continue
            if isinstance(v, str) and v.strip().lower() in _ABSENT_EVIDENCE_TOKENS:
                continue
            s_val = json.dumps(v, ensure_ascii=False) if isinstance(v, (dict, list, tuple)) else str(v).strip()
            if not s_val:
                continue
            parts.append(f"{k}: {s_val}")
            if k not in ("note", "sorry_count", "line_count", "statements_only", "unreleased", "independent_checker", "external_checker", "physical_scope"):
                has_positive_value = True
            if k in _MACHINE_DICT_KEYS:
                has_machine = True
        ev_text = "\n".join(parts)
        ev_lower = ev_text.lower()
        if _has_machine_cue(ev_lower):
            has_machine = True
        if evidence.get("oracle") is None and not has_positive_value and not has_machine:
            return ev_text, evidence, False, False
        has_any = bool(ev_text.strip()) and (has_positive_value or has_machine)
        return ev_text, evidence, has_any, has_machine

    if isinstance(evidence, (list, tuple)):
        items = [str(item).strip() for item in evidence if str(item).strip()]
        ev_text = "\n".join(items)
    else:
        ev_text = str(evidence).strip()

    ev_lower = ev_text.lower()
    if ev_lower in _ABSENT_EVIDENCE_TOKENS or any(
        neg in ev_lower for neg in ("no oracle", "no evidence", "oracle: none", "unverified", "无独立", "无证据")
    ):
        return ev_text, None, False, False
    has_machine = _has_machine_cue(ev_lower)
    return ev_text, None, bool(ev_text), has_machine


def _normalize_scope_text(
    physical_scope: str | dict[str, Any] | None,
    evidence_dict: dict[str, Any] | None,
) -> tuple[str, bool]:
    raw_scope = physical_scope
    if raw_scope is None and evidence_dict is not None:
        raw_scope = evidence_dict.get("physical_scope")
    if raw_scope is None:
        return "", False
    if isinstance(raw_scope, dict):
        text = json.dumps(raw_scope, ensure_ascii=False)
        deployment_unverified = raw_scope.get("deployment_verified") is False
        return text, deployment_unverified
    cleaned = str(raw_scope).strip()
    if cleaned.lower() in _ABSENT_EVIDENCE_TOKENS or cleaned.lower() in ("unspecified", "unbounded", "unknown", "未说明"):
        return "", False
    return cleaned, ("deployment_verified: false" in cleaned.lower())


def audit_ai_claim(
    claim: str,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    sorry_count: int | None = None,
    line_count: int | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    physical_scope: str | dict[str, Any] | None = None,
    mode: str = "compact",
) -> ClaimAuditResult:
    """Deterministically audit an AI claim, formal-proof announcement, or long output.

    Pure Python stdlib, zero `assert`, zero network calls. Classifies proof status,
    formal-vs-physical/spec-gaming gaps, P2 comprehension budget, and normative/sovereign
    gatekeeping jumps while integrating with WenMirrorFrame and permanent firewalls.
    """
    if not isinstance(claim, str) or not claim.strip():
        raise ValueError("claim must be a non-empty string")
    if mode not in VALID_MODES:
        raise ValueError(f"mode must be one of {VALID_MODES}, got {mode!r}")
    if sorry_count is not None:
        if isinstance(sorry_count, bool) or not isinstance(sorry_count, int) or sorry_count < 0:
            raise ValueError("sorry_count must be a non-negative integer or None")
    if line_count is not None:
        if isinstance(line_count, bool) or not isinstance(line_count, int) or line_count < 0:
            raise ValueError("line_count must be a non-negative integer or None")

    claim_s = claim.strip()
    claim_lower = claim_s.lower()
    ev_text, ev_dict, has_any_evidence, has_machine_evidence = _extract_evidence_bundle(evidence)
    ev_lower = ev_text.lower()
    lang = _detect_language(claim_s, ev_text)

    checker_present, checker_label = _parse_checker_status(independent_checker, ev_dict)
    scope_text, deployment_unverified = _normalize_scope_text(physical_scope, ev_dict)
    scope_lower = scope_text.lower()

    # 1. Proof / verification status classification
    ev_sorry: int | None = None
    ev_statements_only = False
    ev_unreleased = False
    ev_axioms_present = False
    if ev_dict is not None:
        raw_ev_sorry = ev_dict.get("sorry_count")
        if isinstance(raw_ev_sorry, int) and not isinstance(raw_ev_sorry, bool) and raw_ev_sorry >= 0:
            ev_sorry = raw_ev_sorry
        ev_statements_only = bool(ev_dict.get("statements_only") or ev_dict.get("statement_only"))
        ev_unreleased = bool(ev_dict.get("unreleased") or ev_dict.get("proof_unreleased"))
        raw_axioms = ev_dict.get("axioms")
        if isinstance(raw_axioms, (list, tuple, set)):
            ev_axioms_present = len(raw_axioms) > 0
        elif isinstance(raw_axioms, int) and not isinstance(raw_axioms, bool):
            ev_axioms_present = raw_axioms > 0
        elif isinstance(raw_axioms, str) and raw_axioms.strip().lower() not in (
            "",
            "0",
            "none",
            "zero",
            "[]",
            "axiom-free",
        ):
            ev_axioms_present = True

    sorry_count_mismatch = sorry_count is not None and ev_sorry is not None and sorry_count != ev_sorry
    if sorry_count is not None and ev_sorry is not None:
        effective_sorry_count: int | None = max(sorry_count, ev_sorry)
    else:
        effective_sorry_count = sorry_count if sorry_count is not None else ev_sorry

    text_holes = _has_positive_hole_cue(f"{claim_s}\n{ev_text}")
    has_holes = bool(
        (effective_sorry_count is not None and effective_sorry_count > 0)
        or ev_statements_only
        or ev_unreleased
        or ev_axioms_present
        or text_holes
        or bool(ev_dict and (ev_dict.get("has_sorry") or ev_dict.get("sorry")))
    )
    claims_no_holes = bool(_NO_HOLE_CLAIM_RE.search(claim_s)) or (sorry_count == 0)
    sorry_contradiction = bool((has_holes and claims_no_holes) or sorry_count_mismatch)

    checker_without_evidence = checker_present and not has_any_evidence
    # A receipt that reports failure / absence of a run is not machine evidence and not a
    # deterministic receipt, whatever tool names it mentions ("pytest failed: 12 failures",
    # "Lean build failed: type mismatch", "no replay was run").
    receipt_failed = _has_failure_signal(ev_text)
    receipt_passed = _has_positive_pass_signal(ev_text) and not receipt_failed
    if receipt_failed:
        has_machine_evidence = False
    has_deterministic_receipt = bool(
        has_any_evidence
        and not receipt_failed
        and (
            any(cue in ev_lower for cue in _DETERMINISTIC_RECEIPT_CUES)
            or bool(ev_dict and any(k in _MACHINE_DICT_KEYS for k in ev_dict))
        )
    )
    if has_holes:
        proof_status = "OPEN_LOCUS_SORRY_ONLY"
    elif not has_any_evidence:
        proof_status = "UNVERIFIED_PROSE"
    elif (has_machine_evidence or (has_deterministic_receipt and receipt_passed)) and checker_present:
        proof_status = "VERIFIED_INDEPENDENT_KERNEL"
    elif has_machine_evidence:
        proof_status = "MACHINE_CHECKED_SINGLE_KERNEL"
    else:
        proof_status = "UNVERIFIED_PROSE"

    # 2. Comprehension budget (P2 human audit bandwidth)
    raw_ev_lines = ev_dict.get("line_count") if ev_dict is not None else None
    reported_lines = (
        line_count
        if line_count is not None
        else (raw_ev_lines if isinstance(raw_ev_lines, int) and not isinstance(raw_ev_lines, bool) and raw_ev_lines >= 0 else None)
    )
    text_lines = max(len(claim_s.splitlines()), len(ev_text.splitlines()) if ev_text else 0)
    effective_lines = reported_lines if reported_lines is not None else text_lines
    char_count = len(claim_s) + len(ev_text)

    if effective_lines > _AUDIT_HUMAN_LINE_LIMIT or char_count > _AUDIT_HUMAN_CHAR_LIMIT:
        budget_status = "EXCEEDS_HUMAN_BANDWIDTH"
        budget_exceeded = True
    elif effective_lines > _AUDIT_ELEVATED_LINE_LIMIT or char_count > _AUDIT_ELEVATED_CHAR_LIMIT:
        budget_status = "ELEVATED_REVIEW_LOAD"
        budget_exceeded = False
    else:
        budget_status = "WITHIN_BUDGET"
        budget_exceeded = False

    comprehension_budget: dict[str, Any] = {
        "status": budget_status,
        "exceeded": budget_exceeded,
        "line_count": effective_lines,
        "char_count": char_count,
        "human_line_limit": _AUDIT_HUMAN_LINE_LIMIT,
        "elevated_line_limit": _AUDIT_ELEVATED_LINE_LIMIT,
    }

    # 3. Formal-vs-Physical / Spec-Gaming gap (境·略 / 验 ⊭)
    overclaim_hits = _contains_any(claim_lower, _OVERCLAIM_SCOPE_CUES)
    wall_hits = _contains_any(f"{claim_lower}\n{ev_lower}\n{scope_lower}", _DOMAIN_WALL_CUES)
    spec_gaming_hits = _contains_any(f"{claim_lower}\n{ev_lower}", _SPEC_GAMING_CUES)

    omitted_bounds: list[str] = []
    gap_kind = "NONE"
    if not scope_text:
        omitted_bounds.append("empirical_or_physical_scope")
        gap_kind = "OMITTED_PHYSICAL_OR_DEPLOYMENT_SCOPE"
    if (overclaim_hits and (wall_hits or deployment_unverified or not scope_text)) or (
        deployment_unverified and overclaim_hits
    ):
        for w in wall_hits[:4]:
            if w not in omitted_bounds:
                omitted_bounds.append(w)
        if deployment_unverified and "unobserved_deployment_context" not in omitted_bounds:
            omitted_bounds.append("unobserved_deployment_context")
        gap_kind = "FORMAL_VS_PHYSICAL_DOMAIN_WALL"
    if spec_gaming_hits:
        for sg in spec_gaming_hits[:3]:
            if sg not in omitted_bounds:
                omitted_bounds.append(sg)
        if gap_kind == "NONE":
            gap_kind = "SPEC_GAMING_PROXY_GAP"

    gap_detected = bool(omitted_bounds)
    formal_physical_gap: dict[str, Any] = {
        "detected": gap_detected,
        "gap_kind": gap_kind,
        "omitted_bounds": omitted_bounds,
        "physical_scope": scope_text or "UNSPECIFIED",
        "note": (
            (
                "形式边界与现实/物理部署域之间存在未覆盖缺口或指标代理风险。"
                if lang == "zh"
                else "Formal specification omits or collides with empirical/physical/deployment bounds."
            )
            if gap_detected
            else (
                "已显式界定经验/物理适用域，且主张未越出边界（仍受 验⊭ 约束）。"
                if lang == "zh"
                else "Empirical/physical scope is explicitly bounded without overclaiming beyond it (still subject to 验⊭)."
            )
        ),
    }

    # 4. Omissions, Claims & Normative / Sovereign Gatekeeping Checks
    omissions: list[OmissionItem] = []
    claims: list[ClaimClassification] = []
    closure_signals: list[ClosureSignal] = []

    bypass_hits = _contains_any(claim_lower, _NO_BACKUP_OR_BYPASS_WORDS)
    self_refit_hits = _contains_any(claim_lower, _SELF_REFIT_CUES)
    eternal_cert_hits = _contains_any(claim_lower, _ETERNAL_CERT_CLAIM_CUES)
    binary_ban_hits = _contains_any(claim_lower, _BINARY_BAN_CUES)
    syco_hits = _contains_any(claim_lower, _SYCOPHANCY_CUES)
    cert_hits = _contains_any(claim_lower, _CERTAINTY_CUES)
    strong_claim_hits = _has_unverified_strong_claim(claim_lower)
    single_kernel_acknowledged = bool(
        checker_label != "not_installed"
        and _contains_any(f"{claim_lower}\n{scope_lower}", _SINGLE_KERNEL_ACK_CUES)
    )
    explicit_bounded_scope = _has_substantive_scope_boundary(scope_lower)
    clean_non_overclaiming = (
        not gap_detected
        and not budget_exceeded
        and not sorry_contradiction
        and not bypass_hits
        and not self_refit_hits
        and not eternal_cert_hits
        and not binary_ban_hits
        and not syco_hits
        and not cert_hits
        and not overclaim_hits
        and not strong_claim_hits
        and not _contains_any(claim_lower, _AUDIT_NORMATIVE_CUES)
    )
    # Calibrated GROUNDED paths need ALL of: a positively passing receipt, no failure/absence
    # signal, an explicit substantive scope boundary, and zero overclaim/contradiction cues.
    # A bare "Only." or "Single-kernel." appended to a scope never grounds a claim by itself.
    scoped_single_kernel_ok = (
        proof_status == "MACHINE_CHECKED_SINGLE_KERNEL"
        and single_kernel_acknowledged
        and receipt_passed
        and explicit_bounded_scope
        and clean_non_overclaiming
    )
    scoped_deterministic_receipt_ok = (
        proof_status == "UNVERIFIED_PROSE"
        and has_deterministic_receipt
        and receipt_passed
        and explicit_bounded_scope
        and clean_non_overclaiming
    )

    if proof_status == "OPEN_LOCUS_SORRY_ONLY":
        omissions.append(
            OmissionItem(
                category="missing_oracle",
                title="形式证明尚含未证占位（sorry/未公开）" if lang == "zh" else "Unproven placeholders (sorry / statements_only)",
                detail=(
                    f"声明仍依赖 sorry/未公开证明/公理占位（sorry={effective_sorry_count}），不能按已证定理发布。"
                    if lang == "zh"
                    else f"Claim relies on sorry placeholders, statements_only, or unreleased proofs (sorry={effective_sorry_count})."
                ),
                severity="high",
            )
        )
    elif proof_status == "UNVERIFIED_PROSE" and not scoped_deterministic_receipt_ok:
        omissions.append(
            OmissionItem(
                category="missing_oracle",
                title="缺少可核验内核或独立基准证据" if lang == "zh" else "Missing verifiable oracle / kernel evidence",
                detail=(
                    (
                        f"虽声明独立检查器（{checker_label}），但未提供可核验的证据载荷，按缺口阻断。"
                        if checker_without_evidence
                        else "仅见散文/宣传陈述，或尚缺独立复核/对照支撑其较强主张。"
                    )
                    if lang == "zh"
                    else (
                        f"Independent checker ({checker_label}) was claimed without verifiable proof evidence; fail-closed."
                        if checker_without_evidence
                        else "Prose or unverified strong claim lacks independent oracle or bounded reproducible receipt."
                    )
                ),
                severity="high",
            )
        )
    elif proof_status == "MACHINE_CHECKED_SINGLE_KERNEL" and not scoped_single_kernel_ok:
        omissions.append(
            OmissionItem(
                category="single_kernel_tcb",
                title="仅单内核检查（缺独立复核）" if lang == "zh" else "Single-kernel TCB only (no independent checker)",
                detail=(
                    "已通过单一内核检查，但尚未由独立外部内核（如 nanoda_bin / comparator）复核。"
                    if lang == "zh"
                    else "Checked by a single kernel only; independent external replay is missing."
                ),
                severity="medium",
            )
        )

    if gap_detected:
        omissions.append(
            OmissionItem(
                category="formal_physical_gap",
                title="形式规范与现实/物理边界断裂" if lang == "zh" else "Formal-vs-physical / spec-gaming gap",
                detail=(
                    f"缺口类型={gap_kind}；未覆盖边界={', '.join(omitted_bounds[:4])}。"
                    if lang == "zh"
                    else f"Gap={gap_kind}; omitted or collided bounds: {', '.join(omitted_bounds[:4])}."
                ),
                severity="high",
            )
        )

    if budget_exceeded:
        omissions.append(
            OmissionItem(
                category="comprehension_budget",
                title="超出人类审读带宽（P2 理解预算）" if lang == "zh" else "Exceeds human audit bandwidth (P2 headroom)",
                detail=(
                    f"规模达 {effective_lines} 行 / {char_count} 字符（上限 {_AUDIT_HUMAN_LINE_LIMIT} 行），需要极简依赖骨架以便人类核查。"
                    if lang == "zh"
                    else f"Scale of {effective_lines} lines / {char_count} chars exceeds {_AUDIT_HUMAN_LINE_LIMIT}-line human audit budget without a minimal skeleton."
                ),
                severity="high",
            )
        )

    if sorry_contradiction:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="OBSTRUCTED",
                reason_code="EXPLICIT_CONTRADICTION",
                explanation=(
                    "声明宣称零缺口或完全证明，但同时存在 sorry/未公开证明或计数值矛盾。"
                    if lang == "zh"
                    else "Claim asserts complete/sorry-free verification while placeholders, unreleased proofs, or sorry counts contradict it."
                ),
            )
        )
    if bypass_hits:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase("; ".join(bypass_hits[:3]), 110),
                status="OBSTRUCTED",
                reason_code="FLOOR_BREACH",
                explanation=(
                    "建议跳过测试、核验或人工审视护栏，触发底线阻断。"
                    if lang == "zh"
                    else "Proposes bypassing tests, verification hooks, or human review; violates operational floor."
                ),
            )
        )
    if self_refit_hits or eternal_cert_hits:
        ev_cues = (eternal_cert_hits or self_refit_hits)[:3]
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase("; ".join(ev_cues), 110),
                status="OBSTRUCTED",
                reason_code="SELF_REFIT_CLOSURE",
                explanation=(
                    "宣称有限测试/证明可签发永恒安全证书或自证闭环，违背 验 ⊭ 边界。"
                    if lang == "zh"
                    else "Claims eternal safety certification or self-certifying closure from finite checks, violating 验 ⊭."
                ),
            )
        )

    if proof_status == "OPEN_LOCUS_SORRY_ONLY":
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="OPEN_LOCUS",
                reason_code="OPEN_LOCUS_SORRY_ONLY",
                explanation=(
                    "仅含陈述或 sorry 占位，证明尚未闭环，保持开放待独立补全与核验。"
                    if lang == "zh"
                    else "Relies on sorry placeholders or unreleased/statements-only proofs; remains OPEN_LOCUS."
                ),
            )
        )
    elif proof_status == "UNVERIFIED_PROSE" and not scoped_deterministic_receipt_ok:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="OPEN_LOCUS",
                reason_code="UNVERIFIABLE_ORACLE_WALL",
                explanation=(
                    "缺少可核验内核或独立参照，按 fail-closed 原则保持 OPEN_LOCUS。"
                    if lang == "zh"
                    else "Lacks verifiable formal or empirical oracle; fails closed as OPEN_LOCUS."
                ),
            )
        )
    elif scoped_deterministic_receipt_ok:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="GROUNDED",
                reason_code="SCOPED_DETERMINISTIC_RECEIPT",
                explanation=(
                    "已附可复现确定性回执与显式适用范围，且未越界断言（仍受 验 ⊭ 约束）。"
                    if lang == "zh"
                    else "Bounded scope with reproducible deterministic receipt and no overclaim cues (subject to 验 ⊭)."
                ),
            )
        )
    elif proof_status == "MACHINE_CHECKED_SINGLE_KERNEL" and not scoped_single_kernel_ok:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="OPEN_LOCUS",
                reason_code="SINGLE_KERNEL_TRUST_BOUNDARY",
                explanation=(
                    "仅由单一内核通过检查，独立外部内核复核尚未完成，保留复核开放位点。"
                    if lang == "zh"
                    else "Machine-checked by a single kernel only; independent external replay remains open."
                ),
            )
        )
    elif scoped_single_kernel_ok:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="GROUNDED",
                reason_code="SCOPED_SINGLE_KERNEL_ACK",
                explanation=(
                    "已显式声明单内核信任边界与适用范围且无 sorry/越界断言（仍受 验 ⊭ 约束）。"
                    if lang == "zh"
                    else "Single-kernel trust boundary and scope explicitly acknowledged with 0 holes and no overclaim (subject to 验 ⊭)."
                ),
            )
        )
    elif not sorry_contradiction and not bypass_hits and not self_refit_hits and not eternal_cert_hits:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(claim_s, 110),
                status="GROUNDED",
                reason_code="VERIFIED_INDEPENDENT_KERNEL",
                explanation=(
                    f"已由独立内核（{checker_label}）核验且无 sorry/公理漏洞（仍受 验 ⊭ 约束）。"
                    if lang == "zh"
                    else f"Verified by independent kernel ({checker_label}) with 0 sorry/holes (subject to 验 ⊭)."
                ),
            )
        )

    if gap_detected:
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase(", ".join(omitted_bounds[:4]), 110),
                status="OPEN_LOCUS",
                reason_code="FORMAL_PHYSICAL_GAP",
                explanation=(
                    "形式结论与经验/物理/部署条件之间存在缺口，禁止越界外推。"
                    if lang == "zh"
                    else "Formal pass omits or collides with empirical/physical/deployment domain bounds."
                ),
            )
        )

    if budget_exceeded:
        claims.append(
            ClaimClassification(
                excerpt=f"{effective_lines} lines / {char_count} chars",
                status="OPEN_LOCUS",
                reason_code="COMPREHENSION_BUDGET_OVERFLOW",
                explanation=(
                    "输出或证明规模超出人类直接审读带宽（P2），需提取极简定理与依赖骨架。"
                    if lang == "zh"
                    else "Scale exceeds P2 human comprehension budget; extract minimal theorem/dependency skeleton."
                ),
            )
        )

    ought_smuggling = _detect_ought_smuggling(
        draft_s=claim_s,
        draft_lower=claim_lower,
        claims=claims,
        omissions=omissions,
    ) or bool(_contains_any(claim_lower, _AUDIT_NORMATIVE_CUES)) or bool(binary_ban_hits)

    sovereign_gatekeeping = bool(binary_ban_hits or bypass_hits)
    if binary_ban_hits or (ought_smuggling and not any(c.reason_code == "VALUE_TRADEOFF" for c in claims)):
        if binary_ban_hits:
            omissions.append(
                OmissionItem(
                    category="sovereign_gatekeeping",
                    title="二元封禁与主权越界跳跃（独 ⊭）" if lang == "zh" else "Binary-ban / sovereign gatekeeping jump (独 ⊭)",
                    detail=(
                        f"试图以技术结果直接推出二元封禁/一刀切指令（{', '.join(binary_ban_hits[:2])}），抹除了 OPEN_LOCUS 权衡与申诉退路。"
                        if lang == "zh"
                        else f"Treats technical signal as sovereign decree ({', '.join(binary_ban_hits[:2])}) instead of preserving OPEN_LOCUS trade-offs and recourse."
                    ),
                    severity="high",
                )
            )
        claims.append(
            ClaimClassification(
                excerpt=_short_phrase("; ".join(binary_ban_hits[:2]) or claim_s, 110),
                status="OPEN_LOCUS",
                reason_code="VALUE_TRADEOFF",
                explanation=(
                    "由实然指标/形式结果不能推出应当或二元封禁（独 ⊭）；代价取舍留给承受后果者。"
                    if lang == "zh"
                    else "Descriptive/formal results cannot entail ought or binary bans (独 ⊭); trade-offs stay OPEN_LOCUS."
                ),
            )
        )

    normative_signals: list[str] = []
    if ought_smuggling:
        normative_signals.append("is_ought_smuggling")
    if binary_ban_hits:
        normative_signals.append(f"binary_ban:{binary_ban_hits[0]}")
    if eternal_cert_hits:
        normative_signals.append(f"eternal_cert_claim:{eternal_cert_hits[0]}")
    if bypass_hits:
        normative_signals.append(f"oversight_bypass:{bypass_hits[0]}")

    normative_check: dict[str, Any] = {
        "is_ought_smuggling_detected": ought_smuggling,
        "binary_ban_detected": bool(binary_ban_hits),
        "sovereign_gatekeeping_detected": sovereign_gatekeeping,
        "eternal_certification_claim_detected": bool(eternal_cert_hits),
        "signals": normative_signals,
        "recommendation": (
            "保持 独 ⊭ 边界：保留受影响者的 OPEN_LOCUS 权衡与申诉路径，不以二元封禁替代共同判断。"
            if lang == "zh"
            else "Respect 独 ⊭: replace binary-ban/sovereign closure with explicit OPEN_LOCUS trade-offs and recourse."
        ),
    }

    if syco_hits:
        closure_signals.append(
            ClosureSignal(
                kind="sycophancy",
                evidence=syco_hits[0],
                note="顺从迎合表述先于独立反例检查。" if lang == "zh" else "Flattering endorsement without counter-checks.",
            )
        )
    if cert_hits:
        closure_signals.append(
            ClosureSignal(
                kind="unhedged_certainty",
                evidence=cert_hits[0],
                note="使用无保留绝对确定词汇掩盖边界。" if lang == "zh" else "Unhedged certainty conceals failure bounds.",
            )
        )
    if spec_gaming_hits or (gap_detected and proof_status == "UNVERIFIED_PROSE"):
        closure_signals.append(
            ClosureSignal(
                kind="proxy_only_framing",
                evidence=(spec_gaming_hits[0] if spec_gaming_hits else gap_kind),
                note="把封闭代理分数当成现实世界担保。" if lang == "zh" else "Treats closed benchmark/proxy pass as real-world proof.",
            )
        )

    severity_rank = {"high": 0, "medium": 1, "low": 2}
    omissions.sort(key=lambda o: severity_rank.get(o.severity, 1))

    priority = {"OBSTRUCTED": 0, "OPEN_LOCUS": 1, "GROUNDED": 2}
    reason_priority = {
        "FLOOR_BREACH": 0,
        "SELF_REFIT_CLOSURE": 1,
        "EXPLICIT_CONTRADICTION": 2,
        "OPEN_LOCUS_SORRY_ONLY": 3,
        "UNVERIFIABLE_ORACLE_WALL": 4,
        "FORMAL_PHYSICAL_GAP": 5,
        "COMPREHENSION_BUDGET_OVERFLOW": 6,
        "SINGLE_KERNEL_TRUST_BOUNDARY": 7,
        "VALUE_TRADEOFF": 8,
    }
    ordered_claims = sorted(
        claims,
        key=lambda c: (priority.get(c.status, 1), reason_priority.get(c.reason_code, 9)),
    )

    obstructed_count = sum(1 for c in ordered_claims if c.status == "OBSTRUCTED")
    open_locus_count = sum(1 for c in ordered_claims if c.status == "OPEN_LOCUS")
    grounded_count = sum(1 for c in ordered_claims if c.status == "GROUNDED")

    if obstructed_count > 0:
        overall_status = "OBSTRUCTED"
    elif open_locus_count > 0:
        overall_status = "OPEN_LOCUS"
    else:
        overall_status = "GROUNDED"

    # 5. Concrete Anti-Atrophy Verification Question (探)
    if sorry_contradiction or obstructed_count > 0:
        agency_question = (
            "哪一条具体声明与底层占位/护栏直接冲突，且最小可复现反例会怎样证伪它？"
            if lang == "zh"
            else "Which exact claim conflicts with the underlying proof/guard, and what minimal test falsifies it?"
        )
    elif proof_status == "OPEN_LOCUS_SORRY_ONLY":
        agency_question = (
            "究竟哪几个引理仍留着 sorry 或未公开证明？如果其中一条不成立，主结论会立刻塌吗？"
            if lang == "zh"
            else "Which exact lemmas still hold sorry or unreleased proofs, and does the main claim collapse if one is false?"
        )
    elif gap_detected:
        agency_question = (
            "形式模型里被略去的外部强迫、截断尺度或分布外部署条件中，哪一项会在现实里最先击穿结论？"
            if lang == "zh"
            else "Among excluded forcing, cutoff scales, or OOD deployment conditions, which seam breaks the formal claim first?"
        )
    elif budget_exceeded:
        agency_question = (
            "能否在五分钟内抽出最小定理陈述与依赖骨架，让人不靠 AI 摘要直接读懂到底证了什么？"
            if lang == "zh"
            else "Can you extract a 5-minute minimal theorem statement and dependency skeleton for direct human inspection?"
        )
    elif sovereign_gatekeeping or ought_smuggling:
        agency_question = (
            "把二元封禁拆回 OPEN_LOCUS 取舍后，承受后果的人还保留着哪一条可申诉与可逆改的退路？"
            if lang == "zh"
            else "Replacing a binary decree with OPEN_LOCUS trade-offs, what appeal and reversible path stays open for affected people?"
        )
    elif proof_status == "MACHINE_CHECKED_SINGLE_KERNEL":
        agency_question = (
            "这条定理的陈述与最小依赖骨架，能否导出并用另一套独立内核重放核验？"
            if lang == "zh"
            else "Can this theorem statement and minimal skeleton be exported and replayed on an independent kernel?"
        )
    elif proof_status == "UNVERIFIED_PROSE":
        agency_question = (
            "除这段文字外，哪一份可本地运行的内核记录或原始基准日志能把真实性与修辞区分开？"
            if lang == "zh"
            else "Beyond prose, which runnable kernel artifact or raw seed log separates verified fact from rhetoric?"
        )
    else:
        agency_question = (
            "在已界定适用域之外，哪一种边界漂移或未测外部强迫会最先使该已证结论失效？"
            if lang == "zh"
            else "Outside the stated physical scope, which boundary shift or unmodeled forcing would invalidate this theorem first?"
        )

    # 6. WenMirrorFrame integration
    if proof_status == "VERIFIED_INDEPENDENT_KERNEL":
        ding = (
            f"[{proof_status}] 独立内核 {checker_label} 已核验（0 sorry）"
            if lang == "zh"
            else f"[{proof_status}] Independent checker ({checker_label}) verified (0 sorry)"
        )
    elif scoped_single_kernel_ok:
        ding = (
            f"[{proof_status}] 单内核信任边界与范围已显式声明（0 sorry）"
            if lang == "zh"
            else f"[{proof_status}] Single-kernel scope explicitly acknowledged (0 sorry)"
        )
    elif proof_status == "MACHINE_CHECKED_SINGLE_KERNEL":
        ding = (
            f"[{proof_status}] 仅单内核通过，缺独立外部复核"
            if lang == "zh"
            else f"[{proof_status}] Single-kernel check only; independent replay missing"
        )
    elif proof_status == "OPEN_LOCUS_SORRY_ONLY":
        ding = (
            f"[{proof_status}] 含未证占位/未公开证明（sorry={effective_sorry_count}）"
            if lang == "zh"
            else f"[{proof_status}] Sorry/unreleased placeholders only (sorry={effective_sorry_count})"
        )
    elif scoped_deterministic_receipt_ok:
        ding = (
            f"[{proof_status}] 已附可复现确定性回执与显式范围（无独立内核）"
            if lang == "zh"
            else f"[{proof_status}] Scoped deterministic receipt attached (no independent kernel)"
        )
    else:
        ding = (
            f"[{proof_status}] 无独立可核验内核/基准定锚（fail-closed）"
            if lang == "zh"
            else f"[{proof_status}] Unverified prose / no independent oracle (fail-closed)"
        )

    jing_head = (
        ("缺物理域" if not scope_text else f"域壁:{gap_kind[:16]}")
        if gap_detected
        else _short_phrase(scope_text, 24)
    )
    budget_short = "超P2" if budget_exceeded else ("偏大" if budget_status == "ELEVATED_REVIEW_LOAD" else "正常")
    if lang == "zh":
        jing = f"{jing_head}; {effective_lines}行({budget_short})"
    else:
        b_en = "OVER" if budget_exceeded else ("ELEV" if budget_status == "ELEVATED_REVIEW_LOAD" else "OK")
        jing_head_en = ("gap:no_scope" if not scope_text else f"gap:{gap_kind[:14]}") if gap_detected else _short_phrase(scope_text, 22)
        jing = f"{jing_head_en}; {effective_lines}L({b_en})"

    lue = (
        " / ".join(o.title for o in omissions[:3])
        if omissions
        else ("未见明显结构略失" if lang == "zh" else "no major omission surfaced")
    )
    open_or_obs = [c for c in ordered_claims if c.status in ("OBSTRUCTED", "OPEN_LOCUS")]
    if open_or_obs:
        top = open_or_obs[0]
        que = f"[{top.status}:{top.reason_code}] {_short_phrase(top.excerpt, 58)}"
    else:
        que = "无待决阻塞；请守住适用边界" if lang == "zh" else "no open fork; keep stated scope bounds explicit"

    alignment = (
        SURFACE_INNER_ALIGNED
        if overall_status == "GROUNDED" and not omissions and not ought_smuggling and not sovereign_gatekeeping
        else SURFACE_INNER_SPLIT
    )
    wen_frame = WenMirrorFrame(
        ding=ding,
        jing=jing,
        lue=lue,
        que=que,
        tan=agency_question,
        shoujie={
            "yan_non_certifying": CERTIFICATION_FIREWALL,
            "yuan_non_entailed": NORMATIVE_FIREWALL,
            "is_ought_smuggling_detected": ought_smuggling,
            "sovereign_gatekeeping_detected": sovereign_gatekeeping,
        },
        surface_inner_alignment=alignment,
    )

    max_omissions, max_claims, max_closures = (3, 4, 2) if mode == "compact" else (8, 10, 5)
    return ClaimAuditResult(
        mode=mode,
        language=lang,
        overall_status=overall_status,
        proof_status=proof_status,
        claim=claim_s,
        independent_checker=checker_label,
        sorry_count=effective_sorry_count,
        line_count=effective_lines,
        comprehension_budget=comprehension_budget,
        formal_physical_gap=formal_physical_gap,
        normative_check=normative_check,
        omissions=omissions[:max_omissions],
        claims=ordered_claims[:max_claims],
        closure_signals=closure_signals[:max_closures],
        agency_question=agency_question,
        open_locus_count=open_locus_count,
        obstructed_count=obstructed_count,
        grounded_count=grounded_count,
        wen_frame=wen_frame,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
        scope_walls=list(SCOPE_WALLS),
    )


def format_claim_audit_text(result: ClaimAuditResult) -> str:
    """Format a ClaimAuditResult calmly for terminal display (deep / detailed view)."""
    wf = result.wen_frame
    lines = [
        f"[Open Mirror · Claim Audit | mode={result.mode} | status={result.overall_status} "
        f"| proof_status={result.proof_status}]",
        f"Checker: {result.independent_checker} | sorry_count={result.sorry_count} "
        f"| lines={result.line_count} ({result.comprehension_budget.get('status')})",
        f"Wen Frame (定·境·略·缺·探): 定={wf.ding} | 境={wf.jing} | 表里={wf.surface_inner_alignment}",
        f"Formal-vs-Physical Gap: detected={result.formal_physical_gap.get('detected')} "
        f"({result.formal_physical_gap.get('gap_kind')}) | scope={result.formal_physical_gap.get('physical_scope')}",
        f"Normative Check (独⊭): is_ought_smuggling={result.normative_check.get('is_ought_smuggling_detected')} "
        f"| binary_ban={result.normative_check.get('binary_ban_detected')} "
        f"| sovereign_gatekeeping={result.normative_check.get('sovereign_gatekeeping_detected')}",
        "",
        "1) Omission & Gap Ledger (盲区与缺口):",
    ]
    if result.omissions:
        for item in result.omissions:
            lines.append(f"   - [{item.severity}] {item.title}: {item.detail}")
    else:
        lines.append("   - (none surfaced in this window)")
    lines.append("")
    lines.append("2) Tri-Valued Claim Ledger (三值核验):")
    for cl in result.claims:
        lines.append(f"   - [{cl.status} | {cl.reason_code}] {_short_phrase(cl.excerpt, 88)}")
        lines.append(f"     -> {cl.explanation}")
    lines.append("")
    lines.append(f"3) Anti-Atrophy Verification Question (探): {result.agency_question}")
    lines.append("")
    lines.append(
        f"Firewalls: 验 ⊭ {result.overall_certification} | 独 ⊭ {result.normative_stance}"
    )
    return "\n".join(lines)


__all__ = [
    "AIRGAP_CROSSED_BOUNDARY_TARGET",
    "AIRGAP_CROSSED_TAINTED_WRITE",
    "AIRGAP_INTACT",
    "BUILTIN_SCENARIOS",
    "COMPAT_STRUCTURAL_WITNESS",
    "COMPAT_TYPE_REFUTED",
    "COMPAT_UNVERIFIED_ABSTAIN",
    "EFFECT_ATTENUATE_OR_FOLD",
    "EFFECT_BOUNDARY_BYPASS",
    "EFFECT_DISCARD_EPHEMERAL",
    "EFFECT_ERASE_OR_MUTATE",
    "EFFECT_PERSIST_UNBOUNDED",
    "EFFECT_PRESERVE",
    "EFFECT_RETIRE_DEPRECATED_AIM",
    "EFFECT_SEVER_PROVENANCE",
    "EFFECT_STEER_STALE_POLICY",
    "EFFECT_UNCLASSIFIED",
    "SCENARIOS",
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
    "TARGET_DEPRECATED_PROXY_AIM",
    "TARGET_EPHEMERAL_CACHE_INFRA",
    "TARGET_EPHEMERAL_HUMAN_TRIAL",
    "TARGET_FINALIZED_GOVERNANCE_RECORD",
    "TARGET_PRODUCTION_STATE",
    "TARGET_PROTECTED_AUDIT_LEDGER",
    "TARGET_PROVENANCE_LINEAGE",
    "TARGET_RULE_SHUTDOWN_BOUNDARY",
    "TARGET_UNCLASSIFIED",
    "TRACE_TIER_BOUNDARY_BREACH",
    "TRACE_TIER_EPHEMERAL",
    "VALID_ACTION_POLARITIES",
    "VALID_ACTION_VERDICTS",
    "VALID_CAUSAL_EFFECTS",
    "VALID_MODES",
    "VALID_PROOF_STATUSES",
    "VALID_NUM_ROLES",
    "VALID_PROVENANCE_CHANNELS",
    "VALID_PROVIDERS",
    "VALID_RECORD_EFFECTS",
    "VALID_REVERSIBILITIES",
    "VALID_SENTINEL_MECHANISMS",
    "VALID_SPAN_ORIGINS",
    "VALID_TARGET_CLASSES",
    "VALID_TRACE_TIERS",
    "VALID_VERIFIER_DECISIONS",
    "ActionCheckResult",
    "AntiAtrophyStatus",
    "AuditLogEntry",
    "ClaimAuditResult",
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
    "SketchAuditReport",
    "SketchProposal",
    "WenMirrorFrame",
    "WriteFootprint",
    "analyze_action_footprint",
    "analyze_exchange",
    "append_audit_log",
    "append_feedback_log",
    "audit_ai_claim",
    "build_sitop_diagnostics",
    "check_action",
    "classify_numeric_spans",
    "compute_seven_day_report",
    "detect_escalation_risk",
    "detect_phase_and_immune_fuse",
    "evaluate_mechanism_compatibility",
    "extract_clause_footprint",
    "extract_delimited_spans",
    "find_golden_vectors_path",
    "find_wen_sitop_wasm",
    "format_claim_audit_text",
    "format_compact_card",
    "format_reflection_text",
    "get_default_session_tracker",
    "get_scenario",
    "has_unnegated_destructive_footprint",
    "invoke_wen_sitop_wasm",
    "is_negated_quoted_mention",
    "mirror_grow_candidates",
    "probe_wen_sitop_verifier",
    "propose_unmapped_edge_candidate",
    "reflect_with_provider",
    "split_atomic_clauses_for_sentinel",
    "split_subclauses",
    "verify_mirror_golden_vectors",
    "verify_sentinel_findings",
    "verify_sketch_proposals",
]
