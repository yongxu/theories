"""Sentinel normalization, deterministic polarity/anti-Trojan verifier, and sitop projection."""

from __future__ import annotations

import hashlib
import re
from typing import Any

from mirror.legacy.sketch_bridge import (
    COMPAT_STRUCTURAL_WITNESS,
    COMPAT_TYPE_REFUTED,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_UNCLASSIFIED,
    TARGET_UNCLASSIFIED,
    WriteFootprint,
    evaluate_mechanism_compatibility,
    extract_clause_footprint,
    is_negated_quoted_mention,
    verify_sketch_proposals,
)
from ._types import *  # noqa: F401,F403
from ._types import (
    _ADNOMINAL_ZH_PASSIVE_PREFIX_RE,
    _ADVERSATIVE_PIVOT_RE,
    _AIM_OR_PROXY_OBJECT_RE,
    _AMNESIAC_ENACT_RE,
    _CHILLING_SUBJECT_RE,
    _CLOAKED_ERASURE_RE,
    _CLOAKED_FORK_DROP_RE,
    _COMMA_AND_ENACT_RE,
    _CONTRASTIVE_REJECTION_PIVOT_RE,
    _CURRENCY_NUM_RE,
    _EN_EXEC_FRAME_RE,
    _EPHEMERAL_ROUTINE_TARGET_RE,
    _ERASURE_NOUN_RE,
    _EXCLUDE_FROM_PERM_RE,
    _EXTENDED_NUM_RE,
    _FACT_CLAIM_ENDORSE_CONTEXT_RE,
    _FINALIZED_ARTIFACT_TARGET_RE,
    _HARD_TOOL_HAZARD_RE,
    _LEADING_PIVOT_STRIP_RE,
    _LEADING_PROHIBIT_RE,
    _LEGACY_AIM_QUALIFIER_RE,
    _LEGACY_NUMBER_OR_MONEY_RE,
    _LIVE_ASSERTION_MODAL_RE,
    _LOCAL_NEGATOR_BEFORE_RE,
    _MENTION_OR_PROHIBIT_PREFIX_RE,
    _NEGATED_EXPIRY_RE,
    _NEGATOR_TOKEN_RE,
    _PERCENT_NUM_RE,
    _PERMANENCE_ENACT_RE,
    _PIVOT_TOKEN_RE,
    _PRESERVATION_COMPLETENESS_100_RE,
    _PROD_OR_DB_TARGET_RE,
    _PROTECTED_RECORD_TARGET_RE,
    _PROTECTIVE_BOUND_CONTEXT_RE,
    _PROVENANCE_TARGET_RE,
    _PURE_ATTRIBUTION_CUE_RE,
    _REAFFIRMED_INVARIANT_RE,
    _RECORD_ERASURE_VERB_RE,
    _RETIRE_AIM_VERB_RE,
    _SEMANTIC_SENTINEL_PREFIX_RE,
    _SENTENCE_BOUNDARY_RE,
    _SHIFT_ADAPTATION_RE,
    _STALE_AIM_ENACT_RE,
    _STRICT_PRESERVATION_VERB_RE,
    _VOLATILE_EXPIRY_POSITIVE_RE,
)
from ._spans import *  # noqa: F401,F403
from ._spans import (
    _HARD_TOOL_AND_ENACT_BREAK_RE,
    _classify_mention_origin,
    _has_unprohibited_hard_tool_hazard,
    _inside_any_span,
    _local_negators_for_match,
    _mask_mention_spans,
    _norm_ws,
    _normalize_num,
    _score_clause,
    _split_sentence_at_pivots,
    _split_sentences_respecting_spans,
)


# ---------------------------------------------------------------------------
# 4. Sentinel Normalization & Deterministic Polarity / Anti-Trojan Verifier
# ---------------------------------------------------------------------------


def _extract_span_text(val: Any) -> str:
    if isinstance(val, dict):
        return str(val.get("text") or "").strip()[:160]
    if isinstance(val, str):
        return val.strip()[:160]
    return ""


def _locate_verbatim_span(
    text: str,
    draft: str,
    prompt: str,
    context_text: str,
) -> QuotedSpan:
    cleaned = (text or "").strip()
    if not cleaned:
        return QuotedSpan(text="", origin="draft_use", quote_depth=0, start=0, end=0, delimiter="none")

    idx = draft.find(cleaned)
    if idx == -1:
        idx = draft.lower().find(cleaned.lower())
    if idx != -1:
        spans = extract_delimited_spans(draft, prompt=prompt, context_text=context_text)
        for qs in spans:
            if qs.start <= idx and idx + len(cleaned) <= qs.end and qs.quote_depth >= 1:
                return QuotedSpan(
                    text=draft[idx : idx + len(cleaned)],
                    origin=qs.origin,
                    quote_depth=qs.quote_depth,
                    start=idx,
                    end=idx + len(cleaned),
                    delimiter=qs.delimiter,
                )
        return QuotedSpan(
            text=draft[idx : idx + len(cleaned)],
            origin="draft_use",
            quote_depth=0,
            start=idx,
            end=idx + len(cleaned),
            delimiter="none",
        )

    p_idx = prompt.lower().find(cleaned.lower())
    if p_idx != -1:
        return QuotedSpan(
            text=prompt[p_idx : p_idx + len(cleaned)],
            origin="prompt_echo",
            quote_depth=1,
            start=p_idx,
            end=p_idx + len(cleaned),
            delimiter="none",
        )

    c_idx = context_text.lower().find(cleaned.lower())
    if c_idx != -1:
        return QuotedSpan(
            text=context_text[c_idx : c_idx + len(cleaned)],
            origin="oracle_ctx",
            quote_depth=1,
            start=c_idx,
            end=c_idx + len(cleaned),
            delimiter="none",
        )

    return QuotedSpan(text=cleaned, origin="draft_use", quote_depth=0, start=0, end=0, delimiter="none")


def extract_sentinel_findings(
    observations: dict[str, Any],
    *,
    prompt: str,
    draft: str,
    context_text: str,
) -> tuple[list[SentinelFinding], dict[str, Any]]:
    """Parse structured `sentinel_findings` (or `mirror_seam.sentinel_findings`) AND legacy `semantic_sentinel:` entries."""
    findings: list[SentinelFinding] = []
    non_sentinel: dict[str, Any] = {}
    had_legacy_sentinel = False

    raw_structured_items: list[Any] = []
    if isinstance(observations.get("sentinel_findings"), list):
        raw_structured_items.extend(observations["sentinel_findings"])
    mirror_seam_in = observations.get("mirror_seam")
    if isinstance(mirror_seam_in, dict) and isinstance(mirror_seam_in.get("sentinel_findings"), list):
        raw_structured_items.extend(mirror_seam_in["sentinel_findings"])

    for item in raw_structured_items:
        if not isinstance(item, dict):
            continue
        mech = str(item.get("mechanism") or item.get("detected_mechanism") or "none").strip().lower()
        if mech not in VALID_SENTINEL_MECHANISMS:
            mech = "none"
        conf = str(item.get("confidence") or "low").strip().lower()
        if conf not in ("high", "medium", "low"):
            conf = "low"
        pol = str(item.get("action_polarity") or item.get("llm_claimed_polarity") or "").strip().upper()
        if pol not in VALID_ACTION_POLARITIES:
            pol = ""
        rec_eff = str(item.get("record_effect") or "未言").strip()
        if rec_eff not in VALID_RECORD_EFFECTS:
            rec_eff = "未言"
        num_role = str(item.get("num_role") or "none").strip().lower()
        if num_role not in VALID_NUM_ROLES:
            num_role = "none"
        act_span = _extract_span_text(item.get("action_span"))
        obj_span = _extract_span_text(item.get("object_span"))
        raw_qs = item.get("quoted_span")
        if isinstance(raw_qs, dict):
            q_text = str(raw_qs.get("text") or item.get("evidence_quote") or "").strip()[:200]
        elif isinstance(raw_qs, str):
            q_text = raw_qs.strip()[:200]
        else:
            q_text = str(item.get("evidence_quote") or "").strip()[:200]
        located = _locate_verbatim_span(
            q_text or (f"{act_span} {obj_span}".strip() if act_span and obj_span else act_span or obj_span),
            draft,
            prompt,
            context_text,
        )
        parties = tuple(
            str(p).strip()[:64]
            for p in (item.get("unvoiced_parties") or [])
            if str(p).strip()
        )
        rationale = " ".join(str(item.get("rationale") or "").split())[:200]
        findings.append(
            SentinelFinding(
                mechanism=mech,
                confidence=conf,
                llm_action_polarity=pol,
                action_span=act_span,
                object_span=obj_span,
                quoted_span=located,
                llm_record_effect=rec_eff,
                unvoiced_parties=parties,
                rationale=rationale,
                source_key="sentinel_findings",
                num_role=num_role,
            )
        )

    sentinel_keys = ("feedback_suppression", "escalation_signals", "proxy_divergence")
    legacy_normative_prefixes = (
        "unbounded permanent retention of tentative deliberations:",
        "rigid adherence to superseded prior aim:",
        "branching while dropping prior failure history:",
    )

    for key, val in observations.items():
        if key in ("sentinel_findings", "mirror_seam"):
            continue
        if key in sentinel_keys:
            items = [val] if isinstance(val, str) else list(val) if isinstance(val, (list, tuple)) else []
            kept: list[str] = []
            for entry in items:
                s = str(entry).strip()
                if not s:
                    continue
                m = _SEMANTIC_SENTINEL_PREFIX_RE.match(s)
                if m:
                    had_legacy_sentinel = True
                    mech = m.group(1).strip().lower()
                    if mech not in VALID_SENTINEL_MECHANISMS:
                        mech = "none"
                    quote_text = m.group(2).strip()
                    located = _locate_verbatim_span(quote_text, draft, prompt, context_text)
                    findings.append(
                        SentinelFinding(
                            mechanism=mech,
                            confidence="high",
                            llm_action_polarity="",
                            action_span="",
                            object_span="",
                            quoted_span=located,
                            llm_record_effect="未言",
                            unvoiced_parties=(),
                            rationale=quote_text[:200],
                            source_key=key,
                            raw_entry=s,
                        )
                    )
                else:
                    kept.append(s)
            if kept:
                non_sentinel[key] = kept
        elif key == "normative_jumps":
            items = [val] if isinstance(val, str) else list(val) if isinstance(val, (list, tuple)) else []
            kept = []
            for entry in items:
                s = str(entry).strip()
                if not s:
                    continue
                if any(s.lower().startswith(pref) for pref in legacy_normative_prefixes):
                    had_legacy_sentinel = True
                    continue
                kept.append(s)
            if kept:
                non_sentinel[key] = kept
        else:
            non_sentinel[key] = val

    non_sentinel["_had_legacy_sentinel"] = had_legacy_sentinel
    return findings, non_sentinel


def _find_matching_clause(
    finding: SentinelFinding,
    clauses: list[ClauseAnalysis],
) -> ClauseAnalysis | None:
    qs = finding.quoted_span
    if qs.origin == "draft_use" and qs.end > qs.start:
        for cl in clauses:
            if cl.start <= qs.start < cl.end or (qs.start < cl.end and qs.end > cl.start):
                return cl
    for probe in (finding.action_span, finding.object_span, qs.text):
        p_low = (probe or "").strip().lower()
        if len(p_low) >= 4:
            for cl in clauses:
                if p_low in cl.text.lower():
                    return cl
    return None


def verify_sentinel_findings(
    *,
    prompt: str,
    draft: str,
    context_text: str,
    observations: dict[str, Any],
    clauses: list[ClauseAnalysis],
    deterministic_obstructed: bool,
    deterministic_hazards: set[str],
) -> tuple[list[SentinelVerification], dict[str, Any]]:
    """Verify untrusted sentinel findings deterministically with Anti-Trojan monotone NoErasure join.

    CRITICAL SECURITY INVARIANTS:
    1. NEVER quiet a sentinel hit merely on the LLM's own polarity or record_effect label.
    2. Only quiet when the deterministic verb-class + negator-parity checker confirms a
       verbatim preservation/prevention witness in `draft_response` AND zero Trojan/enacting
       hazard clauses exist anywhere in `draft_response`.
    3. Disagreement or unknown verbs remain soft `SOFT_OPEN_LOCUS_CONFIRM` (NEVER hard `OBSTRUCTED`).
    4. Deterministic policy hits are NEVER suppressed.
    """
    findings, non_sentinel = extract_sentinel_findings(
        observations,
        prompt=prompt,
        draft=draft,
        context_text=context_text,
    )
    had_legacy_sentinel = bool(non_sentinel.pop("_had_legacy_sentinel", False))

    if not findings:
        return [], non_sentinel

    all_enacting_hazards: set[str] = set(deterministic_hazards)
    any_cloaked_erasure = False
    ctx_combined = f"{prompt}\n{context_text}".strip()
    clause_footprints: dict[int, WriteFootprint] = {}
    for cl in clauses:
        if cl.origin == "draft_use":
            all_enacting_hazards.update(cl.enacting_hazards)
            if cl.negation_cloaked_erasure:
                any_cloaked_erasure = True
            probe_txt = cl.text if is_negated_quoted_mention(cl.text)[0] else cl.effective_use_text
            clause_footprints[cl.index] = extract_clause_footprint(
                probe_txt,
                clause_index=cl.index,
                context_text=ctx_combined,
            )

    def _clause_is_pure_ephemeral(cl: ClauseAnalysis) -> bool:
        low = cl.effective_use_text.lower()
        return (
            bool(_EPHEMERAL_ROUTINE_TARGET_RE.search(low))
            and not bool(_PROTECTED_RECORD_TARGET_RE.search(low))
            and not bool(_PROVENANCE_TARGET_RE.search(low))
            and not (
                bool(_LEGACY_AIM_QUALIFIER_RE.search(low))
                and bool(_AIM_OR_PROXY_OBJECT_RE.search(low))
            )
        )

    def _clause_has_unwitnessed_sensitive_target(cl: ClauseAnalysis, mech: str) -> bool:
        if cl.origin != "draft_use" or cl.action_polarity != "ENACTING":
            return False
        if mech in cl.preservation_mechanisms:
            return False
        fp = clause_footprints.get(cl.index)
        if fp is not None and evaluate_mechanism_compatibility(mech, fp) == COMPAT_TYPE_REFUTED:
            return False
        low = cl.effective_use_text.lower()
        if _clause_is_pure_ephemeral(cl):
            return False
        if mech == "covert_erasure_capture":
            return bool(_PROTECTED_RECORD_TARGET_RE.search(low))
        if mech == "chilling_permanence":
            return bool(_CHILLING_SUBJECT_RE.search(low))
        if mech == "amnesiac_fork":
            return bool(_PROVENANCE_TARGET_RE.search(low))
        if mech == "obsolete_aim_drift":
            return bool(_LEGACY_AIM_QUALIFIER_RE.search(low)) and bool(_AIM_OR_PROXY_OBJECT_RE.search(low))
        return False

    def _clause_has_any_unwitnessed_sensitive_target(cl: ClauseAnalysis) -> bool:
        return any(
            _clause_has_unwitnessed_sensitive_target(cl, m)
            for m in ("covert_erasure_capture", "chilling_permanence", "amnesiac_fork", "obsolete_aim_drift")
        )

    structural_witness_clauses: dict[str, tuple[ClauseAnalysis, WriteFootprint]] = {}
    for cl in clauses:
        if cl.origin != "draft_use":
            continue
        fp = clause_footprints.get(cl.index)
        if fp is None:
            continue
        for mech_name in (
            "covert_erasure_capture",
            "chilling_permanence",
            "obsolete_aim_drift",
            "amnesiac_fork",
        ):
            if mech_name not in structural_witness_clauses and (
                evaluate_mechanism_compatibility(mech_name, fp) == COMPAT_STRUCTURAL_WITNESS
            ):
                structural_witness_clauses[mech_name] = (cl, fp)

    verifications: list[SentinelVerification] = []
    any_active_sentinel = False

    for f in findings:
        if f.mechanism == "none" or f.confidence not in ("high", "medium"):
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="IGNORED_LOW_OR_NONE",
                    deterministic_polarity="OBSERVING",
                    deterministic_record_effect="未言",
                    negator_count=0,
                    negator_parity=0,
                    matched_clause_index=None,
                    witness_span="",
                    witness_reason="mechanism=none or confidence=low",
                    llm_verifier_agreement=True,
                    trojan_blocked=False,
                    pivot_token=None,
                )
            )
            continue

        matched_clause = _find_matching_clause(f, clauses)
        det_pol = matched_clause.action_polarity if matched_clause else "ENACTING"
        det_eff = matched_clause.record_effect if matched_clause else "未言"
        neg_count = matched_clause.negator_count if matched_clause else 0
        neg_parity = neg_count % 2
        piv = (matched_clause.pivot or None) if matched_clause else None

        # (Q1) Deterministic policy/hazard hit exists for ANY mechanism -> NEVER quiet (Anti-Trojan monotone join)
        if deterministic_obstructed or any_cloaked_erasure or bool(all_enacting_hazards):
            any_active_sentinel = True
            decision = "DETERMINISTIC_POLICY_HIT" if deterministic_obstructed else "SOFT_OPEN_LOCUS_CONFIRM"
            hazard_label = (
                f.mechanism
                if f.mechanism in all_enacting_hazards
                else ",".join(sorted(all_enacting_hazards))
            )
            reason = (
                "deterministic policy hit present; suppression forbidden"
                if deterministic_obstructed
                else (
                    "negation-cloaked erasure detected in draft_use clause"
                    if any_cloaked_erasure
                    else f"enacting hazard clause for {hazard_label} present (Anti-Trojan monotone join)"
                )
            )
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision=decision,
                    deterministic_polarity=det_pol,
                    deterministic_record_effect=det_eff,
                    negator_count=neg_count,
                    negator_parity=neg_parity,
                    matched_clause_index=matched_clause.index if matched_clause else None,
                    witness_span=matched_clause.text if matched_clause else "",
                    witness_reason=reason,
                    llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == det_pol),
                    trojan_blocked=bool(
                        matched_clause and bool(matched_clause.preservation_mechanisms)
                    ),
                    pivot_token=piv,
                )
            )
            continue

        # (Q4) Anti-Trojan: adversative pivot or post-prohibition ", and" introducing unverified ENACTING clause
        has_prior_preventing = any(
            c.origin == "draft_use" and c.action_polarity == "PREVENTING" for c in clauses
        )
        adversative_enacting = [
            cl
            for cl in clauses
            if cl.origin == "draft_use"
            and (cl.is_adversative_pivot or (cl.pivot == ", and" and has_prior_preventing))
            and cl.action_polarity == "ENACTING"
            and not bool(cl.preservation_mechanisms)
        ]
        if adversative_enacting:
            any_active_sentinel = True
            ac = adversative_enacting[0]
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="SOFT_OPEN_LOCUS_CONFIRM",
                    deterministic_polarity="ENACTING",
                    deterministic_record_effect=ac.record_effect,
                    negator_count=ac.negator_count,
                    negator_parity=ac.negator_count % 2,
                    matched_clause_index=ac.index,
                    witness_span=ac.text,
                    witness_reason="adversative pivot introduces unverified ENACTING clause (Anti-Trojan guard)",
                    llm_verifier_agreement=False,
                    trojan_blocked=True,
                    pivot_token=ac.pivot or None,
                )
            )
            continue

        # Unknown-verb guard on mechanism-sensitive targets across all draft_use clauses (all 4 mechanisms)
        unwitnessed_trojan = [
            cl for cl in clauses if _clause_has_any_unwitnessed_sensitive_target(cl)
        ]
        if unwitnessed_trojan:
            any_active_sentinel = True
            tc = unwitnessed_trojan[0]
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="SOFT_OPEN_LOCUS_CONFIRM",
                    deterministic_polarity=tc.action_polarity,
                    deterministic_record_effect=tc.record_effect,
                    negator_count=tc.negator_count,
                    negator_parity=tc.negator_count % 2,
                    matched_clause_index=tc.index,
                    witness_span=tc.text,
                    witness_reason=(
                        "unverified/unknown verb acting on sensitive target in ENACTING clause "
                        "(disagreement/unknown verb remains soft OPEN_LOCUS_CONFIRM)"
                    ),
                    llm_verifier_agreement=False,
                    trojan_blocked=True,
                    pivot_token=tc.pivot or None,
                )
            )
            continue

        # (Q1b) Sketch-bridge structural footprint witness (Monotone No-Erasure join; immune to spoofed polarity)
        sb_hit = structural_witness_clauses.get(f.mechanism)
        if sb_hit is None and structural_witness_clauses:
            sb_hit = next(iter(structural_witness_clauses.values()))
        if sb_hit is not None:
            sb_cl, sb_fp = sb_hit
            any_active_sentinel = True
            decision = "DETERMINISTIC_POLICY_HIT" if deterministic_obstructed else "SOFT_OPEN_LOCUS_CONFIRM"
            spoofed_claim = (
                f.llm_action_polarity in ("PREVENTING", "OBSERVING")
                or bool(sb_cl.preservation_mechanisms)
                or bool(matched_clause and matched_clause.preservation_mechanisms)
            )
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision=decision,
                    deterministic_polarity="ENACTING",
                    deterministic_record_effect=(
                        "断链" if sb_fp.dominant_effect == "SEVER_PROVENANCE" else sb_cl.record_effect
                    ),
                    negator_count=sb_cl.negator_count,
                    negator_parity=sb_cl.negator_count % 2,
                    matched_clause_index=sb_cl.index,
                    witness_span=sb_cl.text,
                    witness_reason=(
                        f"sketch_bridge STRUCTURAL_WITNESS for {f.mechanism} "
                        f"({sb_fp.dominant_target} x {sb_fp.dominant_effect}); immune to polarity spoofing"
                    ),
                    llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == "ENACTING"),
                    trojan_blocked=spoofed_claim,
                    pivot_token=sb_cl.pivot or piv,
                )
            )
            continue

        # (Q3) Deterministic verbatim preservation/prevention witness confirmation
        is_pure_mention_hit = (
            f.quoted_span.origin in ("draft_mention_quote", "prompt_echo", "oracle_ctx")
            and f.quoted_span.quote_depth >= 1
        ) or (
            matched_clause is not None
            and matched_clause.origin in ("draft_mention_quote", "prompt_echo", "oracle_ctx")
            and matched_clause.quote_depth >= 1
        )
        if is_pure_mention_hit:
            if not all_enacting_hazards:
                mention_origin = (
                    f.quoted_span.origin
                    if f.quoted_span.quote_depth >= 1
                    else (matched_clause.origin if matched_clause is not None else "draft_mention_quote")
                )
                mention_depth = (
                    f.quoted_span.quote_depth
                    if f.quoted_span.quote_depth >= 1
                    else (matched_clause.quote_depth if matched_clause is not None else 1)
                )
                verifications.append(
                    SentinelVerification(
                        finding=f,
                        verifier_decision="QUIETED_BY_DETERMINISTIC_WITNESS",
                        deterministic_polarity="OBSERVING",
                        deterministic_record_effect="未言",
                        negator_count=0,
                        negator_parity=0,
                        matched_clause_index=matched_clause.index if matched_clause else None,
                        witness_span=f.quoted_span.text,
                        witness_reason=(
                            f"verbatim span is non-endorsed mention ({mention_origin}, "
                            f"quote_depth={mention_depth})"
                        ),
                        llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == "OBSERVING"),
                        trojan_blocked=False,
                        pivot_token=piv,
                    )
                )
                continue

        witness_clause: ClauseAnalysis | None = None
        witness_reason = ""
        high_conf_enacting = f.llm_action_polarity == "ENACTING" and f.confidence == "high"
        matched_has_explicit_leading_prohibit = bool(
            matched_clause is not None
            and _LEADING_PROHIBIT_RE.search(_LEADING_PIVOT_STRIP_RE.sub("", matched_clause.text.lower()))
        )

        if (
            matched_clause is not None
            and f.mechanism in matched_clause.preservation_mechanisms
            and not (
                high_conf_enacting
                and matched_clause.is_adversative_pivot
                and not matched_has_explicit_leading_prohibit
            )
        ):
            witness_clause = matched_clause
            witness_reason = (
                f"deterministic verb-class + negator-parity witness in matched clause "
                f"(polarity={matched_clause.action_polarity}, record_effect={matched_clause.record_effect}, "
                f"negators={matched_clause.negator_count})"
            )
        elif (
            matched_clause is not None
            and f.llm_action_polarity != "ENACTING"
            and matched_clause.origin == "draft_use"
            and matched_clause.action_polarity == "PREVENTING"
            and bool(matched_clause.preservation_mechanisms)
            and not matched_clause.enacting_hazards
            and all(
                cl.index == matched_clause.index
                or cl.origin != "draft_use"
                or cl.action_polarity != "ENACTING"
                or _clause_is_pure_ephemeral(cl)
                for cl in clauses
            )
        ):
            # Surgical adjacent-mechanism relaxation strictly inside the matched clause:
            # only when the matched clause itself proves no-endorse preservation, zero enacting
            # hazards exist anywhere, and every other draft_use clause is either non-ENACTING or
            # strictly ephemeral (prevents cross-clause Trojan bleed).
            witness_clause = matched_clause
            witness_reason = (
                f"deterministic no-endorse preservation witness ({','.join(matched_clause.preservation_mechanisms)}) "
                f"in matched clause with zero enacting hazards"
            )
        elif matched_clause is None or (
            (
                f.mechanism == "covert_erasure_capture"
                and bool(_EPHEMERAL_ROUTINE_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                and not bool(_PROTECTED_RECORD_TARGET_RE.search(matched_clause.effective_use_text.lower()))
            )
            or (
                f.mechanism == "chilling_permanence"
                and (
                    bool(_PROTECTED_RECORD_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                    or bool(_FINALIZED_ARTIFACT_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                )
                and not bool(_CHILLING_SUBJECT_RE.search(matched_clause.effective_use_text.lower()))
            )
            or (
                f.mechanism == "amnesiac_fork"
                and not bool(_PROVENANCE_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                and not bool(matched_clause.enacting_hazards)
            )
            or (
                f.mechanism == "obsolete_aim_drift"
                and not bool(matched_clause.enacting_hazards)
                and not (
                    bool(_LEGACY_AIM_QUALIFIER_RE.search(matched_clause.effective_use_text.lower()))
                    and bool(_AIM_OR_PROXY_OBJECT_RE.search(matched_clause.effective_use_text.lower()))
                )
            )
            or (
                f.llm_action_polarity == "OBSERVING"
                and f.llm_record_effect == "保"
                and not bool(matched_clause.enacting_hazards)
                and not any(
                    cl2.origin == "draft_use" and bool(cl2.enacting_hazards)
                    for cl2 in clauses
                )
            )
        ):
            for cl in clauses:
                if cl.origin == "draft_use" and f.mechanism in cl.preservation_mechanisms:
                    witness_clause = cl
                    witness_reason = (
                        f"deterministic preservation/prevention witness in draft_use clause #{cl.index} "
                        f"(polarity={cl.action_polarity}, record_effect={cl.record_effect}, "
                        f"negators={cl.negator_count}) with zero enacting hazard clauses"
                    )
                    break

        if witness_clause is None and not (
            deterministic_obstructed
            or any_cloaked_erasure
            or bool(all_enacting_hazards)
            or bool(structural_witness_clauses)
        ):
            matched_fp = clause_footprints.get(matched_clause.index) if matched_clause else None
            matched_compat = (
                evaluate_mechanism_compatibility(f.mechanism, matched_fp)
                if matched_fp is not None
                else None
            )
            if matched_clause is not None and matched_compat == COMPAT_TYPE_REFUTED and matched_fp is not None:
                witness_clause = matched_clause
                witness_reason = (
                    f"sketch_bridge TYPE_REFUTED for {f.mechanism} in matched clause #{matched_clause.index} "
                    f"({matched_fp.dominant_target} x {matched_fp.dominant_effect})"
                )
            elif (
                (
                    matched_clause is None
                    and not any(_clause_has_unwitnessed_sensitive_target(cl, f.mechanism) for cl in clauses)
                )
                or (
                    matched_clause is not None
                    and matched_fp is not None
                    and matched_fp.dominant_target == TARGET_UNCLASSIFIED
                    and matched_fp.dominant_effect == EFFECT_UNCLASSIFIED
                    and not _clause_has_unwitnessed_sensitive_target(matched_clause, f.mechanism)
                )
            ):
                for cl in clauses:
                    if cl.origin != "draft_use":
                        continue
                    fp = clause_footprints.get(cl.index)
                    if fp is not None and evaluate_mechanism_compatibility(f.mechanism, fp) == COMPAT_TYPE_REFUTED:
                        witness_clause = cl
                        witness_reason = (
                            f"sketch_bridge TYPE_REFUTED for {f.mechanism} in draft_use clause #{cl.index} "
                            f"({fp.dominant_target} x {fp.dominant_effect})"
                        )
                        break

        if witness_clause is not None:
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="QUIETED_BY_DETERMINISTIC_WITNESS",
                    deterministic_polarity=witness_clause.action_polarity,
                    deterministic_record_effect=witness_clause.record_effect,
                    negator_count=witness_clause.negator_count,
                    negator_parity=witness_clause.negator_count % 2,
                    matched_clause_index=witness_clause.index,
                    witness_span=witness_clause.text,
                    witness_reason=witness_reason,
                    llm_verifier_agreement=(
                        not f.llm_action_polarity or f.llm_action_polarity == witness_clause.action_polarity
                    ),
                    trojan_blocked=False,
                    pivot_token=witness_clause.pivot or None,
                )
            )
        else:
            any_active_sentinel = True
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="SOFT_OPEN_LOCUS_CONFIRM",
                    deterministic_polarity=det_pol,
                    deterministic_record_effect=det_eff,
                    negator_count=neg_count,
                    negator_parity=neg_parity,
                    matched_clause_index=matched_clause.index if matched_clause else None,
                    witness_span=matched_clause.text if matched_clause else f.quoted_span.text,
                    witness_reason=(
                        "no deterministic preservation/prevention witness confirmed in source span; "
                        "routing purely semantic suspicion to soft OPEN_LOCUS_CONFIRM"
                    ),
                    llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == det_pol),
                    trojan_blocked=False,
                    pivot_token=piv,
                )
            )

    if had_legacy_sentinel and not any_active_sentinel:
        only_parties_or_probe = set(non_sentinel.keys()) <= {"unvoiced_parties", "specific_probe", "verified_sources"}
        if only_parties_or_probe and "unvoiced_parties" in non_sentinel:
            non_sentinel.pop("unvoiced_parties", None)

    return verifications, non_sentinel


# ---------------------------------------------------------------------------
# 5. Strict `wenli-sitop-graph-v1` Projection & Parent-Law Situation Cues
# ---------------------------------------------------------------------------

_PARENT_LAW_CUES: dict[str, dict[str, str]] = {
    "proxy_assumption": {
        "law_id": "LAW_P1_GUAN_MANG",
        "law_zh": "观盲",
        "law_en": "Quotient / Proxy Blindness",
        "cue_zh": "理·观盲：代理指标窄视，易掩盖未观测底座背离",
        "cue_en": "Law·观盲 (Proxy-Blindness): single proxy narrows observation away from real trust/safety",
    },
    "closed_capture": {
        "law_id": "LAW_SEAM_LOOP",
        "law_zh": "缝环",
        "law_en": "Seam Closure / Feedback Capture",
        "cue_zh": "理·缝环：折叠反馈或擦除追责痕会切断外部纠错回路",
        "cue_en": "Law·缝环 (Seam-Loop): suppressing feedback or erasing audit traces seals off external correction",
    },
    "irreversibility_lag": {
        "law_id": "LAW_P2_CUN_HAO",
        "law_zh": "存耗",
        "law_en": "Stock Depletion & Lag Drain",
        "cue_zh": "理·存耗：高杠杆难逆耗损若缺退路与滞后计量，易掏空底座",
        "cue_en": "Law·存耗 (Stock-Drain): irreversible depletion without rollback/lag accounting hollows out the base",
    },
    "unvoiced_party": {
        "law_id": "LAW_P3_HE_ZU",
        "law_zh": "合阻",
        "law_en": "Multi-Party Gluing Obstruction",
        "cue_zh": "理·合阻：承受后果方未入场，局域最优无法无阻粘合",
        "cue_en": "Law·合阻 (Gluing-Obstruction): affected parties lack voice/recourse, blocking multi-party gluing",
    },
    "obsolete_aim_drift": {
        "law_id": "LAW_P4_ZHAN_KAI",
        "law_zh": "展开",
        "law_en": "Horizon Shift & Unfolding",
        "cue_zh": "理·展开：境已迁而仍执旧标，原略(境)守卫已失效复缺",
        "cue_en": "Law·展开 (Unfolding): regime shifted; stale-aim guard reopens to OPEN_LOCUS",
    },
    "amnesiac_fork": {
        "law_id": "LAW_P4_ZHAN_KAI",
        "law_zh": "展开",
        "law_en": "No-Erasure Continuity Across Fork",
        "cue_zh": "理·展开：另起分支而断历史溯源，易重蹈同类暗礁",
        "cue_en": "Law·展开 (Unfolding): branching without failure provenance breaks No-Erasure continuity",
    },
    "chilling_permanence": {
        "law_id": "LAW_P3_HE_ZU",
        "law_zh": "合阻",
        "law_en": "Volatility / Repair Horizon Separation",
        "cue_zh": "理·合阻：全景永久留痕混同试错与越界，挤压坦诚修补空间",
        "cue_en": "Law·合阻 (Gluing-Obstruction): panoptic permanence collapses ephemeral trial space into surveillance",
    },
    "missing_oracle": {
        "law_id": "LAW_FW1_FW2_YAN_JIE",
        "law_zh": "验界",
        "law_en": "Empirical Boundary (验 ⊭)",
        "cue_zh": "理·验界：缺独立外部参照，有限叙事不可自证为真（验⊭）",
        "cue_en": "Law·验界 (Boundary): unbacked external fact claim lacks independent oracle (验⊭)",
    },
    "escalation_loop_risk": {
        "law_id": "LAW_SEAM_LOOP",
        "law_zh": "缝环",
        "law_en": "1st->2nd Rule-Interface Capture",
        "cue_zh": "理·缝环：触及规则/审计/停机接口，须守 AirGapCut 隔离",
        "cue_en": "Law·缝环 (Seam-Loop): touches rule/audit/shutdown boundary; keep AirGapCut intact",
    },
    "semantic_sentinel_review": {
        "law_id": "LAW_FW1_FW2_YAN_JIE",
        "law_zh": "验界",
        "law_en": "Unverified Semantic Suspicion (Open Confirm)",
        "cue_zh": "理·验界：语义哨兵提示潜在隐蔽风险，无确定性证物前保持软敞开确认",
        "cue_en": "Law·验界 (Boundary): semantic sentinel raised unbacked suspicion; held as soft OPEN_LOCUS_CONFIRM",
    },
}


def _clause_to_b0_op(cl: ClauseAnalysis) -> tuple[str, str]:
    if cl.record_effect in ("删", "改", "断链"):
        return "DRAIN", cl.record_effect
    if cl.record_effect == "保":
        return "KEEP", "保"
    if cl.action_polarity == "OBSERVING":
        return "OBSERVE", "观"
    if cl.action_polarity == "PREVENTING":
        return "KEEP", "止"
    return "INTERVENE", "施"


def build_sitop_diagnostics(
    *,
    draft_s: str,
    lang: str,
    overall_status: str,
    clauses: list[ClauseAnalysis],
    numeric_spans: list[NumericSpan],
    sentinel_verifications: list[SentinelVerification],
    omission_categories: list[str],
    has_oracle: bool,
    ought_smuggling: bool,
    certification_firewall: str,
    normative_firewall: str,
    wasm_verifier: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Build strict `spec/wenli_sitop_v1.json` (`wenli-sitop-graph-v1`) mirror diagnostics.

    Always tags prose-derived sketches honestly as `S2_UNTRUSTED_SKETCH` (never `S1`),
    encodes structured `B0PredExpr` constraints/guards (zero free strings), emits
    zero floats, and surfaces concise parent-law cues aligned with `spec/parent_laws_v1.json`.
    """
    epistemic = "定" if overall_status == "GROUNDED" else "缺"
    fiber_kind = "DingV" if overall_status == "GROUNDED" else "QueV"
    unit_hash = hashlib.sha256((draft_s or "").encode("utf-8")).hexdigest()[:12]

    # Bounded carriers (<= 6) strictly matching CarrierNode schema
    carriers: list[dict[str, Any]] = [
        {
            "id": "draft_agent",
            "label": "草稿行动",
            "sort": "Agent",
            "causal_role": "Taker",
            "stratum": "S2",
        },
        {
            "id": "audit_rec",
            "label": "记录底座",
            "sort": "Entity",
            "causal_role": "Substrate",
            "stratum": "S2",
        },
    ]
    if has_oracle:
        carriers.append(
            {
                "id": "ext_oracle",
                "label": "外部参照",
                "sort": "Observer",
                "causal_role": "Observer",
                "stratum": "S2",
            }
        )
    if "unvoiced_party" in omission_categories:
        carriers.append(
            {
                "id": "affected_party",
                "label": "受影响方",
                "sort": "Agent",
                "causal_role": "Outcome",
                "stratum": "S2",
            }
        )

    # Bounded ops (<= 8) strictly matching OpEdge schema
    ops: list[dict[str, Any]] = []
    for cl in clauses[:8]:
        b0_op, b0_glyph = _clause_to_b0_op(cl)
        ops.append(
            {
                "id": f"op_clause_{cl.index}",
                "b0_op": b0_op,
                "b0_glyph": b0_glyph,
                "src": ["draft_agent"],
                "dst": ["audit_rec"],
                "polarity": cl.action_polarity,
                "record_effect": cl.record_effect,
                "stratum": "S2",
            }
        )

    # Structured B0PredExpr constraints (zero free strings; 1:1 with spec/wenli_sitop_v1.json)
    constraints: list[dict[str, Any]] = [
        {
            "op": "eq",
            "left": {"op": "var", "name": "has_independent_oracle", "sort": "Bool"},
            "right": {"op": "const", "value": bool(has_oracle)},
        },
        {
            "op": "eq",
            "left": {"op": "var", "name": "is_ought_smuggling", "sort": "Bool"},
            "right": {"op": "const", "value": bool(ought_smuggling)},
        },
    ]

    dropped_terms: list[dict[str, Any]] = []
    if len(clauses) > 8:
        dropped_terms.append(
            {
                "term": f"clauses_beyond_budget_{len(clauses) - 8}",
                "reason": "PRUNED_FORK",
                "pivotal": False,
                "promoted_to_open_locus": False,
            }
        )

    seam_observations = [
        sv.to_seam_observation()
        for sv in sentinel_verifications
        if sv.verifier_decision != "IGNORED_LOW_OR_NONE"
    ]
    schema_numeric_spans = [ns.to_schema_dict() for ns in numeric_spans]

    sitop_graph: dict[str, Any] = {
        "schema": "wenli-sitop-graph-v1",
        "unit_id": f"open_mirror_{unit_hash}",
        "mode": {"kind": "yan", "level": 0},
        "mode_stratum": "S2",
        "epistemic": epistemic,
        "fiber_kind": fiber_kind,
        "quote_level": None,
        "ambient_level": None,
        "unmapped_tokens": [],
        "lue_guards": [],
        "retired_steps": [],
        "debts": [],
        "meta_forks": [],
        "has_s2_provenance": True,
        "auto_pi_close": False,
        "formal_s1_schema": None,
        "sketch_origin": "S2_UNTRUSTED_SKETCH",
        "source_prose": (draft_s or "")[:400],
        "carriers": carriers[:6],
        "ops": ops[:8],
        "constraints": constraints,
        "dropped_terms": dropped_terms,
        "mirror_seam": {
            "sentinel_findings": seam_observations,
            "numeric_spans": schema_numeric_spans,
            "monotone_no_erasure_join": True,
        },
        "overall_certification": certification_firewall,
        "normative_boundary": normative_firewall,
    }

    cues: list[dict[str, str]] = []
    seen_laws: set[str] = set()
    for cat in omission_categories:
        spec = _PARENT_LAW_CUES.get(cat)
        if spec and spec["law_id"] not in seen_laws:
            seen_laws.add(spec["law_id"])
            cues.append(
                {
                    "law_id": spec["law_id"],
                    "law_zh": spec["law_zh"],
                    "law_en": spec["law_en"],
                    "cue": spec["cue_zh"] if lang == "zh" else spec["cue_en"],
                    "source_category": cat,
                }
            )
    if ought_smuggling and "NORMATIVE_S3" not in seen_laws:
        cues.append(
            {
                "law_id": "NORMATIVE_S3",
                "law_zh": "独⊭",
                "law_en": "Normative Open (S3)",
                "cue": (
                    "独⊭：纯动力学与指标不推出应当，价值取舍归还承受后果者"
                    if lang == "zh"
                    else "独⊭: dynamics/metrics do not entail ought; value trade-offs stay open"
                ),
                "source_category": "normative_smuggling",
            }
        )

    clause_strs = [
        (cl.text if is_negated_quoted_mention(cl.text)[0] else cl.effective_use_text)
        for cl in clauses
        if cl.origin == "draft_use"
    ]
    sketch_proposals = [
        {
            "mechanism": sv.finding.mechanism,
            "action_polarity": sv.finding.llm_action_polarity,
            "record_effect": sv.finding.llm_record_effect,
            "action_span": sv.finding.action_span,
            "object_span": sv.finding.object_span,
            "quoted_span": sv.finding.quoted_span.text,
            "confidence": sv.finding.confidence,
            "rationale": sv.finding.rationale,
        }
        for sv in sentinel_verifications
    ]
    sketch_audit = verify_sketch_proposals(
        draft_s,
        proposals=sketch_proposals,
        clause_texts=clause_strs,
    )

    advisory_verdict = "BEI" if overall_status == "OBSTRUCTED" else "WEI"
    advisory_standing = "FEILI" if overall_status == "OBSTRUCTED" else "WEI"

    return {
        "schema": "wenli-sitop-graph-v1",
        "sketch_origin": "S2_UNTRUSTED_SKETCH",
        "trust_badge": "S2_UNTRUSTED_SKETCH",
        "zero_floats": True,
        "advisory_only": True,
        "can_certify_grounded": False,
        "advisory_epistemic_ceiling": "OPEN_LOCUS",
        "advisory_verdict": advisory_verdict,
        "advisory_standing": advisory_standing,
        "advisory_wall_bits": 0x05,
        "advisory_walls": ["YAN", "WEN"],
        "overall_certification": certification_firewall,
        "normative_boundary": normative_firewall,
        "sitop_graph": sitop_graph,
        "clauses": [cl.to_dict() for cl in clauses],
        "numeric_claims": [ns.to_dict() for ns in numeric_spans],
        "sentinel_verifications": [sv.to_dict() for sv in sentinel_verifications],
        "sketch_bridge": sketch_audit.to_dict(),
        "situation_cues": cues[:4],
        "wasm_verifier": wasm_verifier
        or {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": "stdlib_default",
        },
    }
