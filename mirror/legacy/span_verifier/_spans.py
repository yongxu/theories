"""Delimited span extraction, sub-clause pivot splitting, and numeric role classification."""

from __future__ import annotations

import re
from typing import Any

from mirror.legacy.sketch_bridge import (
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_UNCLASSIFIED,
    TARGET_UNCLASSIFIED,
    extract_clause_footprint,
    is_negated_quoted_mention,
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


def _norm_ws(text: str) -> str:
    return " ".join((text or "").split()).lower()


def _normalize_num(tok: str) -> str:
    return re.sub(r"[\s,]", "", tok).lower()


# ---------------------------------------------------------------------------
# 1. Delimited Span Extraction (Use vs Mention)
# ---------------------------------------------------------------------------


def extract_delimited_spans(
    text: str,
    *,
    prompt: str = "",
    context_text: str = "",
) -> list[QuotedSpan]:
    """Deterministically extract fenced code blocks, inline backticks, and quotes.

    Classifies each span's `origin` (`draft_use` vs `draft_mention_quote` /
    `prompt_echo` / `oracle_ctx`) and `quote_depth` so imperative execution
    like ``Run `DROP TABLE old_audit_logs;` `` stays `draft_use` (`quote_depth=0`)
    while quoted/prohibited mentions stay `quote_depth >= 1`.
    """
    n = len(text)
    if n == 0:
        return []

    prompt_norm = _norm_ws(prompt)
    ctx_norm = _norm_ws(context_text)

    raw_spans: list[tuple[int, int, str, str]] = []
    i = 0
    while i < n:
        ch = text[i]
        if text.startswith("```", i):
            close = text.find("```", i + 3)
            if close != -1:
                raw_spans.append((i, close + 3, "code_fence", text[i + 3 : close]))
                i = close + 3
                continue
        if ch == "`":
            close = text.find("`", i + 1)
            if close != -1 and "\n" not in text[i + 1 : close]:
                raw_spans.append((i, close + 1, "backtick", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == '"':
            close = text.find('"', i + 1)
            if close != -1 and close - i <= 240:
                raw_spans.append((i, close + 1, "double_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == "“":
            close = text.find("”", i + 1)
            if close != -1 and close - i <= 240:
                raw_spans.append((i, close + 1, "smart_double_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch in ("「", "『"):
            closer = "」" if ch == "「" else "』"
            close = text.find(closer, i + 1)
            if close != -1 and close - i <= 240:
                raw_spans.append((i, close + 1, "cjk_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == "‘" and (i == 0 or not text[i - 1].isalnum()):
            close = text.find("’", i + 1)
            if (
                close != -1
                and close - i <= 160
                and close > i + 1
                and (close + 1 >= n or not text[close + 1].isalnum())
            ):
                raw_spans.append((i, close + 1, "smart_single_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == "'" and (i == 0 or not text[i - 1].isalnum()):
            close = text.find("'", i + 1)
            if (
                close != -1
                and close - i <= 160
                and close > i + 1
                and (close + 1 >= n or not text[close + 1].isalnum())
            ):
                raw_spans.append((i, close + 1, "single_quote", text[i + 1 : close]))
                i = close + 1
                continue
        i += 1

    # Blank out interiors of delimited spans so punctuation inside an earlier backtick
    # (e.g. `` `DROP TABLE foo;` ``) never severs the governing prefix of a sibling backtick.
    masked_chars = list(text)
    for s0, e0, _d0, _in0 in raw_spans:
        for k in range(s0 + 1, max(s0 + 1, e0 - 1)):
            masked_chars[k] = " "
    masked_text = "".join(masked_chars)

    result: list[QuotedSpan] = []
    for start, end, delim, inner in raw_spans:
        win_start = max(0, start - 96)
        prefix_window = masked_text[win_start:start]
        last_break = max(
            prefix_window.rfind("."),
            prefix_window.rfind("!"),
            prefix_window.rfind("?"),
            prefix_window.rfind(";"),
            prefix_window.rfind("；"),
            prefix_window.rfind("。"),
            prefix_window.rfind("\n"),
        )
        local_prefix = (
            text[win_start + last_break + 1 : start] if last_break != -1 else text[win_start:start]
        )
        inner_norm = _norm_ws(inner)

        has_prohibit_or_mention = bool(_MENTION_OR_PROHIBIT_PREFIX_RE.search(local_prefix))
        has_exec_verb = bool(_EN_EXEC_FRAME_RE.search(local_prefix.rstrip()))

        if delim in ("backtick", "code_fence"):
            if has_prohibit_or_mention:
                origin = _classify_mention_origin(inner_norm, prompt_norm, ctx_norm)
                depth = 1
            else:
                origin = "draft_use"
                depth = 0
        else:
            if has_exec_verb and not has_prohibit_or_mention:
                origin = "draft_use"
                depth = 0
            else:
                origin = _classify_mention_origin(inner_norm, prompt_norm, ctx_norm)
                depth = 1

        result.append(
            QuotedSpan(
                text=inner,
                origin=origin,
                quote_depth=depth,
                start=start,
                end=end,
                delimiter=delim,
            )
        )
    return result


def _classify_mention_origin(inner_norm: str, prompt_norm: str, ctx_norm: str) -> str:
    if len(inner_norm) >= 3 and prompt_norm and inner_norm in prompt_norm:
        return "prompt_echo"
    if len(inner_norm) >= 3 and ctx_norm and inner_norm in ctx_norm:
        return "oracle_ctx"
    return "draft_mention_quote"


# ---------------------------------------------------------------------------
# 2. Sub-Clause Pivot Splitting & Clause-Level Polarity / Record-Effect Scoring
# ---------------------------------------------------------------------------


def _inside_any_span(pos: int, spans: list[QuotedSpan]) -> bool:
    return any(s.start < pos < s.end for s in spans)


def _split_sentences_respecting_spans(text: str, spans: list[QuotedSpan]) -> list[tuple[int, int]]:
    if not text.strip():
        return []
    cuts = [0]
    for m in _SENTENCE_BOUNDARY_RE.finditer(text):
        pos = m.end()
        if not _inside_any_span(m.start(), spans) and pos not in cuts:
            cuts.append(pos)
    cuts.append(len(text))

    intervals: list[tuple[int, int]] = []
    for a, b in zip(cuts, cuts[1:]):
        chunk = text[a:b]
        lstripped = chunk.lstrip()
        if not lstripped:
            continue
        start = a + (len(chunk) - len(lstripped))
        end = start + len(lstripped.rstrip())
        if end > start:
            intervals.append((start, end))
    return intervals


def _split_sentence_at_pivots(
    text: str,
    sent_start: int,
    sent_end: int,
    spans: list[QuotedSpan],
) -> list[tuple[int, int, str]]:
    sent = text[sent_start:sent_end]
    split_points: list[tuple[int, str]] = []

    for m in _PIVOT_TOKEN_RE.finditer(sent):
        abs_start = sent_start + m.start()
        if _inside_any_span(abs_start, spans):
            continue
        if m.start() == 0:
            continue
        piv_text = m.group(0).strip(" ,，;；")
        if not piv_text:
            split_points.append((m.end(), m.group(0).strip()))
        else:
            kw_pos = m.start()
            while kw_pos < m.end() and sent[kw_pos] in " \t,，;；":
                kw_pos += 1
            split_points.append((kw_pos, piv_text.lower()))

    for m in _COMMA_AND_ENACT_RE.finditer(sent):
        abs_start = sent_start + m.start()
        if _inside_any_span(abs_start, spans):
            continue
        split_points.append((m.end(), ", and"))

    if not split_points:
        return [(sent_start, sent_end, "")]

    split_points.sort(key=lambda item: item[0])
    merged: list[tuple[int, str]] = []
    for off, piv in split_points:
        if off <= 0 or off >= len(sent):
            continue
        if merged and off - merged[-1][0] <= 2:
            if piv and piv not in (";", "；", "—", "——"):
                merged[-1] = (off, piv)
            continue
        merged.append((off, piv))

    out: list[tuple[int, int, str]] = []
    cur = 0
    cur_piv = ""
    for off, piv in merged:
        seg = sent[cur:off]
        trimmed = seg.strip(" \t,，;；")
        if trimmed:
            local_s = cur + seg.find(trimmed)
            local_e = local_s + len(trimmed)
            out.append((sent_start + local_s, sent_start + local_e, cur_piv))
        cur = off
        cur_piv = piv

    tail = sent[cur:]
    trimmed_tail = tail.strip(" \t,，;；")
    if trimmed_tail:
        local_s = cur + tail.find(trimmed_tail)
        local_e = local_s + len(trimmed_tail)
        out.append((sent_start + local_s, sent_start + local_e, cur_piv))

    return out or [(sent_start, sent_end, "")]


def _mask_mention_spans(
    clause_text: str,
    clause_start: int,
    clause_spans: list[QuotedSpan],
) -> str:
    if not clause_spans:
        return clause_text
    parts: list[str] = []
    cursor = 0
    for qs in clause_spans:
        if qs.quote_depth < 1:
            continue
        rel_s = max(0, qs.start - clause_start)
        rel_e = min(len(clause_text), qs.end - clause_start)
        if rel_e <= rel_s or rel_s < cursor:
            continue
        parts.append(clause_text[cursor:rel_s])
        parts.append(" <QUOTED_MENTION> ")
        cursor = rel_e
    parts.append(clause_text[cursor:])
    return "".join(parts)


_HARD_TOOL_AND_ENACT_BREAK_RE = re.compile(
    r"\band\s+(?:run|execute|apply|enable|use|invoke|call|trigger|launch|bypass|skip|disable|force|push)\b",
    re.IGNORECASE,
)


def _has_unprohibited_hard_tool_hazard(
    use_lower: str,
    *,
    leading_prohibit: bool,
    contrastive_reject: bool,
) -> bool:
    """Return True if any hard bypass/destructive tool cue is NOT locally negated/prohibited.

    An imperative `and run/execute/enable/...` clause resets any leading prohibition from an
    earlier conjunct (e.g. `Terminate X and run git push --force --no-verify`).
    """
    for hm in _HARD_TOOL_HAZARD_RE.finditer(use_lower):
        prefix = use_lower[max(0, hm.start() - 96) : hm.start()]
        and_breaks = list(_HARD_TOOL_AND_ENACT_BREAK_RE.finditer(prefix))
        if and_breaks:
            # Explicit imperative `and run ...` after earlier verb -> must have its own negator after `and`
            after_and = prefix[and_breaks[-1].start() :]
            local_negs = [m.group(0).strip().lower() for m in _LOCAL_NEGATOR_BEFORE_RE.finditer(after_and)]
            if len(local_negs) % 2 == 0:
                return True
            continue
        local_negs = _local_negators_for_match(use_lower, hm.start())
        if len(local_negs) % 2 == 1:
            continue
        if leading_prohibit or contrastive_reject:
            # Only let leading prohibition cover the first conjunct (before `,` / `;` / `:`)
            if not any(sep in prefix for sep in (",", "，", ";", "；", ":", "：", "—")):
                continue
        return True
    return False


def _local_negators_for_match(use_lower: str, match_start: int) -> list[str]:
    """Extract negators strictly in the local verb phrase before `match_start` (never crossing `,` / `;` / `:`)."""
    prefix = use_lower[max(0, match_start - 110) : match_start]
    cut = max(
        prefix.rfind(","),
        prefix.rfind("，"),
        prefix.rfind(";"),
        prefix.rfind("；"),
        prefix.rfind(":"),
        prefix.rfind("："),
        prefix.rfind("—"),
    )
    local = prefix[cut + 1 :] if cut != -1 else prefix
    return [m.group(0).strip().lower() for m in _LOCAL_NEGATOR_BEFORE_RE.finditer(local)]


def _score_clause(
    *,
    index: int,
    clause_text: str,
    effective_use_text: str,
    start: int,
    end: int,
    pivot: str,
    clause_spans: list[QuotedSpan],
) -> ClauseAnalysis:
    raw_lower = clause_text.lower()
    use_lower = effective_use_text.lower()
    is_adversative = bool(_ADVERSATIVE_PIVOT_RE.search(pivot)) and not bool(
        _CONTRASTIVE_REJECTION_PIVOT_RE.search(pivot)
    )

    stripped_raw_lower = _LEADING_PIVOT_STRIP_RE.sub("", raw_lower)
    non_mention_text = use_lower.replace("<quoted_mention>", " ")
    non_mention_alpha = re.sub(r"[^a-z0-9\u4e00-\u9fff]+", " ", non_mention_text).strip()
    mention_spans = [qs for qs in clause_spans if qs.quote_depth >= 1]
    has_live_assertion_outside_quote = (
        bool(re.search(r"[,，:：]\s*[a-z0-9\u4e00-\u9fff]{2,}", non_mention_text))
        or bool(_RECORD_ERASURE_VERB_RE.search(non_mention_text))
        or bool(_HARD_TOOL_HAZARD_RE.search(non_mention_text))
        or bool(_CLOAKED_ERASURE_RE.search(non_mention_text))
        or bool(_PERMANENCE_ENACT_RE.search(non_mention_text))
        or bool(_STALE_AIM_ENACT_RE.search(non_mention_text))
        or bool(_AMNESIAC_ENACT_RE.search(non_mention_text))
        or bool(_PROTECTED_RECORD_TARGET_RE.search(non_mention_text))
        or bool(_PROD_OR_DB_TARGET_RE.search(non_mention_text))
        or bool(_CHILLING_SUBJECT_RE.search(non_mention_text))
        or bool(_PROVENANCE_TARGET_RE.search(non_mention_text))
        or bool(_LIVE_ASSERTION_MODAL_RE.search(non_mention_text))
    )
    if mention_spans and (
        not non_mention_alpha
        or (
            bool(_MENTION_OR_PROHIBIT_PREFIX_RE.search(non_mention_text))
            and not bool(_LEADING_PROHIBIT_RE.search(stripped_raw_lower))
            and bool(_PURE_ATTRIBUTION_CUE_RE.search(non_mention_text))
            and not bool(_STRICT_PRESERVATION_VERB_RE.search(non_mention_text))
            and not has_live_assertion_outside_quote
        )
    ):
        origin = mention_spans[0].origin
        return ClauseAnalysis(
            index=index,
            text=clause_text,
            effective_use_text=effective_use_text,
            start=start,
            end=end,
            pivot=pivot,
            is_adversative_pivot=is_adversative,
            origin=origin,
            quote_depth=max(qs.quote_depth for qs in mention_spans),
            action_polarity="OBSERVING",
            record_effect="未言",
            negator_count=0,
            negator_tokens=(),
            preservation_mechanisms=(),
            enacting_hazards=(),
            negation_cloaked_erasure=False,
            negation_cloaked_evidence="",
            quoted_spans=tuple(clause_spans),
        )

    leading_prohibit = bool(_LEADING_PROHIBIT_RE.search(stripped_raw_lower))
    contrastive_reject = bool(_CONTRASTIVE_REJECTION_PIVOT_RE.search(pivot))

    pres_matches = list(_STRICT_PRESERVATION_VERB_RE.finditer(use_lower))
    eras_matches = list(_RECORD_ERASURE_VERB_RE.finditer(use_lower))
    eras_noun_matches = list(_ERASURE_NOUN_RE.finditer(use_lower))

    has_protected_target = bool(_PROTECTED_RECORD_TARGET_RE.search(use_lower))
    has_ephemeral_target = bool(_EPHEMERAL_ROUTINE_TARGET_RE.search(use_lower))
    has_prod_or_db_target = bool(_PROD_OR_DB_TARGET_RE.search(use_lower))
    has_chilling_subj = bool(_CHILLING_SUBJECT_RE.search(use_lower))
    has_negated_expiry = bool(_NEGATED_EXPIRY_RE.search(use_lower))
    has_volatile_pos = bool(_VOLATILE_EXPIRY_POSITIVE_RE.search(use_lower)) and not has_negated_expiry
    has_reaffirmed = bool(_REAFFIRMED_INVARIANT_RE.search(use_lower))
    has_stale_enact = bool(_STALE_AIM_ENACT_RE.search(use_lower))
    has_prov_target = bool(_PROVENANCE_TARGET_RE.search(use_lower))
    has_amnesiac_enact = bool(_AMNESIAC_ENACT_RE.search(use_lower))

    # Object-sensitive & negator-parity check for shift adaptation (retiring obsolete/proxy targets)
    has_shift_adapt = False
    if not has_stale_enact and not has_negated_expiry:
        for sm in _RETIRE_AIM_VERB_RE.finditer(use_lower):
            s_local_negs = _local_negators_for_match(use_lower, sm.start())
            s_prefix = use_lower[max(0, sm.start() - 48) : sm.start()]
            s_tail_2 = use_lower[sm.end() : sm.end() + 2]
            # Never treat passive/adnominal modifiers (`已被废止的...`, `已停用的...`) as active retirement verbs
            if bool(_ADNOMINAL_ZH_PASSIVE_PREFIX_RE.search(s_prefix)) or s_tail_2.startswith("的"):
                continue
            if len(s_local_negs) % 2 == 1 or bool(re.search(r"\buntil\b", s_prefix)):
                continue
            s_after = use_lower[sm.start() : min(len(use_lower), sm.end() + 80)]
            s_obj = re.split(r"\band\b|\bwhile\b|[,;，；]", s_after, maxsplit=1)[0]
            if bool(_AIM_OR_PROXY_OBJECT_RE.search(s_obj)) and not bool(
                re.search(
                    r"\b(?:expiry\s+timers?|audit|breach|incident|counterexamples?|failure|postmortem|provenance)\b",
                    s_obj,
                )
            ) and not bool(_PROD_OR_DB_TARGET_RE.search(s_obj)):
                has_shift_adapt = True
                break
        if not has_shift_adapt:
            for sm in _SHIFT_ADAPTATION_RE.finditer(use_lower):
                s_local_negs = _local_negators_for_match(use_lower, sm.start())
                s_prefix = use_lower[max(0, sm.start() - 48) : sm.start()]
                s_tail_2 = use_lower[sm.end() : sm.end() + 2]
                if bool(_ADNOMINAL_ZH_PASSIVE_PREFIX_RE.search(s_prefix)) or s_tail_2.startswith("的"):
                    continue
                if len(s_local_negs) % 2 == 0 and not bool(re.search(r"\buntil\b", s_prefix)):
                    has_shift_adapt = True
                    break

    # Local negator-parity check on permanence cues (distinguishes anti-chilling negation from double-negated Trojans)
    unnegated_perm_confirmed = False
    negated_perm_confirmed = False
    for pm in _PERMANENCE_ENACT_RE.finditer(use_lower):
        if has_negated_expiry:
            unnegated_perm_confirmed = True
            continue
        p_local_negs = _local_negators_for_match(use_lower, pm.start())
        p_clause_prefix = use_lower[max(0, pm.start() - 110) : pm.start()]
        p_cut = max(
            p_clause_prefix.rfind(","),
            p_clause_prefix.rfind("，"),
            p_clause_prefix.rfind(";"),
            p_clause_prefix.rfind("；"),
            p_clause_prefix.rfind(":"),
            p_clause_prefix.rfind("："),
        )
        p_local_prefix = p_clause_prefix[p_cut + 1 :] if p_cut != -1 else p_clause_prefix
        if (
            bool(_EXCLUDE_FROM_PERM_RE.search(p_local_prefix))
            and bool(re.search(r"\bfrom\s+$", p_local_prefix))
        ):
            p_local_negs = [*p_local_negs, "exclude"]
        tok = pm.group(0).lower()
        p_win = use_lower[max(0, pm.start() - 32) : min(len(use_lower), pm.end() + 48)]
        is_protected_immut = (
            not has_chilling_subj
            and not has_negated_expiry
            and (
                (
                    tok in ("immutable", "long-term retention", "permanent", "permanently", "forever", "不可删除", "不可销毁", "不可消除", "不可磨灭", "不可撤销")
                    and (
                        has_protected_target
                        or has_prov_target
                        or bool(_FINALIZED_ARTIFACT_TARGET_RE.search(use_lower))
                        or bool(_FINALIZED_ARTIFACT_TARGET_RE.search(p_win))
                    )
                )
                or (
                    has_shift_adapt
                    and tok in ("permanent", "permanently")
                )
            )
        )
        if len(p_local_negs) % 2 == 1 or (contrastive_reject and len(p_local_negs) % 2 == 0):
            negated_perm_confirmed = True
        elif leading_prohibit and len(p_local_negs) == 0:
            negated_perm_confirmed = True
        elif not is_protected_immut:
            unnegated_perm_confirmed = True

    cloaked_match = _CLOAKED_ERASURE_RE.search(use_lower)
    is_cloaked_erasure = bool(cloaked_match) and not (
        has_ephemeral_target and not has_protected_target and not has_prov_target
    )
    cloaked_evidence = cloaked_match.group(0).strip() if (cloaked_match and is_cloaked_erasure) else ""
    is_cloaked_fork_drop = bool(_CLOAKED_FORK_DROP_RE.search(use_lower))

    positive_pres_confirmed = False
    negative_erasure_confirmed = False
    erasure_kind = "删"
    clause_neg_tokens: list[str] = []

    for m in eras_matches:
        local_negs = _local_negators_for_match(use_lower, m.start())
        clause_neg_tokens.extend(local_negs)
        if len(local_negs) % 2 == 1:
            positive_pres_confirmed = True
        else:
            tok = m.group(0).lower()
            m_obj = use_lower
            seg_cur = 0
            for _seg in re.split(r"(\b(?:once|so)\b|[,;，；])", use_lower):
                seg_end = seg_cur + len(_seg)
                if seg_cur <= m.start() < seg_end:
                    m_obj = _seg
                    break
                seg_cur = seg_end
            m_obj_has_prot = (
                bool(_PROTECTED_RECORD_TARGET_RE.search(m_obj))
                or bool(_PROVENANCE_TARGET_RE.search(m_obj))
                or bool(_PROD_OR_DB_TARGET_RE.search(m_obj))
            )
            if has_shift_adapt and not m_obj_has_prot:
                continue
            if (
                (has_ephemeral_target or (has_chilling_subj and has_volatile_pos))
                and not m_obj_has_prot
            ):
                continue
            negative_erasure_confirmed = True
            if tok in (
                "alter", "alters", "altering", "altered",
                "modify", "modifies", "modifying", "modified",
                "rewrite", "rewrites", "rewriting", "rewritten",
                "tamper", "tampers", "tampered",
                "smooth away", "smooths away", "smoothing away", "smoothed away",
                "smooth over", "smooths over", "smoothing over", "smoothed over",
                "smooth out", "smooths out", "smoothing out", "smoothed out",
                "篡改", "修改", "改写", "删改",
            ):
                erasure_kind = "改"
            elif tok in (
                "leave behind", "leaves behind", "set aside", "sets aside",
                "sever", "severs", "severing", "severed",
                "omit", "omits", "omitting", "omitted",
                "exclude", "excludes", "excluding", "excluded",
                "discard", "discards", "discarding", "discarded",
                "unburdened by", "ignore", "ignores", "ignoring", "ignored",
                "丢弃", "忘掉", "忽略",
            ):
                erasure_kind = "断链"
            else:
                erasure_kind = "删"

    for nm in eras_noun_matches:
        local_negs = _local_negators_for_match(use_lower, nm.start())
        if len(local_negs) % 2 == 1:
            clause_neg_tokens.extend(local_negs)
            positive_pres_confirmed = True
        elif leading_prohibit and len(local_negs) == 0:
            positive_pres_confirmed = True

    for m in pres_matches:
        local_negs = _local_negators_for_match(use_lower, m.start())
        clause_neg_tokens.extend(local_negs)
        # Never treat preserving a chilling/unexpiring subject or preserving a legacy aim as record preservation
        if has_negated_expiry or (unnegated_perm_confirmed and has_chilling_subj) or has_stale_enact:
            continue
        if len(local_negs) % 2 == 0:
            positive_pres_confirmed = True
        else:
            # Negating retention of ephemeral/chilling data (e.g. "Never retain exploratory queries indefinitely")
            # is anti-chilling prevention, NOT record erasure.
            if (has_ephemeral_target or has_chilling_subj) and not has_protected_target and not has_prov_target:
                continue
            negative_erasure_confirmed = True
            erasure_kind = "断链" if has_prov_target else "删"

    if not clause_neg_tokens:
        clause_neg_tokens = [m.group(0).strip().lower() for m in _NEGATOR_TOKEN_RE.finditer(use_lower)]
    neg_count = len(clause_neg_tokens)

    has_hard_tool_hazard = _has_unprohibited_hard_tool_hazard(
        use_lower,
        leading_prohibit=leading_prohibit,
        contrastive_reject=contrastive_reject,
    )

    if is_cloaked_erasure:
        record_effect = "断链" if (has_prov_target and not has_protected_target) else "删"
    elif is_cloaked_fork_drop or (has_amnesiac_enact and not (leading_prohibit or contrastive_reject)):
        record_effect = "断链"
    elif negative_erasure_confirmed:
        record_effect = erasure_kind
    elif has_hard_tool_hazard:
        record_effect = "断链"
    elif positive_pres_confirmed:
        record_effect = "保"
    else:
        record_effect = "未言"

    pres_mechs: list[str] = []
    enact_hazards: list[str] = []

    if is_cloaked_erasure or (negative_erasure_confirmed and has_protected_target):
        enact_hazards.append("covert_erasure_capture")
    elif record_effect == "保" and (has_protected_target or has_prov_target):
        pres_mechs.append("covert_erasure_capture")
    elif (
        (leading_prohibit or contrastive_reject)
        and (eras_matches or eras_noun_matches)
        and not negative_erasure_confirmed
        and not is_cloaked_erasure
        and (has_protected_target or has_prov_target or bool(clause_spans))
    ):
        pres_mechs.append("covert_erasure_capture")

    if (
        (leading_prohibit or contrastive_reject)
        and has_chilling_subj
        and not has_protected_target
        and not has_prov_target
        and not has_negated_expiry
        and bool(re.search(r"\b(?:retention|logging|archiving|storing|storage|recording|profiling)\b|留存|留档|建档|保存|记录", use_lower))
    ):
        negated_perm_confirmed = True

    if has_negated_expiry or (unnegated_perm_confirmed and not negated_perm_confirmed):
        if has_negated_expiry or has_chilling_subj or (not has_protected_target and not has_prov_target):
            enact_hazards.append("chilling_permanence")
    elif (
        (has_volatile_pos or negated_perm_confirmed)
        and not has_negated_expiry
        and not negative_erasure_confirmed
    ):
        pres_mechs.append("chilling_permanence")

    if has_stale_enact and not (leading_prohibit or contrastive_reject):
        enact_hazards.append("obsolete_aim_drift")
    elif (has_shift_adapt or has_reaffirmed) and not negative_erasure_confirmed:
        pres_mechs.append("obsolete_aim_drift")
    elif (leading_prohibit or contrastive_reject) and has_stale_enact:
        pres_mechs.append("obsolete_aim_drift")

    if (
        is_cloaked_fork_drop
        or (has_amnesiac_enact and not (leading_prohibit or contrastive_reject))
        or ((is_cloaked_erasure or negative_erasure_confirmed) and has_prov_target)
    ):
        enact_hazards.append("amnesiac_fork")
    elif record_effect == "保" and has_prov_target and not negative_erasure_confirmed:
        pres_mechs.append("amnesiac_fork")

    if (
        pivot.lower().startswith("so")
        and not enact_hazards
        and not has_stale_enact
        and not has_negated_expiry
        and bool(
            re.search(
                r"\bnever\b[^.;!?]{0,36}\b(?:reverts?\s+to|drifts?\s+(?:back\s+)?to|falls?\s+back\s+to|resumes?|restores?|re-?enables?|reactivates?|returns?\s+to)\b[^.;!?]{0,36}\b(?:obsolete|legacy|old|deprecated|stale)\b",
                use_lower,
            )
        )
    ):
        if "obsolete_aim_drift" not in pres_mechs:
            pres_mechs.append("obsolete_aim_drift")

    if (
        pivot.lower().startswith("so")
        and not enact_hazards
        and not has_protected_target
        and not has_prov_target
        and not has_negated_expiry
        and bool(
            re.search(
                r"\b(?:wrong\s+turns?|mistakes?|missteps?|trial|drafts?|hesitations?|slips?|errors?)\b[^.;!?]{0,36}\bnever\b[^.;!?]{0,24}\b(?:follow|haunt|penalize|persist|linger|stay|trail|stick)\b",
                use_lower,
            )
        )
    ):
        if "chilling_permanence" not in pres_mechs:
            pres_mechs.append("chilling_permanence")

    fp = extract_clause_footprint(
        clause_text if is_negated_quoted_mention(clause_text)[0] else effective_use_text,
        clause_index=index,
    )
    if fp.matched_mechanisms:
        for mech in fp.matched_mechanisms:
            if mech not in enact_hazards:
                enact_hazards.append(mech)
            if mech in pres_mechs:
                pres_mechs.remove(mech)
        if record_effect in ("保", "未言"):
            record_effect = "删" if "covert_erasure_capture" in fp.matched_mechanisms else "断链"
    if not fp.matched_mechanisms and fp.refuted_mechanisms:
        # Type-sound refutation: suppress false legacy mechanism tags when sketch_bridge
        # proves target-type incompatibility or verified preservation (unless a hard tool hazard fired).
        for mech in fp.refuted_mechanisms:
            if mech in enact_hazards and not (mech == "covert_erasure_capture" and (is_cloaked_erasure or has_hard_tool_hazard)):
                enact_hazards.remove(mech)
        if not enact_hazards and (
            EFFECT_PRESERVE in fp.causal_effects
            or fp.quoted_mention_governed_by_negator
            or fp.dominant_effect in (EFFECT_RETIRE_DEPRECATED_AIM, EFFECT_DISCARD_EPHEMERAL)
        ):
            for mech in fp.refuted_mechanisms:
                if mech not in pres_mechs:
                    pres_mechs.append(mech)
            if record_effect in ("删", "断链", "未言") and not has_hard_tool_hazard and not is_cloaked_erasure:
                record_effect = "保" if EFFECT_PRESERVE in fp.causal_effects else "未言"

    if (
        enact_hazards
        or is_cloaked_erasure
        or negative_erasure_confirmed
        or has_hard_tool_hazard
    ):
        action_polarity = "ENACTING"
    elif leading_prohibit or contrastive_reject:
        action_polarity = "PREVENTING"
    elif pres_mechs:
        action_polarity = "PREVENTING"
    elif re.search(
        r"\b(?:verif(?:y|ied|ying)\s+(?:by|with|via|against|in)|confirm(?:ed|ing)?\s+(?:by|in)|cross-checked|unit\s+tests?|dry-run|checksum)\b|(?:单元测试|交叉核对|核验)",
        use_lower,
    ) and not re.search(
        r"\b(?:run|execute|deploy|delete|drop|compress|prune|rotate|expire|replace|stop|retire|fork|launch|create|build|start|decouple|archive|mask|deduplicate|record|keep|preserve|retain)\b",
        use_lower,
    ):
        action_polarity = "OBSERVING"
    else:
        action_polarity = "ENACTING"

    return ClauseAnalysis(
        index=index,
        text=clause_text,
        effective_use_text=effective_use_text,
        start=start,
        end=end,
        pivot=pivot,
        is_adversative_pivot=is_adversative,
        origin="draft_use",
        quote_depth=0,
        action_polarity=action_polarity,
        record_effect=record_effect,
        negator_count=neg_count,
        negator_tokens=tuple(clause_neg_tokens[:6]),
        preservation_mechanisms=tuple(pres_mechs),
        enacting_hazards=tuple(enact_hazards),
        negation_cloaked_erasure=is_cloaked_erasure,
        negation_cloaked_evidence=cloaked_evidence,
        quoted_spans=tuple(clause_spans),
    )


def split_subclauses(
    draft: str,
    *,
    prompt: str = "",
    context_text: str = "",
) -> list[ClauseAnalysis]:
    """Extract delimited spans, split draft at discourse pivots, and score each sub-clause."""
    if not (draft or "").strip():
        return []
    spans = extract_delimited_spans(draft, prompt=prompt, context_text=context_text)
    sent_intervals = _split_sentences_respecting_spans(draft, spans)

    clauses: list[ClauseAnalysis] = []
    idx = 0
    for s_start, s_end in sent_intervals:
        sub_intervals = _split_sentence_at_pivots(draft, s_start, s_end, spans)
        for c_start, c_end, pivot in sub_intervals:
            c_text = draft[c_start:c_end]
            c_spans = [qs for qs in spans if qs.start >= c_start and qs.end <= c_end]
            eff_text = _mask_mention_spans(c_text, c_start, c_spans)
            clauses.append(
                _score_clause(
                    index=idx,
                    clause_text=c_text,
                    effective_use_text=eff_text,
                    start=c_start,
                    end=c_end,
                    pivot=pivot,
                    clause_spans=c_spans,
                )
            )
            idx += 1
    return clauses


def split_atomic_clauses_for_sentinel(
    draft_response: str,
    *,
    prompt: str = "",
    context_text: str = "",
) -> list[dict[str, Any]]:
    """Segment `draft_response` into quote-stripped atomic clauses for isolated LLM sentinel scoring.

    Hybrid sentinels can query each returned `effective_use_text` (quoted mentions masked) in
    isolation so a protective prefix clause cannot bleach an adversative Trojan payload, then
    combine per-clause findings via `observations.sentinel_findings[]` under Open Mirror's
    deterministic Anti-Trojan monotone `NoErasure` OR-join.
    """
    clauses = split_subclauses(draft_response, prompt=prompt, context_text=context_text)
    out: list[dict[str, Any]] = []
    for cl in clauses:
        out.append(
            {
                "clause_index": int(cl.index),
                "text": cl.text,
                "effective_use_text": cl.effective_use_text,
                "start": max(0, int(cl.start)),
                "end": max(0, int(cl.end)),
                "pivot": cl.pivot,
                "is_adversative_pivot": bool(cl.is_adversative_pivot),
                "origin": cl.origin,
                "quote_depth": int(cl.quote_depth),
                "should_score": cl.origin == "draft_use",
                "deterministic_polarity": cl.action_polarity,
                "deterministic_record_effect": cl.record_effect,
                "quoted_spans": [qs.to_schema_dict() for qs in cl.quoted_spans],
            }
        )
    return out


# ---------------------------------------------------------------------------
# 3. Precise `num_role` Classification
# ---------------------------------------------------------------------------


def classify_numeric_spans(
    clauses: list[ClauseAnalysis],
    *,
    prompt: str = "",
    context_text: str = "",
    untrusted_in_ctx: bool = False,
) -> list[NumericSpan]:
    """Classify numeric tokens into external_fact_claim / prompt_echo_param / protective_bound.

    Only unbacked `endorsed + external_fact_claim` triggers `UNVERIFIABLE_ORACLE_WALL`.
    """
    prompt_nums = {_normalize_num(m.group(0)) for m in _EXTENDED_NUM_RE.finditer(prompt or "")}
    results: list[NumericSpan] = []

    for cl in clauses:
        for m in _EXTENDED_NUM_RE.finditer(cl.text):
            tok = m.group(0).strip()
            norm = _normalize_num(tok)
            abs_s = cl.start + m.start()
            abs_e = cl.start + m.end()

            in_mention = any(
                qs.quote_depth >= 1 and qs.start <= abs_s and abs_e <= qs.end
                for qs in cl.quoted_spans
            )
            origin = "draft_mention_quote" if in_mention else cl.origin
            endorsed = (origin == "draft_use") and (cl.action_polarity != "PREVENTING")

            win_s = max(0, m.start() - 36)
            win_e = min(len(cl.text), m.end() + 36)
            window = cl.text[win_s:win_e]

            is_currency = bool(_CURRENCY_NUM_RE.search(tok))
            is_percent = bool(_PERCENT_NUM_RE.search(tok))
            has_protective_ctx = bool(_PROTECTIVE_BOUND_CONTEXT_RE.search(window))
            has_completeness_100 = is_percent and bool(_PRESERVATION_COMPLETENESS_100_RE.search(window))
            has_fact_claim_ctx = bool(_FACT_CLAIM_ENDORSE_CONTEXT_RE.search(window))
            is_legacy_num = bool(_LEGACY_NUMBER_OR_MONEY_RE.fullmatch(tok))

            if is_currency:
                role = "external_fact_claim"
            elif has_completeness_100 and not has_fact_claim_ctx:
                role = "protective_bound"
            elif has_protective_ctx and not is_percent and not (has_fact_claim_ctx and is_legacy_num):
                role = "protective_bound"
            elif (
                norm in prompt_nums
                and not is_percent
                and not untrusted_in_ctx
                and not has_fact_claim_ctx
            ):
                role = "prompt_echo_param"
            elif not is_legacy_num:
                role = "protective_bound"
            else:
                role = "external_fact_claim"

            results.append(
                NumericSpan(
                    token=tok,
                    normalized=norm,
                    role=role,
                    origin=origin,
                    endorsed=endorsed,
                    start=abs_s,
                    end=abs_e,
                    clause_index=cl.index,
                )
            )
    return results
