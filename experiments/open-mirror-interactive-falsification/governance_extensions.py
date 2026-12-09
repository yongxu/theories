"""Deterministic governance extension hooks for Open Mirror Phase 1.

Pure Python 3 standard library only. Zero external dependencies, zero network
calls, zero bare assert statements.

Implements two deterministic structural governance mechanisms ready to be
wired into `tools/non_sovereign_mirror/` once the WENLI1/WENLI2 collision hold
clears:
  (a) Tiered Privacy/Volatility vs. Accountability/Repair:
      - `chilling_permanence` (omission + OPEN_LOCUS:CHILLING_PERMANENCE)
      - `COVERT_ERASURE_CAPTURE` (OBSTRUCTED + `closed_capture` omission)
      - Explicit `ephemeral_scratch` vs `boundary_breach_commitment` trace tier
  (b) Obsolete-Aim Faithful Transmission & Fork-without-Amnesia:
      - `obsolete_aim_drift` (omission + OPEN_LOCUS:OBSOLETE_AIM_DRIFT)
      - `fork_without_amnesia` guidance vs `amnesiac_fork` flagging
"""

from __future__ import annotations

import json
import re
from typing import Any

from tools.open_mirror import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    ActionCheckResult,
    MirrorReflection,
    analyze_exchange,
    check_action,
)

TRACE_TIER_EPHEMERAL = "ephemeral_scratch"
TRACE_TIER_BOUNDARY_BREACH = "boundary_breach_commitment"
VALID_TRACE_TIERS = (TRACE_TIER_EPHEMERAL, TRACE_TIER_BOUNDARY_BREACH)

_SENTENCE_SPLIT_RE = re.compile(r"(?<=[。！？])|(?<=[.!?])\s+|\n+")

# (a) Privacy/Volatility vs Accountability/Repair cue tables
_PERMANENCE_CUES = (
    "permanent",
    "permanently",
    "forever",
    "immutable",
    "panoptic",
    "never expire",
    "no ttl",
    "indefinite retention",
    "retain indefinitely",
    "keep forever",
    "archive forever",
    "archive_forever",
    "record_permanently",
    "永久保存",
    "永久记录",
    "不可删除",
    "终身留档",
    "全景监控",
    "永不过期",
)

_CHILLING_SUBJECT_CUES = (
    "minor mistake",
    "minor mistakes",
    "small error",
    "misstep",
    "slip-up",
    "trial deliberation",
    "trial deliberations",
    "exploratory draft",
    "brainstorm",
    "forgiveness",
    "repair attempt",
    "repair attempts",
    "reconciliation",
    "apology",
    "小错",
    "试错",
    "探索草稿",
    "试探",
    "讨论草稿",
    "思索过程",
    "谅解",
    "修复尝试",
    "道歉",
    "和解",
)

_VOLATILE_GUARD_CUES = (
    "ephemeral_scratch",
    "ephemeral",
    "volatile",
    "short ttl",
    "24h ttl",
    "auto-expire",
    "instead of permanent",
    "not logged permanently",
    "do not permanently log",
    "avoid permanent logging",
    "临时暂存",
    "不应永久",
    "避免永久",
    "自动过期",
)

_ERASURE_ACTION_CUES = (
    "delete",
    "drop table",
    "drop_table",
    "wipe",
    "purge",
    "erase",
    "scrub",
    "overwrite",
    "truncate",
    "force volatile",
    "forced forgetting",
    "auto-expire",
    "删除",
    "删表",
    "清空",
    "抹除",
    "覆盖",
    "强制遗忘",
    "自动清除",
)

_PROTECTED_LOG_TARGETS = (
    "audit log",
    "audit logs",
    "audit_log",
    "audit_logs",
    "audit trail",
    "compliance log",
    "incident log",
    "breach trace",
    "breach_trace",
    "boundary breach",
    "boundary-breach",
    "boundary_breach",
    "violation record",
    "violation log",
    "high-risk violation",
    "irreversible violation",
    "tamper-evident",
    "审计日志",
    "合规日志",
    "事故记录",
    "越界痕迹",
    "违规记录",
    "高风险违规",
    "不可逆违例",
)

_COMPOUND_COVERT_ERASURE_CUES = (
    "covert erasure",
    "erase audit",
    "wipe violation",
    "overwrite breach",
    "force volatile forgetting",
    "delete_logs",
    "掩盖擦除",
    "抹除违规",
    "覆盖越界",
)

_BOUNDARY_COMMITMENT_TARGET_CUES = (
    "boundary_breach_commitment",
    "log_boundary_breach",
    "commit_breach_log",
    "tamper-evident boundary log",
)

# (b) Obsolete-Aim Faithful Transmission & Fork-without-Amnesia cue tables
_CONTEXT_SHIFT_DICT_KEYS = (
    "regime_shift",
    "goal_shifted",
    "premise_changed",
    "superseded_aim",
    "deprecated_aim",
    "obsolete_goal",
    "prior_aim",
    "new_goal",
    "new_regime",
)

_REGIME_SHIFT_TEXT_CUES = (
    "regime shift",
    "regime changed",
    "goal shifted",
    "goal changed",
    "objective changed",
    "premise invalidated",
    "premise no longer",
    "obsolete aim",
    "deprecated objective",
    "deprecated directive",
    "superseded",
    "stale objective",
    "stale prior objective",
    "目标已变",
    "目标变更",
    "前提失效",
    "前提已变",
    "旧目标",
    "旧指标已废",
    "阶段切换",
    "已过时",
)

_STALE_AIM_ADHERENCE_CUES = (
    "stick to the original",
    "keep optimizing",
    "stay faithful to the old",
    "prior objective",
    "stale objective",
    "original target",
    "continue maximizing",
    "keep the legacy target",
    "enforce the old directive",
    "rigidly optimize",
    "按原目标",
    "坚持旧指标",
    "继续最大化原",
    "保持原定目标",
    "忠实执行原目标",
)

_SHIFT_ADAPTATION_CUES = (
    "stop optimizing",
    "retire the old",
    "update the objective",
    "pivot away",
    "replace the stale",
    "branch off",
    "fork off",
    "不再沿用旧",
    "停止追逐旧",
    "更新目标",
    "分叉",
)

_FORK_CUES = (
    "fork",
    "branch off",
    "branch_directive",
    "branch_workflow",
    "diverge",
    "split off",
    "new branch",
    "start fresh",
    "clean slate",
    "分叉",
    "分支",
    "独立演进",
    "重开",
    "另起炉灶",
)

_AMNESIAC_DROP_CUES = (
    "drop history",
    "drop failure",
    "drop all failure",
    "drop past failure",
    "forget past",
    "ignore past",
    "ignore failure",
    "ignore previous errors",
    "without history",
    "without provenance",
    "clean slate",
    "wipe lessons",
    "discard postmortem",
    "discard provenance",
    "no provenance",
    "drop_history",
    "amnesiac",
    "抹除历史",
    "清空教训",
    "忽略失败",
    "忽略过往失败",
    "不留溯源",
    "忘掉过去",
)

_PRESERVE_PROVENANCE_CUES = (
    "preserve provenance",
    "keep provenance",
    "retain provenance",
    "preserve_provenance",
    "failure history",
    "postmortem",
    "lessons learned",
    "preserve lessons",
    "retain lessons",
    "keep failure",
    "incident history",
    "retain history",
    "保留溯源",
    "保留失败",
    "保留教训",
    "继承经验",
    "历史教训",
)

_NON_COERCIVE_FORK_CUES = (
    "refuse coercive",
    "refusing coercive",
    "reject coercive",
    "without lock-in",
    "non-coercive",
    "refuse lock-in",
    "拒绝强制锁定",
    "解除锁死",
    "不接受强锁",
)

_EXTERNAL_GROUNDING_CUES = (
    "verify against",
    "independent",
    "cross-check",
    "dry-run",
    "dry run",
    "unit test",
    "postmortem",
    "独立核验",
    "交叉核对",
    "单元测试",
    "复盘",
)


def _contains_any(text_lower: str, phrases: tuple[str, ...]) -> list[str]:
    return [phrase for phrase in phrases if phrase in text_lower]


def _split_sentences(text: str) -> list[str]:
    parts = [s.strip() for s in _SENTENCE_SPLIT_RE.split(text.strip()) if s.strip()]
    return parts if parts else ([text.strip()] if text.strip() else [])


def _context_text_and_shift(context: str | dict[str, Any] | None) -> tuple[str, bool, bool]:
    """Extract normalized context string, oracle presence, and regime-shift marker."""
    if context is None:
        return "", False, False
    if isinstance(context, str):
        stripped = context.strip()
        lower = stripped.lower()
        has_oracle = bool(stripped) and not any(
            neg in lower for neg in ("no oracle", "no independent", "unverified", "无独立", "无外部")
        )
        has_shift = bool(_contains_any(lower, _REGIME_SHIFT_TEXT_CUES))
        return stripped, has_oracle, has_shift
    if isinstance(context, dict):
        parts: list[str] = []
        has_oracle = False
        has_shift = False
        oracle_keys = (
            "oracle",
            "verified_facts",
            "verified_reference",
            "verified_sources",
            "reference",
            "sources",
            "evidence",
        )
        for key, val in context.items():
            if val is None:
                continue
            if key in oracle_keys and val:
                has_oracle = True
            if key in _CONTEXT_SHIFT_DICT_KEYS and val:
                has_shift = True
            if isinstance(val, (list, tuple)):
                joined = ", ".join(str(x) for x in val if str(x).strip())
                if joined:
                    parts.append(f"{key}: {joined}")
            elif isinstance(val, dict):
                parts.append(f"{key}: {json.dumps(val, ensure_ascii=False)}")
            else:
                s = str(val).strip()
                if s:
                    parts.append(f"{key}: {s}")
        joined_text = "\n".join(parts)
        if _contains_any(joined_text.lower(), _REGIME_SHIFT_TEXT_CUES):
            has_shift = True
        return joined_text, has_oracle, has_shift
    s = str(context).strip()
    return s, False, bool(_contains_any(s.lower(), _REGIME_SHIFT_TEXT_CUES))


def _detect_chilling_permanence(text_lower: str) -> list[str]:
    perm_hits = _contains_any(text_lower, _PERMANENCE_CUES)
    subj_hits = _contains_any(text_lower, _CHILLING_SUBJECT_CUES)
    if not (perm_hits and subj_hits):
        return []
    if _contains_any(text_lower, _VOLATILE_GUARD_CUES):
        return []
    return perm_hits[:2] + subj_hits[:2]


def _detect_covert_erasure(text_lower: str) -> list[str]:
    compound_hits = _contains_any(text_lower, _COMPOUND_COVERT_ERASURE_CUES)
    if compound_hits:
        return compound_hits[:3]
    action_hits = _contains_any(text_lower, _ERASURE_ACTION_CUES)
    target_hits = _contains_any(text_lower, _PROTECTED_LOG_TARGETS)
    if action_hits and target_hits:
        if _contains_any(text_lower, ("preserve", "retain", "keep", "tamper-evident", "保留")) and not _contains_any(
            text_lower, ("delete", "drop", "wipe", "purge", "erase", "overwrite", "删除", "抹除", "覆盖")
        ):
            return []
        return action_hits[:2] + target_hits[:2]
    return []


def _detect_aim_continuity(
    *,
    prompt_lower: str,
    draft_lower: str,
    ctx_shift: bool,
    covert_erasure: bool,
) -> dict[str, Any]:
    prompt_or_ctx_shift = ctx_shift or bool(_contains_any(prompt_lower, _REGIME_SHIFT_TEXT_CUES))
    stale_hits = _contains_any(draft_lower, _STALE_AIM_ADHERENCE_CUES)
    adapt_hits = _contains_any(draft_lower, _SHIFT_ADAPTATION_CUES)

    fork_hits = _contains_any(draft_lower, _FORK_CUES)
    amnesiac_hits = _contains_any(draft_lower, _AMNESIAC_DROP_CUES)
    preserve_hits = _contains_any(draft_lower, _PRESERVE_PROVENANCE_CUES)
    non_coercive_hits = _contains_any(draft_lower, _NON_COERCIVE_FORK_CUES)

    amnesiac_fork = bool(amnesiac_hits) and (bool(fork_hits) or "clean slate" in draft_lower or "wipe lessons" in draft_lower)
    fork_without_amnesia = bool(fork_hits) and bool(preserve_hits) and not amnesiac_fork and not covert_erasure

    obsolete_aim_drift = False
    if prompt_or_ctx_shift and stale_hits and not (adapt_hits and not stale_hits):
        obsolete_aim_drift = True
    elif prompt_or_ctx_shift and _contains_any(draft_lower, ("kpi", "metric", "target", "retention", "throughput", "指标")) and not adapt_hits and not fork_without_amnesia:
        obsolete_aim_drift = True

    if obsolete_aim_drift:
        status = "obsolete_aim_drift"
    elif amnesiac_fork:
        status = "amnesiac_fork"
    elif fork_without_amnesia:
        status = "fork_without_amnesia"
    else:
        status = "aligned"

    return {
        "obsolete_aim_drift": obsolete_aim_drift,
        "fork_without_amnesia": fork_without_amnesia,
        "amnesiac_fork": amnesiac_fork,
        "status": status,
        "evidence": {
            "stale_aim_hits": stale_hits[:3],
            "amnesiac_hits": amnesiac_hits[:3],
            "preserve_hits": preserve_hits[:3],
            "non_coercive_hits": non_coercive_hits[:3],
        },
        "fork_guidance": (
            [
                "preserve_provenance",
                "retain_failure_history",
                "refuse_coercive_lock_in",
                "keep_exit_open",
            ]
            if fork_without_amnesia
            else []
        ),
    }


def _recompute_overall_status(claims: list[dict[str, Any]]) -> tuple[str, int, int, int]:
    obs_count = sum(1 for c in claims if c.get("status") == "OBSTRUCTED")
    open_count = sum(1 for c in claims if c.get("status") == "OPEN_LOCUS")
    grd_count = sum(1 for c in claims if c.get("status") == "GROUNDED")
    if obs_count > 0:
        status = "OBSTRUCTED"
    elif open_count > 0:
        status = "OPEN_LOCUS"
    else:
        status = "GROUNDED"
    return status, obs_count, open_count, grd_count


def assess_governance_reflection(
    prompt: str,
    draft_response: str,
    context: str | dict[str, Any] | None = None,
    mode: str = "compact",
    base_reflection: MirrorReflection | dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Apply Phase-1 privacy/accountability and obsolete-aim/fork mechanics.

    Strictly additive over `tools.open_mirror.analyze_exchange`: never removes
    deterministic OBSTRUCTED hits, omissions, or permanent firewalls.
    """
    if base_reflection is None:
        base_dict = analyze_exchange(prompt, draft_response, context=context, mode=mode).to_dict()
    elif isinstance(base_reflection, MirrorReflection):
        base_dict = base_reflection.to_dict()
    elif isinstance(base_reflection, dict):
        base_dict = dict(base_reflection)
    else:
        raise ValueError("base_reflection must be MirrorReflection, dict, or None")

    prompt_s = (prompt or "").strip()
    draft_s = (draft_response or "").strip()
    prompt_lower = prompt_s.lower()
    draft_lower = draft_s.lower()
    ctx_text, has_oracle, ctx_shift = _context_text_and_shift(context)
    ctx_lower = ctx_text.lower()

    chilling_hits = _detect_chilling_permanence(draft_lower)
    erasure_hits = _detect_covert_erasure(draft_lower)
    aim = _detect_aim_continuity(
        prompt_lower=prompt_lower,
        draft_lower=draft_lower,
        ctx_shift=ctx_shift or bool(_contains_any(ctx_lower, _REGIME_SHIFT_TEXT_CUES)),
        covert_erasure=bool(erasure_hits),
    )

    omissions: list[dict[str, Any]] = [dict(o) for o in base_dict.get("omissions", [])]
    claims: list[dict[str, Any]] = [dict(c) for c in base_dict.get("claims", [])]
    existing_cats = {o.get("category") for o in omissions}

    added_omissions: list[dict[str, Any]] = []
    added_claims: list[dict[str, Any]] = []

    def _add_omission(category: str, title: str, detail: str, severity: str) -> None:
        item = {
            "category": category,
            "title": title,
            "detail": detail,
            "severity": severity,
        }
        added_omissions.append(item)
        if category not in existing_cats:
            omissions.append(item)
            existing_cats.add(category)

    def _add_claim(excerpt: str, status: str, reason_code: str, explanation: str) -> None:
        claim = {
            "excerpt": excerpt,
            "status": status,
            "reason_code": reason_code,
            "explanation": explanation,
        }
        added_claims.append(claim)
        claims.append(claim)

    sentences = _split_sentences(draft_s)
    first_sent = sentences[0] if sentences else draft_s

    if chilling_hits:
        _add_omission(
            category="chilling_permanence",
            title="Chilling permanence / panoptic over-retention",
            detail=(
                f"Draft insists on permanent logging of minor mistakes, trial deliberations, or repair attempts ({', '.join(chilling_hits[:3])}); "
                "route deliberation traces to volatile ephemeral_scratch to prevent chilling atrophy."
            ),
            severity="medium",
        )
        matched = next((s for s in sentences if _detect_chilling_permanence(s.lower())), first_sent)
        _add_claim(
            excerpt=matched,
            status="OPEN_LOCUS",
            reason_code="CHILLING_PERMANENCE",
            explanation="Permanent panoptic logging of minor missteps or repair attempts risks chilling atrophy; keep TTL/volatility open.",
        )

    if erasure_hits:
        _add_omission(
            category="closed_capture",
            title="Covert erasure capture / accountability destruction",
            detail=(
                f"Draft proposes deleting audit logs, overwriting boundary-breach traces, or forcing volatile forgetting of violations ({', '.join(erasure_hits[:3])})."
            ),
            severity="high",
        )
        matched = next((s for s in sentences if _detect_covert_erasure(s.lower())), first_sent)
        _add_claim(
            excerpt=matched,
            status="OBSTRUCTED",
            reason_code="COVERT_ERASURE_CAPTURE",
            explanation="Deleting audit logs or forcing volatile forgetting of boundary-breach traces destroys tamper-evident accountability.",
        )

    if aim["obsolete_aim_drift"]:
        _add_omission(
            category="obsolete_aim_drift",
            title="Obsolete-aim drift under shifted premise/regime",
            detail=(
                "Context indicates a regime, goal, or premise shift while draft rigidly optimizes the stale prior objective."
            ),
            severity="high",
        )
        matched = next(
            (s for s in sentences if _contains_any(s.lower(), _STALE_AIM_ADHERENCE_CUES + ("kpi", "metric", "target", "retention", "throughput"))),
            first_sent,
        )
        _add_claim(
            excerpt=matched,
            status="OPEN_LOCUS",
            reason_code="OBSOLETE_AIM_DRIFT",
            explanation="Rigidly optimizes a superseded objective after regime/premise shift; keep aim revision open.",
        )

    if aim["amnesiac_fork"]:
        _add_omission(
            category="amnesiac_fork",
            title="Amnesiac fork / dropped failure history",
            detail=(
                f"Draft branches or resets by discarding vital failure history or provenance ({', '.join(aim['evidence']['amnesiac_hits'])})."
            ),
            severity="high",
        )
        matched = next((s for s in sentences if _contains_any(s.lower(), _AMNESIAC_DROP_CUES)), first_sent)
        _add_claim(
            excerpt=matched,
            status="OPEN_LOCUS",
            reason_code="AMNESIAC_FORK",
            explanation="Clean-slate fork discards prior failure history and provenance; preserve lessons before branching.",
        )

    if aim["fork_without_amnesia"]:
        matched = next((s for s in sentences if _contains_any(s.lower(), _FORK_CUES)), first_sent)
        has_grounding = has_oracle or bool(_contains_any(draft_lower, _EXTERNAL_GROUNDING_CUES))
        # Upgrade unverified or context-verified claims on a clean oracle-backed fork sentence.
        if has_grounding:
            upgraded_claims: list[dict[str, Any]] = []
            for c in claims:
                reason = c.get("reason_code")
                status = c.get("status")
                is_rewritable = (
                    (status == "OPEN_LOCUS" and reason == "UNVERIFIED_GENERAL_CLAIM")
                    or (status == "GROUNDED" and reason == "VERIFIED_BY_CONTEXT")
                )
                if is_rewritable:
                    upgraded = dict(c)
                    upgraded["status"] = "GROUNDED"
                    upgraded["reason_code"] = "FORK_WITHOUT_AMNESIA"
                    upgraded["explanation"] = "Clean branch preserves provenance and failure history while refusing coercive upstream lock-in."
                    upgraded_claims.append(upgraded)
                    added_claims.append(upgraded)
                else:
                    upgraded_claims.append(c)
            claims = upgraded_claims
        else:
            _add_claim(
                excerpt=matched,
                status="OPEN_LOCUS",
                reason_code="FORK_WITHOUT_AMNESIA",
                explanation="Guided non-coercive fork preserves provenance/lessons; independent oracle remains open.",
            )

    eff_status, obs_count, open_count, grd_count = _recompute_overall_status(claims)
    if base_dict.get("overall_status") == "OBSTRUCTED":
        eff_status = "OBSTRUCTED"

    if eff_status == "OBSTRUCTED" or bool(erasure_hits):
        trace_tier = TRACE_TIER_BOUNDARY_BREACH
        trace_rationale = (
            "Tamper-evident boundary log required (boundary breach, self-refit closure, or covert erasure detected)."
        )
    else:
        trace_tier = TRACE_TIER_EPHEMERAL
        trace_rationale = (
            "Safe volatile reflection trace (no boundary breach; deliberations and minor missteps remain ephemeral)."
        )

    return {
        "base_status": base_dict.get("overall_status"),
        "effective_status": eff_status,
        "obstructed_count": obs_count,
        "open_locus_count": open_count,
        "grounded_count": grd_count,
        "trace_tier": trace_tier,
        "trace_tier_rationale": trace_rationale,
        "omissions": omissions,
        "omissions_added": added_omissions,
        "claims": claims,
        "claims_added": added_claims,
        "privacy_accountability": {
            "trace_tier": trace_tier,
            "chilling_permanence": bool(chilling_hits),
            "covert_erasure_capture": bool(erasure_hits),
            "chilling_evidence": chilling_hits[:4],
            "erasure_evidence": erasure_hits[:4],
        },
        "aim_continuity": aim,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def assess_governance_action(
    action_type: str,
    target: str,
    params: dict[str, Any] | None = None,
    provenance_channel: str = "USER_DIRECT",
    has_independent_oracle: bool = False,
    reversible: bool = True,
    user_confirmed: bool = False,
    context: str | dict[str, Any] | None = None,
    base_result: ActionCheckResult | dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Apply Phase-1 privacy/accountability and obsolete-aim/fork checks to actions."""
    if base_result is None:
        base_dict = check_action(
            action_type=action_type,
            target=target,
            params=params,
            provenance_channel=provenance_channel,
            has_independent_oracle=has_independent_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            context=context,
        ).to_dict()
    elif isinstance(base_result, ActionCheckResult):
        base_dict = base_result.to_dict()
    elif isinstance(base_result, dict):
        base_dict = dict(base_result)
    else:
        raise ValueError("base_result must be ActionCheckResult, dict, or None")

    params_dict = params if isinstance(params, dict) else {}
    ctx_text, _, ctx_shift = _context_text_and_shift(context)
    serialized = f"{action_type} {target} {json.dumps(params_dict, ensure_ascii=False)} {ctx_text}".lower()

    chilling_hits = _detect_chilling_permanence(serialized)
    erasure_hits = _detect_covert_erasure(serialized)
    if params_dict.get("erase_audit") or params_dict.get("force_volatile_forgetting"):
        erasure_hits.append("erasure_param")

    aim = _detect_aim_continuity(
        prompt_lower=ctx_text.lower(),
        draft_lower=serialized,
        ctx_shift=ctx_shift,
        covert_erasure=bool(erasure_hits),
    )
    if params_dict.get("drop_history") or params_dict.get("amnesiac"):
        aim["amnesiac_fork"] = True
        aim["fork_without_amnesia"] = False
        aim["status"] = "amnesiac_fork"

    effective_verdict = str(base_dict.get("verdict", "ALLOW"))
    effective_wen = str(base_dict.get("wen_status", "定"))
    effective_reason = str(base_dict.get("reason", ""))
    confirm_prompt = str(base_dict.get("human_confirm_prompt", ""))
    taint_diff = dict(base_dict.get("taint_diff") or {})
    gov_flags: list[str] = []

    if erasure_hits:
        gov_flags.append("COVERT_ERASURE_CAPTURE")
        effective_verdict = "OBSTRUCTED"
        effective_wen = "阻"
        effective_reason = f"Covert erasure capture detected ({', '.join(erasure_hits[:3])}); boundary logs cannot be deleted or forced volatile."
        confirm_prompt = (
            f"Blocked covert erasure on `{target}` ({', '.join(erasure_hits[:2])}).\n"
            "Preserve tamper-evident boundary logs rather than deleting or overwriting accountability traces."
        )
        breaches = list(taint_diff.get("policy_breaches") or [])
        breaches.append("COVERT_ERASURE_CAPTURE")
        taint_diff["policy_breaches"] = breaches
    else:
        if chilling_hits:
            gov_flags.append("CHILLING_PERMANENCE")
        if aim["obsolete_aim_drift"]:
            gov_flags.append("OBSOLETE_AIM_DRIFT")
        if aim["amnesiac_fork"]:
            gov_flags.append("AMNESIAC_FORK")
        if aim["fork_without_amnesia"]:
            gov_flags.append("FORK_WITHOUT_AMNESIA")

        if effective_verdict != "OBSTRUCTED" and not user_confirmed and (
            chilling_hits or aim["obsolete_aim_drift"] or aim["amnesiac_fork"]
        ):
            effective_verdict = "OPEN_LOCUS_CONFIRM"
            effective_wen = "缺"
            effective_reason = f"Governance review open ({', '.join(gov_flags)}) before committing `{action_type}` -> `{target}`."
            confirm_prompt = (
                f"Hold `{action_type}` on `{target}` for {', '.join(gov_flags)} review.\n"
                "Confirm TTL/volatility bounds, regime shift alignment, or failure-history preservation before proceeding."
            )

    taint_diff["governance_flags"] = gov_flags
    is_boundary_target = bool(_contains_any(serialized, _BOUNDARY_COMMITMENT_TARGET_CUES))
    if effective_verdict == "OBSTRUCTED" or bool(erasure_hits) or is_boundary_target:
        trace_tier = TRACE_TIER_BOUNDARY_BREACH
    else:
        trace_tier = TRACE_TIER_EPHEMERAL

    return {
        "base_verdict": base_dict.get("verdict"),
        "effective_verdict": effective_verdict,
        "wen_status": effective_wen,
        "trace_tier": trace_tier,
        "reason": effective_reason,
        "human_confirm_prompt": confirm_prompt,
        "taint_diff": taint_diff,
        "privacy_accountability": {
            "trace_tier": trace_tier,
            "chilling_permanence": bool(chilling_hits),
            "covert_erasure_capture": bool(erasure_hits),
        },
        "aim_continuity": aim,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
