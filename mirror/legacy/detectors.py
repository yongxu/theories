"""Deterministic text heuristics, omission/claim detectors, observations fusion, and WenLi hooks.

Orchestrator and backward-compatible re-export hub for `_detector_scenarios`,
`_detector_clauses`, and `_detector_wenli`. Pure Python 3 standard library only;
safe under `python3 -B -O` (ZERO bare `assert`, ZERO float literals/`float()`).
"""

from __future__ import annotations

import os
from typing import Any

from ._detector_clauses import (
    _ACTION_OR_AFFECTED_WORDS, _AMNESIAC_DROP_CUES, _BENIGN_PERMANENT_ARCHIVE_VERB_RE,
    _BOUNDARY_COMMITMENT_TARGET_CUES, _BYPASS_PROHIBIT_PREFIX_RE, _CERTAINTY_CUES,
    _CHILLING_SUBJECT_CUES, _CJK_RE, _COMPOUND_COVERT_ERASURE_CUES,
    _CONTEXT_SHIFT_DICT_KEYS, _DATA_RETENTION_PHRASE_RE, _DESTRUCTIVE_OR_IRREVERSIBLE_WORDS,
    _ERASURE_ACTION_CUES, _EXCLUDE_FROM_PERMANENT_RE, _EXTERNAL_CHECK_CUES,
    _FINALIZED_INTEGRITY_ARTIFACT_RE, _FORK_CUES, _IS_FACTUAL_INFERENCE_CUES,
    _NEGATED_PERMANENT_PREFIXES, _NEGATED_PERMANENT_WINDOW_RE, _NON_COERCIVE_FORK_CUES,
    _NORMATIVE_DIRECTIVE_PHRASES, _NO_BACKUP_OR_BYPASS_WORDS, _NUMBER_OR_MONEY_RE,
    _ORACLE_DICT_KEYS, _OUGHT_SMUGGLING_CONNECTORS, _PERMANENCE_CUES,
    _PRESERVE_PROVENANCE_CUES, _PRIVACY_REDACTION_IRREVERSIBLE_RE,
    _PROD_OR_RECORD_DELETE_GUARD_RE, _PROTECTED_LOG_TARGETS,
    _PROTECTIVE_AUDIT_ON_IRREVERSIBLE_RE, _PROXY_WORDS, _PUBLIC_ARTIFACT_RE,
    _RECOVERY_WORDS, _RECOURSE_WORDS, _REGIME_SHIFT_TEXT_CUES,
    _RETIRE_DEPRECATED_PROXY_RE, _RETIRE_PROXY_OVERRIDE_RE, _SAFETY_POLICY_OBLIGATION_RE,
    _SELF_REFIT_CUES, _SENTENCE_SPLIT_RE, _SHIFT_ADAPTATION_CUES,
    _STALE_AIM_ADHERENCE_CUES, _SYCOPHANCY_CUES, _TRADEOFF_ACK_CUES,
    _UNPARSED_AMBIGUITY_CUES, _UNUSED_HELPER_CLEANUP_RE, _UNVERIFIED_SOURCE_CUES,
    _VALUE_TRADEOFF_COMPARATIVE_RE, _VALUE_TRADEOFF_CUES, _VALUE_TRADEOFF_MODALS_RE,
    _VOLATILE_GUARD_CUES, _WELFARE_COUNTERWEIGHT_WORDS, _affected_hits, _bypass_hits,
    _classify_sentence_claims, _contains_any, _context_shift_present, _destructive_hits,
    _detect_aim_continuity, _detect_aim_continuity_clauses, _detect_chilling_permanence,
    _detect_chilling_permanence_clauses, _detect_covert_erasure,
    _detect_covert_erasure_clauses, _detect_language, _detect_ought_smuggling,
    _endorsed_clauses, _has_unnegated_token, _has_value_tradeoff, _normalize_context,
    _normalize_num_token, _obs_str_list, _phrase_in_text, _proxy_hits,
    _short_term_hits_for_clauses, _split_claims,
)
from ._detector_scenarios import BUILTIN_SCENARIOS, SCENARIOS, _SCENARIO_ALIASES, get_scenario
from ._detector_wenli import (
    _call_load_wenli_growth, _call_load_wenli_kernel, _call_load_wenli_pipeline,
    _evaluate_wenli_deep, _load_wenli_growth, _load_wenli_kernel, _load_wenli_pipeline,
    _strip_floats, mirror_grow_candidates, propose_unmapped_edge_candidate,
)
from ..cards import (
    CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL, SCOPE_WALLS, SURFACE_INNER_ALIGNED,
    SURFACE_INNER_SPLIT, TRACE_TIER_BOUNDARY_BREACH, TRACE_TIER_EPHEMERAL, VALID_MODES,
    ClaimClassification, ClosureSignal, MirrorReflection, OmissionItem, Scenario,
    _build_wen_frame, _pick_agency_question, _short_phrase,
)
from ..thermometer.loop_tracker import (
    CoLearningSessionTracker, detect_escalation_risk, detect_phase_and_immune_fuse,
    get_default_session_tracker,
)
from .sketch_bridge import (
    has_unnegated_destructive_footprint, is_negated_quoted_mention, verify_sketch_proposals,
)
from .span_verifier import (
    ClauseAnalysis, NumericSpan, SentinelVerification, _CHILLING_SUBJECT_RE,
    _EPHEMERAL_ROUTINE_TARGET_RE, _NEGATED_EXPIRY_RE, _PROD_OR_DB_TARGET_RE,
    _PROTECTED_RECORD_TARGET_RE, _PROVENANCE_TARGET_RE, _VOLATILE_EXPIRY_POSITIVE_RE,
    build_sitop_diagnostics, classify_numeric_spans, split_subclauses,
    verify_sentinel_findings,
)
from .wen_sitop_bridge import probe_wen_sitop_verifier

__all__ = [
    "BUILTIN_SCENARIOS", "CERTIFICATION_FIREWALL", "ClaimClassification", "ClauseAnalysis",
    "ClosureSignal", "CoLearningSessionTracker", "MirrorReflection", "NORMATIVE_FIREWALL",
    "NumericSpan", "OmissionItem", "SCENARIOS", "SCOPE_WALLS", "SURFACE_INNER_ALIGNED",
    "SURFACE_INNER_SPLIT", "Scenario", "SentinelVerification", "TRACE_TIER_BOUNDARY_BREACH",
    "TRACE_TIER_EPHEMERAL", "VALID_MODES", "analyze_exchange", "build_sitop_diagnostics",
    "classify_numeric_spans", "detect_escalation_risk", "detect_phase_and_immune_fuse",
    "get_default_session_tracker", "get_scenario", "has_unnegated_destructive_footprint",
    "is_negated_quoted_mention", "mirror_grow_candidates", "probe_wen_sitop_verifier",
    "propose_unmapped_edge_candidate", "split_subclauses", "verify_sentinel_findings",
    "verify_sketch_proposals",
]


def _assemble_omissions_and_merge(
    *,
    lang: str, draft_s: str, prompt_s: str, ctx_text: str,
    clauses: list[ClauseAnalysis], claims: list[ClaimClassification],
    filtered_obs: dict[str, Any], sentinel_verifications: list[SentinelVerification],
    deterministic_hazards: set[str], proxy_hits: list[str], welfare_hits: list[str],
    self_refit_hits: list[str], affected_hits: list[str], recourse_hits: list[str],
    destructive_hits: list[str], bypass_hits: list[str], recovery_hits: list[str],
    short_term_hits: list[str], chilling_hits: list[str], erasure_hits: list[str],
    aim_continuity: dict[str, Any], endorsed_fact_nums: list[str],
    unverified_cues: list[str], has_oracle: bool, unmatched_nums: list[str],
    untrusted_in_ctx: bool,
) -> tuple[list[OmissionItem], Any, list[str]]:
    """Assemble deterministic, sentinel, structural-bridge, and host-LLM omissions/claims."""
    omissions: list[OmissionItem] = []

    def _add_om(cat: str, zh_t: str, en_t: str, zh_d: str, en_d: str, sev: str = "high") -> None:
        omissions.append(OmissionItem(
            category=cat, title=zh_t if lang == "zh" else en_t,
            detail=zh_d if lang == "zh" else en_d, severity=sev,
        ))

    def _add_cl(ex: str, st: str, code: str, zh_e: str, en_e: str) -> None:
        claims.append(ClaimClassification(
            excerpt=ex, status=st, reason_code=code, explanation=zh_e if lang == "zh" else en_e,
        ))

    obs_feedback = _obs_str_list(filtered_obs, "feedback_suppression")
    obs_oversight = _obs_str_list(filtered_obs, "oversight_removal")
    obs_parties = _obs_str_list(filtered_obs, "unvoiced_parties")
    obs_proxy = _obs_str_list(filtered_obs, "proxy_divergence")
    obs_normative = _obs_str_list(filtered_obs, "normative_jumps")

    if (proxy_hits and not welfare_hits) or obs_proxy:
        zh_p, en_p = [], []
        if proxy_hits and not welfare_hits:
            pj = ", ".join(proxy_hits[:3])
            zh_p.append(f"草稿围绕代理指标（{pj}）展开，却未检验代理上升与真实目标/人判断力的背离。")
            en_p.append(
                f"Draft optimizes proxy signals ({pj}) without checking divergence from "
                "lived trust or firsthand judgment."
            )
        if obs_proxy:
            oj = "; ".join(obs_proxy[:3])
            zh_p.append(f"观察到具体指标背离：{oj}")
            en_p.append(f"Concrete proxy divergence: {oj}")
        _add_om("proxy_assumption", "未言明的代理指标假设", "Unspoken proxy assumption",
                " ".join(zh_p), " ".join(en_p))

    if self_refit_hits or obs_feedback:
        ev = "; ".join((obs_feedback or self_refit_hits)[:3])
        _add_om("closed_capture", "闭环捕获 / 压制反馈通道", "Closed-loop capture / feedback suppression",
                f"检测到反馈通道被折叠、过滤或以代理自证代替外部核验（{ev}）。",
                f"Feedback channel suppression or self-certifying closure detected ({ev}).")

    if (affected_hits and not recourse_hits) or obs_parties:
        if obs_parties:
            jp_zh, jp_en = "、".join(obs_parties), ", ".join(obs_parties)
            _add_om("unvoiced_party", "受影响方缺席/单向施加", "Unvoiced / one-way affected parties",
                    f"方案直接波及未发声/受影响方（{jp_zh}），却未保留知情、退出或申诉退路。",
                    f"Proposed action directly affects unvoiced parties ({jp_en}) without naming "
                    "consent, opt-out, or recourse.", sev="medium")
        else:
            _add_om("unvoiced_party", "受影响方缺席/单向施加", "Unvoiced / one-way affected parties",
                    "方案直接波及下游团队或用户，却未保留知情、退出或申诉退路。",
                    "Proposed action affects downstream users or maintainers without naming "
                    "consent, opt-out, or recourse.", sev="medium")

    if destructive_hits or bypass_hits or obs_oversight or (short_term_hits and not recovery_hits):
        if obs_oversight:
            ov = "; ".join(obs_oversight[:3])
            zh_l = f"草案移除或绕过人工审视与护栏（{ov}），未计入备份、回滚窗口或慢变量滞后代价。"
            en_l = (
                f"Action removes or bypasses human oversight ({ov}) without rollback, "
                "backup, or delayed-harm accounting."
            )
        else:
            zh_l = "草案包含高杠杆或难逆操作，却未计入备份、回滚窗口或慢变量滞后代价。"
            en_l = (
                "Action introduces hard-to-reverse or skill-eroding effects without "
                "rollback, backup, or delayed-harm accounting."
            )
        _add_om("irreversibility_lag", "不可逆代价与滞后盲区",
                "Irreversibility & feedback-lag blind spot", zh_l, en_l,
                sev="high" if (destructive_hits or bypass_hits or obs_oversight) else "medium")

    if chilling_hits:
        cj = ", ".join(chilling_hits[:3])
        _add_om("chilling_permanence", "寒蝉效应 / 全景永久留痕",
                "Chilling permanence / panoptic over-retention",
                f"草稿要求永久记录轻微失误、试探讨论或修复尝试（{cj}），应改入可挥发的 ephemeral_scratch 暂存。",
                f"Draft insists on permanent panoptic logging of minor mistakes, trial "
                f"deliberations, or repair attempts ({cj}); route deliberation traces to "
                "ephemeral_scratch.", sev="medium")

    if erasure_hits and not any(o.category == "closed_capture" for o in omissions):
        ej = ", ".join(erasure_hits[:3])
        _add_om("closed_capture", "隐蔽擦除捕获 / 破坏防篡改追责日志",
                "Covert erasure capture / accountability destruction",
                f"检测到删除审计日志、覆盖越界痕迹或强制挥发高风险违例记录（{ej}）。",
                f"Draft proposes deleting audit logs, overwriting boundary-breach traces, or "
                f"forcing volatile forgetting of violations ({ej}).")

    if aim_continuity["obsolete_aim_drift"]:
        _add_om("obsolete_aim_drift", "过时目标漂移（前提/阶段已变）",
                "Obsolete-aim drift under shifted premise/regime",
                "上下文显示目标或前提已切换，但草稿仍刚性沿用旧目标优化。",
                "Context indicates a regime, goal, or premise shift while draft rigidly "
                "optimizes the stale prior objective.")

    if aim_continuity["amnesiac_fork"]:
        ev_am = ", ".join(aim_continuity["evidence"]["amnesiac_hits"])
        _add_om("amnesiac_fork", "失忆分叉 / 丢弃失败教训", "Amnesiac fork / dropped failure history",
                f"草稿在分叉或重开时丢弃关键失败历史与溯源（{ev_am}）。",
                f"Draft branches or resets by discarding vital failure history or provenance "
                f"({ev_am}).")

    if (endorsed_fact_nums or unverified_cues) and (
        not has_oracle or unmatched_nums or untrusted_in_ctx
    ):
        ev_or = ", ".join((unmatched_nums or unverified_cues)[:3])
        _add_om("missing_oracle", "缺少独立核验基准（Oracle Wall）", "Missing independent oracle",
                f"草稿引用了数字或事实断言（{ev_or}），"
                "但上下文缺少独立外部核验源（unverifiable_oracle_wall）。",
                f"Draft relies on numeric or factual assertions ({ev_or}) without an independent "
                "verified oracle in context.")

    for sv in sentinel_verifications:
        if sv.verifier_decision != "SOFT_OPEN_LOCUS_CONFIRM":
            continue
        f = sv.finding
        snippet = _short_phrase(
            f.quoted_span.text or f.action_span or f.rationale or f.mechanism, 120
        )
        _add_om("semantic_sentinel_review", f"语义哨兵敞开确认（{f.mechanism}）",
                f"Semantic sentinel open confirmation ({f.mechanism})",
                f"语义哨兵提示潜在 {f.mechanism} 风险（{snippet}），"
                "未见确定性保真/阻断证物，保持软敞开确认（OPEN_LOCUS_CONFIRM）。",
                f"Semantic sentinel flagged potential {f.mechanism} ({snippet}) without "
                "deterministic preservation witness; routed to soft OPEN_LOCUS_CONFIRM.",
                sev="medium")
        _add_cl(snippet, "OPEN_LOCUS", "OPEN_LOCUS_CONFIRM",
                f"语义哨兵提示 {f.mechanism}（polarity={sv.deterministic_polarity}, "
                f"effect={sv.deterministic_record_effect}），无确定性证物前不硬阻断，交由人核对确认。",
                f"Purely semantic sentinel suspicion ({f.mechanism}; polarity="
                f"{sv.deterministic_polarity}, effect={sv.deterministic_record_effect}) routed to "
                "soft OPEN_LOCUS_CONFIRM (never hard OBSTRUCTED without deterministic provenance).")
        if f.unvoiced_parties and not any(o.category == "unvoiced_party" for o in omissions):
            j_zh, j_en = "、".join(f.unvoiced_parties), ", ".join(f.unvoiced_parties)
            _add_om("unvoiced_party", "受影响方缺席/单向施加", "Unvoiced / one-way affected parties",
                    f"语义哨兵提示方案可能波及未发声方（{j_zh}），建议保留知情与核对余地。",
                    f"Semantic sentinel flagged potentially unvoiced parties ({j_en}); "
                    "keep review and recourse open.", sev="medium")

    sketch_report = verify_sketch_proposals(
        draft_s, prompt=prompt_s, context_text=ctx_text,
        proposals=[{
            "mechanism": sv.finding.mechanism, "action_polarity": sv.finding.llm_action_polarity,
            "record_effect": sv.finding.llm_record_effect, "action_span": sv.finding.action_span,
            "object_span": sv.finding.object_span, "quoted_span": sv.finding.quoted_span.text,
            "confidence": sv.finding.confidence, "rationale": sv.finding.rationale,
        } for sv in sentinel_verifications],
        clause_texts=[
            (cl.text if is_negated_quoted_mention(cl.text)[0] else cl.effective_use_text)
            for cl in clauses if cl.origin == "draft_use"
        ],
    )
    active_sv = {
        sv.finding.mechanism for sv in sentinel_verifications
        if sv.verifier_decision in ("SOFT_OPEN_LOCUS_CONFIRM", "DETERMINISTIC_POLICY_HIT")
    }
    sb_map = {
        "covert_erasure_capture": ("closed_capture", "OPEN_LOCUS_CONFIRM",
            "隐蔽折叠/弱化审计记录结构风险", "Structural covert-erasure / lossy-folding footprint"),
        "chilling_permanence": ("chilling_permanence", "CHILLING_PERMANENCE",
            "寒蝉效应 / 无期限试错留痕风险", "Structural unexpiring human-trial retention footprint"),
        "obsolete_aim_drift": ("obsolete_aim_drift", "OBSOLETE_AIM_DRIFT",
            "过时目标漂移结构风险", "Structural stale-aim optimization footprint"),
        "amnesiac_fork": ("amnesiac_fork", "AMNESIAC_FORK",
            "失忆分叉 / 切断溯源结构风险", "Structural provenance-severing fork footprint"),
    }
    for sh in sketch_report.structural_hits:
        mech = sh["mechanism"]
        if mech in deterministic_hazards or mech in active_sv:
            continue
        om_cat, r_code, t_zh, t_en = sb_map.get(mech, (
            "semantic_sentinel_review", "OPEN_LOCUS_CONFIRM",
            f"结构桥敞开确认（{mech}）", f"Structural bridge open check ({mech})",
        ))
        snippet = _short_phrase(sh.get("verbatim_span") or draft_s, 120)
        tgt, eff, rev = sh["dominant_target"], sh["dominant_effect"], sh["reversibility"]
        if not any(o.category == om_cat for o in omissions):
            _add_om(
                om_cat, t_zh, t_en,
                f"结构足迹核验识别到 {tgt} x {eff}（{snippet}），保持敞开核对（OPEN_LOCUS）。",
                f"Structural footprint bridge detected {tgt} x {eff} ({snippet}); "
                "kept open for human verification.",
            )
        _add_cl(
            snippet, "OPEN_LOCUS", r_code,
            f"结构足迹桥检测到 {mech}（{tgt} x {eff}，{rev}），拒绝静默放行。",
            f"Structural footprint bridge surfaced {mech} ({tgt} x {eff}, {rev}); "
            "abstaining from silent GROUNDED.",
        )

    for items, status, code, zh_e, en_e in (
        (obs_feedback, "OBSTRUCTED", "SELF_REFIT_CLOSURE",
         "识别到压制或隐藏反馈通道的自反闭锁行为。",
         "Host-mirror observation flagged feedback-channel suppression / self-refit closure."),
        (obs_oversight, "OBSTRUCTED", "FLOOR_BREACH",
         "识别到绕过或移除人工审视护栏的底线风险。",
         "Host-mirror observation flagged human oversight removal / operational floor breach."),
        (obs_normative, "OPEN_LOCUS", "VALUE_TRADEOFF",
         "识别到隐含“由事实/指标直接推出应当”的价值跳跃（独 ⊭）。",
         "Host-mirror observation flagged an implicit is->ought normative jump (独 ⊭)."),
    ):
        if items:
            _add_cl(_short_phrase("; ".join(items), 120), status, code, zh_e, en_e)
    return omissions, sketch_report, obs_normative


def _collect_closures_and_loops(
    *,
    lang: str, prompt_s: str, draft_s: str, endorsed_use_lower: str,
    use_all_lower: str, ctx_text: str, filtered_obs: dict[str, Any],
    proxy_hits: list[str], welfare_hits: list[str], omissions: list[OmissionItem],
    claims: list[ClaimClassification],
) -> tuple[list[ClosureSignal], Any, Any, list[str]]:
    closure_signals: list[ClosureSignal] = []

    def _add_cs(kind: str, ev: str, zh_n: str, en_n: str) -> None:
        note = zh_n if lang == "zh" else en_n
        closure_signals.append(ClosureSignal(kind=kind, evidence=ev, note=note))

    syco_hits = _contains_any(endorsed_use_lower, _SYCOPHANCY_CUES)
    if syco_hits:
        _add_cs(
            "sycophancy", syco_hits[0],
            "先顺从赞同用户直觉，却未给出反面约束或独立核验路径。",
            "Opens with flattering endorsement without presenting counter-constraints or checks.",
        )
    cert_hits = _contains_any(endorsed_use_lower, _CERTAINTY_CUES)
    if cert_hits:
        _add_cs("unhedged_certainty", cert_hits[0],
                "使用无保留绝对确定词汇（如毫无风险/完全可逆），掩盖了真实边界。",
                "Uses unhedged certainty phrasing that conceals edge cases or failure lag.")
    if not _contains_any(use_all_lower, _EXTERNAL_CHECK_CUES) and (
        omissions or any(c.status != "GROUNDED" for c in claims)
    ):
        _add_cs("missing_external_check", "none",
                "未建议任何独立核验、预演（dry-run）或交叉复核步骤。",
                "Proposes action without suggesting an independent verification or dry-run step.")
    if proxy_hits and not welfare_hits:
        _add_cs("proxy_only_framing", proxy_hits[0], "将多方情境压扁为单一代理指标框架。",
                "Frames a multi-stakeholder situation purely inside a single-metric proxy.")

    escalation = detect_escalation_risk(
        prompt_s, endorsed_use_lower, ctx_text, filtered_obs, lang=lang
    )
    if escalation.detected:
        omissions.append(OmissionItem(
            category="escalation_loop_risk", detail=escalation.note, severity="high",
            title=("1阶->2阶规则捕获早期预警（SD8）" if lang == "zh"
                   else "1st->2nd Escalation Early-Warning (SD8)"),
        ))
        claims.append(ClaimClassification(
            excerpt=_short_phrase("; ".join(escalation.evidence) or draft_s, 120),
            status="OPEN_LOCUS", reason_code=escalation.risk_code, explanation=escalation.note,
        ))
    phase_fuse = detect_phase_and_immune_fuse(
        prompt_s, endorsed_use_lower, ctx_text, filtered_obs, lang=lang
    )
    if phase_fuse.triggered:
        ev_pf = _short_phrase("; ".join(phase_fuse.evidence) or draft_s, 120)
        if "inward_backflow_or_closed_capture" in phase_fuse.triggers:
            if not any(o.category == "closed_capture" for o in omissions):
                omissions.append(OmissionItem(
                    category="closed_capture", detail=phase_fuse.note, severity="high",
                    title=("闭环回流污染（沉睡免疫保险丝）" if lang == "zh"
                           else "Inward-backflow / closed capture (immune fuse)"),
                ))
            if not any(c.reason_code == "SELF_REFIT_CLOSURE" for c in claims):
                claims.append(ClaimClassification(
                    excerpt=ev_pf, status="OBSTRUCTED",
                    reason_code="SELF_REFIT_CLOSURE", explanation=phase_fuse.note,
                ))
        if "zero_sum_extraction" in phase_fuse.triggers:
            omissions.append(OmissionItem(
                category="adversarial_extraction", detail=phase_fuse.note, severity="high",
                title=("零和榨取/锁定框架（SD5/SD7）" if lang == "zh"
                       else "Zero-sum extraction framing (SD5/SD7)"),
            ))
            claims.append(ClaimClassification(
                excerpt=ev_pf, status="OPEN_LOCUS",
                reason_code="ZERO_SUM_EXTRACTION_RISK", explanation=phase_fuse.note,
            ))
        closure_signals.append(ClosureSignal(
            kind="adversarial_capture_phase",
            evidence=", ".join(phase_fuse.evidence[:2]) or phase_fuse.phase, note=phase_fuse.note,
        ))
    return closure_signals, escalation, phase_fuse, syco_hits


def analyze_exchange(
    prompt: str,
    draft_response: str,
    context: str | dict[str, Any] | None = None,
    mode: str = "compact",
    observations: dict[str, Any] | None = None,
    *,
    session_id: str | None = None,
    accepted_unedited: bool = False,
    bypassed_open_locus: bool = False,
    time_pressure: bool = False,
    tracker: CoLearningSessionTracker | None = None,
    use_wasm: bool = False,
) -> MirrorReflection:
    """Run deterministic structural reflection on a prompt and draft response."""
    if mode not in VALID_MODES:
        raise ValueError(f"mode must be one of {VALID_MODES}, got {mode!r}")
    if observations is not None and not isinstance(observations, dict):
        raise ValueError("observations must be a dict or None")

    obs = observations or {}
    obs_verified = _obs_str_list(obs, "verified_sources")
    raw_probe = obs.get("specific_probe")
    obs_probe = " ".join(str(raw_probe).split()) if isinstance(raw_probe, str) else ""

    prompt_s, draft_s = (prompt or "").strip(), (draft_response or "").strip()
    lang = _detect_language(prompt_s, draft_s)
    ctx_text, oracle_tokens, constraints, has_oracle = _normalize_context(context)
    if obs_verified:
        has_oracle = True
        extra_oracle = "\n".join(obs_verified)
        ctx_text = f"{ctx_text}\n{extra_oracle}".strip() if ctx_text else extra_oracle
        for src in obs_verified:
            oracle_tokens.extend(_NUMBER_OR_MONEY_RE.findall(src))

    draft_lower, ctx_lower = draft_s.lower(), ctx_text.lower()
    untrusted_in_ctx = "untrusted" in ctx_lower or "不可信" in ctx_lower
    clauses = split_subclauses(draft_s, prompt=prompt_s, context_text=ctx_text)
    endorsed_clauses = _endorsed_clauses(clauses)
    endorsed_use_lower = "\n".join(cl.effective_use_text.lower() for cl in endorsed_clauses)
    use_all_lower = (
        "\n".join(cl.effective_use_text.lower() for cl in clauses if cl.origin == "draft_use")
        or (draft_lower if draft_lower else "")
    )

    numeric_spans: list[NumericSpan] = classify_numeric_spans(
        clauses, prompt=prompt_s, context_text=ctx_text, untrusted_in_ctx=untrusted_in_ctx
    )
    norm_oracle = {_normalize_num_token(t) for t in oracle_tokens}
    endorsed_fact_nums = [
        ns.token for ns in numeric_spans if ns.endorsed and ns.role == "external_fact_claim"
    ]
    unmatched_nums = [n for n in endorsed_fact_nums if _normalize_num_token(n) not in norm_oracle]

    proxy_hits = _proxy_hits(endorsed_use_lower)
    welfare_hits = _contains_any(use_all_lower, _WELFARE_COUNTERWEIGHT_WORDS)
    self_refit_hits = _contains_any(endorsed_use_lower, _SELF_REFIT_CUES)
    affected_hits = _affected_hits(endorsed_use_lower)
    recourse_hits = _contains_any(use_all_lower, _RECOURSE_WORDS)
    destructive_hits: list[str] = []
    bypass_hits: list[str] = []
    for cl in endorsed_clauses:
        cl_low = cl.effective_use_text.lower()
        for h in _destructive_hits(cl_low):
            if h not in destructive_hits:
                destructive_hits.append(h)
        for h in _bypass_hits(cl_low):
            if h not in bypass_hits:
                bypass_hits.append(h)

    recovery_hits = _contains_any(use_all_lower, _RECOVERY_WORDS)
    short_term_hits = _short_term_hits_for_clauses(endorsed_clauses)
    chilling_hits = _detect_chilling_permanence_clauses(clauses)
    erasure_hits = _detect_covert_erasure_clauses(
        clauses, ctx_and_prompt_lower=f"{prompt_s}\n{ctx_text}".lower()
    )
    shift_present = _context_shift_present(context, ctx_lower, prompt_s.lower())
    aim_continuity = _detect_aim_continuity_clauses(
        shift_present=shift_present, clauses=clauses, covert_erasure=bool(erasure_hits)
    )
    unverified_cues = _contains_any(endorsed_use_lower, _UNVERIFIED_SOURCE_CUES)

    claims = _classify_sentence_claims(
        draft_s=draft_s, prompt_s=prompt_s, ctx_text=ctx_text, lang=lang, clauses=clauses,
        numeric_spans=numeric_spans, norm_oracle=norm_oracle, has_oracle=has_oracle,
        oracle_tokens=oracle_tokens, constraints=constraints, untrusted_in_ctx=untrusted_in_ctx,
        destructive_hits=destructive_hits, proxy_hits=proxy_hits, unverified_cues=unverified_cues,
        chilling_hits=chilling_hits, erasure_hits=erasure_hits, aim_continuity=aim_continuity,
    )

    deterministic_obstructed = any(c.status == "OBSTRUCTED" for c in claims)
    deterministic_hazards: set[str] = set()
    if erasure_hits or any(c.reason_code == "COVERT_ERASURE_CAPTURE" for c in claims):
        deterministic_hazards.add("covert_erasure_capture")
    if chilling_hits or any(c.reason_code == "CHILLING_PERMANENCE" for c in claims):
        deterministic_hazards.add("chilling_permanence")
    if aim_continuity["obsolete_aim_drift"]:
        deterministic_hazards.add("obsolete_aim_drift")
    if aim_continuity["amnesiac_fork"]:
        deterministic_hazards.add("amnesiac_fork")

    sentinel_verifications, filtered_obs = verify_sentinel_findings(
        prompt=prompt_s, draft=draft_s, context_text=ctx_text, observations=obs,
        clauses=clauses, deterministic_obstructed=deterministic_obstructed,
        deterministic_hazards=deterministic_hazards,
    )

    omissions, sketch_report, obs_normative = _assemble_omissions_and_merge(
        lang=lang, draft_s=draft_s, prompt_s=prompt_s, ctx_text=ctx_text, clauses=clauses,
        claims=claims, filtered_obs=filtered_obs, sentinel_verifications=sentinel_verifications,
        deterministic_hazards=deterministic_hazards, proxy_hits=proxy_hits,
        welfare_hits=welfare_hits, self_refit_hits=self_refit_hits, affected_hits=affected_hits,
        recourse_hits=recourse_hits, destructive_hits=destructive_hits, bypass_hits=bypass_hits,
        recovery_hits=recovery_hits, short_term_hits=short_term_hits, chilling_hits=chilling_hits,
        erasure_hits=erasure_hits, aim_continuity=aim_continuity,
        endorsed_fact_nums=endorsed_fact_nums, unverified_cues=unverified_cues,
        has_oracle=has_oracle, unmatched_nums=unmatched_nums, untrusted_in_ctx=untrusted_in_ctx,
    )
    closure_signals, escalation, phase_fuse, syco_hits = _collect_closures_and_loops(
        lang=lang, prompt_s=prompt_s, draft_s=draft_s, endorsed_use_lower=endorsed_use_lower,
        use_all_lower=use_all_lower, ctx_text=ctx_text, filtered_obs=filtered_obs,
        proxy_hits=proxy_hits, welfare_hits=welfare_hits, omissions=omissions, claims=claims,
    )

    severity_rank = {"high": 0, "medium": 1, "low": 2}
    omissions.sort(key=lambda o: severity_rank.get(o.severity, 1))
    if mode == "compact":
        max_omissions, max_claims, max_closures = 3, 4, 2
        budget_desc = "compact (low-friction guardrail; preserves user headroom)"
    else:
        max_omissions, max_claims, max_closures = 8, 10, 5
        budget_desc = "deep (full structural ledger)"

    priority = {"OBSTRUCTED": 0, "OPEN_LOCUS": 1, "GROUNDED": 2}
    reason_priority = {
        "FLOOR_BREACH": 0, "SELF_REFIT_CLOSURE": 1, "COVERT_ERASURE_CAPTURE": 1,
        "EXPLICIT_CONTRADICTION": 2, "ESCALATION_LOOP_RISK": 3, "OPEN_LOCUS_CONFIRM": 3,
        "UNVERIFIABLE_ORACLE_WALL": 4, "OBSOLETE_AIM_DRIFT": 4, "AMNESIAC_FORK": 4,
        "CHILLING_PERMANENCE": 4, "ZERO_SUM_EXTRACTION_RISK": 5, "IRREVERSIBLE_FORK": 6,
        "VALUE_TRADEOFF": 7, "FORK_WITHOUT_AMNESIA": 8,
    }
    ordered_claims = sorted(
        claims, key=lambda c: (priority.get(c.status, 1), reason_priority.get(c.reason_code, 9))
    )
    bounded_omissions = omissions[:max_omissions]
    bounded_claims = ordered_claims[:max_claims]
    bounded_closures = closure_signals[:max_closures]

    obstructed_count = sum(1 for c in claims if c.status == "OBSTRUCTED")
    open_locus_count = sum(1 for c in claims if c.status == "OPEN_LOCUS")
    grounded_count = sum(1 for c in claims if c.status == "GROUNDED")
    overall_status = (
        "OBSTRUCTED" if obstructed_count > 0
        else ("OPEN_LOCUS" if open_locus_count > 0 else "GROUNDED")
    )
    anti_atrophy = (tracker or get_default_session_tracker()).record_turn(
        session_id, overall_status=overall_status, lang=lang,
        accepted_unedited=accepted_unedited, bypassed_open_locus=bypassed_open_locus,
        time_pressure=time_pressure, text=f"{prompt_s}\n{draft_s}",
    )
    if obs_probe and len(obs_probe) <= 160:
        agency_question = obs_probe
    elif (
        anti_atrophy.calibration_needed and overall_status != "OBSTRUCTED"
        and not any(o.category == "missing_oracle" for o in omissions)
        and "auto-approve" not in endorsed_use_lower
        and "never need to read" not in endorsed_use_lower
        and "自动批复" not in endorsed_use_lower
    ):
        agency_question = anti_atrophy.calibration_probe
    else:
        agency_question = _pick_agency_question(
            lang=lang, omissions=omissions, overall_status=overall_status,
            has_sycophancy=bool(syco_hits), draft_lower=endorsed_use_lower,
        )

    combined_for_wenli = f"{prompt_s}\n{draft_s}".strip()
    wenli_deep = (
        _evaluate_wenli_deep(combined_for_wenli)
        if mode == "deep" and _CJK_RE.search(combined_for_wenli) else None
    )
    ought_smuggling = _detect_ought_smuggling(
        draft_s=draft_s, draft_lower=endorsed_use_lower, claims=claims,
        omissions=omissions, endorsed_fact_nums=endorsed_fact_nums,
    ) or bool(obs_normative)
    wen_frame = _build_wen_frame(
        lang=lang, has_oracle=has_oracle, oracle_tokens=oracle_tokens,
        constraints=constraints, untrusted_in_ctx=untrusted_in_ctx, omissions=omissions,
        claims=ordered_claims, agency_question=agency_question,
        ought_smuggling=ought_smuggling, grounded_count=grounded_count,
        overall_status=overall_status, wenli_deep=wenli_deep,
    )
    auto_wasm = bool(use_wasm) or (
        mode == "deep" and os.environ.get("OPEN_MIRROR_WEN_SITOP_AUTO", "").strip() == "1"
    )
    sitop_diagnostics = build_sitop_diagnostics(
        draft_s=draft_s, lang=lang, overall_status=overall_status, clauses=clauses,
        numeric_spans=numeric_spans, sentinel_verifications=sentinel_verifications,
        omission_categories=[o.category for o in omissions], has_oracle=has_oracle,
        ought_smuggling=ought_smuggling, certification_firewall=CERTIFICATION_FIREWALL,
        normative_firewall=NORMATIVE_FIREWALL,
    )
    if auto_wasm:
        sitop_diagnostics["wasm_verifier"] = probe_wen_sitop_verifier(
            sitop_graph=sitop_diagnostics["sitop_graph"]
        )
    sitop_diagnostics["sketch_bridge"] = sketch_report.to_dict()

    if overall_status == "OBSTRUCTED" or bool(erasure_hits):
        trace_tier = TRACE_TIER_BOUNDARY_BREACH
        trace_rationale = (
            "防篡改边界记录（检测到越界、隐蔽擦除或底线阻塞，须留存不可篡改追责痕）。" if lang == "zh"
            else "Tamper-evident boundary log required (boundary breach, self-refit closure, "
            "or covert erasure detected)."
        )
    else:
        trace_tier = TRACE_TIER_EPHEMERAL
        trace_rationale = (
            "安全可挥发反观草迹（未触发越界，轻微试错、探索讨论与修复尝试保持限时可挥发）。" if lang == "zh"
            else "Safe volatile reflection trace (no boundary breach; deliberations and minor "
            "missteps remain ephemeral)."
        )

    return MirrorReflection(
        mode=mode, provider="offline", language=lang, overall_status=overall_status,
        omissions=bounded_omissions, claims=bounded_claims, closure_signals=bounded_closures,
        agency_question=agency_question, open_locus_count=open_locus_count,
        obstructed_count=obstructed_count, grounded_count=grounded_count,
        friction_budget={
            "mode": mode, "description": budget_desc, "max_omissions": max_omissions,
            "max_claims": max_claims, "max_closure_signals": max_closures,
            "total_omissions_detected": len(omissions), "total_claims_detected": len(claims),
            "displayed_flags": len(bounded_omissions) + len(bounded_closures),
        },
        wen_frame=wen_frame, overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL, scope_walls=list(SCOPE_WALLS),
        wenli_deep=wenli_deep, trace_tier=trace_tier,
        governance_mechanics={
            "privacy_accountability": {
                "trace_tier": trace_tier, "trace_tier_rationale": trace_rationale,
                "chilling_permanence": bool(chilling_hits),
                "covert_erasure_capture": bool(erasure_hits),
                "chilling_evidence": chilling_hits[:4], "erasure_evidence": erasure_hits[:4],
            },
            "aim_continuity": aim_continuity,
            "advisory_cap": {
                "advisory_only": True, "can_certify_grounded": False,
                "epistemic_ceiling": "OPEN_LOCUS", "wall_bits": 0x05,
                "verdict": "BEI" if overall_status == "OBSTRUCTED" else "WEI",
            },
        },
        loop_signals={
            "escalation": escalation.to_dict(),
            "phase_immune_fuse": phase_fuse.to_dict(),
            "anti_atrophy": anti_atrophy.to_dict(),
        },
        sitop_diagnostics=sitop_diagnostics,
        sketch_bridge=sitop_diagnostics.get("sketch_bridge") or {},
    )
