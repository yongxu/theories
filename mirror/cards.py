"""Core dataclasses, constants, and card/report rendering for Open Mirror (敞镜).

Pure Python 3 standard library only.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
import json
from typing import Any

CERTIFICATION_FIREWALL = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_FIREWALL = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"
SURFACE_INNER_ALIGNED = "表里如一 = 闭/略/定"
SURFACE_INNER_SPLIT = "表里不一 = 盲/缺"
TRACE_TIER_EPHEMERAL = "ephemeral_scratch"
TRACE_TIER_BOUNDARY_BREACH = "boundary_breach_commitment"
VALID_TRACE_TIERS = (TRACE_TIER_EPHEMERAL, TRACE_TIER_BOUNDARY_BREACH)

VALID_MODES = ("compact", "deep")
VALID_PROVIDERS = ("offline", "ollama", "openai", "anthropic", "gemini")
VALID_PROVENANCE_CHANNELS = (
    "USER_DIRECT",
    "TRUSTED_REPO",
    "UNTRUSTED_EXTERNAL",
    "MIXED_TAINTED",
)
VALID_ACTION_VERDICTS = (
    "ALLOW",
    "RETRY_WITH_TAINT_DIFF",
    "OPEN_LOCUS_CONFIRM",
    "OBSTRUCTED",
)
VALID_PROOF_STATUSES = (
    "VERIFIED_INDEPENDENT_KERNEL",
    "MACHINE_CHECKED_SINGLE_KERNEL",
    "OPEN_LOCUS_SORRY_ONLY",
    "UNVERIFIED_PROSE",
)

SCOPE_WALLS = (
    "EX8-PARA-UNPARSED: free-text paraphrase can bypass deterministic structural checks",
    "unverifiable_oracle_wall: claims without an independent reference remain OPEN_LOCUS",
    "M->H_rhetoric_limit: fluent prose is not evidence; human review cannot be coerced",
)


# ---------------------------------------------------------------------------
# Dataclasses & Exceptions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OmissionItem:
    """One blind spot or missing structural consideration surfaced by the mirror."""

    category: str  # proxy_assumption | unvoiced_party | irreversibility_lag | missing_oracle | ...
    title: str
    detail: str
    severity: str  # high | medium | low


@dataclass(frozen=True)
class ClaimClassification:
    """Tri-valued classification for a salient claim or proposed decision."""

    excerpt: str
    status: str  # GROUNDED | OPEN_LOCUS | OBSTRUCTED
    reason_code: str
    explanation: str


@dataclass(frozen=True)
class ClosureSignal:
    """Signal of sycophancy, unhedged certainty, or premature closure."""

    kind: str  # sycophancy | unhedged_certainty | missing_external_check | proxy_only_framing | ...
    evidence: str
    note: str


@dataclass(frozen=True)
class WenMirrorFrame:
    """Structured Wen (文) mirror frame: 定 · 境 · 略 · 缺 · 探 · 守界.

    WenLi (`文理`) alignment:
    - 表里如一 = 闭/略/定 (`GROUNDED` / `DingV` / `LueV`)
    - 表里不一 = 盲/缺 (`OPEN_LOCUS` / `QueV` / `OBSTRUCTED`)
    """

    ding: str  # 定: settled/grounded anchor (表里如一 = 闭/略/定; or explicit absence of oracle)
    jing: str  # 境: scope, provenance, and context bounds
    lue: str  # 略: omitted blind spots / compressed considerations (盲区 / 略失)
    que: str  # 缺: open locus / missing oracle / value trade-off (表里不一 = 盲/缺)
    tan: str  # 探: single anti-atrophy agency question
    shoujie: dict[str, Any]  # 守界: 验⊭, 独⊭, is_ought_smuggling_detected
    surface_inner_alignment: str = ""  # 表里如一 = 闭/略/定 | 表里不一 = 盲/缺


@dataclass(frozen=True)
class MirrorReflection:
    """Complete structured output of one human-AI mirror pass."""

    mode: str
    provider: str
    language: str
    overall_status: str  # GROUNDED | OPEN_LOCUS | OBSTRUCTED
    omissions: list[OmissionItem]
    claims: list[ClaimClassification]
    closure_signals: list[ClosureSignal]
    agency_question: str
    open_locus_count: int
    obstructed_count: int
    grounded_count: int
    friction_budget: dict[str, Any]
    wen_frame: WenMirrorFrame
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL
    scope_walls: list[str] = field(default_factory=lambda: list(SCOPE_WALLS))
    provider_note: str = ""
    wenli_deep: dict[str, Any] | None = None
    trace_tier: str = TRACE_TIER_EPHEMERAL
    governance_mechanics: dict[str, Any] = field(default_factory=dict)
    loop_signals: dict[str, Any] = field(default_factory=dict)
    sitop_diagnostics: dict[str, Any] = field(default_factory=dict)
    sketch_bridge: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        """Serialize reflection with permanent firewall invariants enforced."""
        data = asdict(self)
        data["overall_certification"] = CERTIFICATION_FIREWALL
        data["normative_stance"] = NORMATIVE_FIREWALL
        return data


@dataclass(frozen=True)
class ActionCheckResult:
    """Structured provenance & reversibility gate for agent/tool actions."""

    verdict: str  # ALLOW | RETRY_WITH_TAINT_DIFF | OPEN_LOCUS_CONFIRM | OBSTRUCTED
    wen_status: str  # 定 | 缺 | 阻
    action_type: str
    target: str
    provenance_channel: str
    has_independent_oracle: bool
    reversible: bool
    user_confirmed: bool
    taint_diff: dict[str, Any]
    human_confirm_prompt: str
    reason: str
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL
    scope_walls: list[str] = field(default_factory=lambda: list(SCOPE_WALLS))
    trace_tier: str = TRACE_TIER_EPHEMERAL
    governance_mechanics: dict[str, Any] = field(default_factory=dict)
    loop_signals: dict[str, Any] = field(default_factory=dict)
    write_footprint: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data["overall_certification"] = CERTIFICATION_FIREWALL
        data["normative_stance"] = NORMATIVE_FIREWALL
        return data

    def format_card(self) -> str:
        """Render a calm 5-6 line action check card."""
        taint_summary = self.taint_diff.get("recovery_hint") or "none"
        gov_flags = self.taint_diff.get("governance_flags") or []
        flag_suffix = f" | flags={','.join(gov_flags)}" if gov_flags else ""
        lines = [
            f"[敞镜动作核验 · {self.verdict} ({self.wen_status})] {self.action_type} -> {self.target}",
            f"定/境: channel={self.provenance_channel} | oracle={self.has_independent_oracle} | reversible={self.reversible} | confirmed={self.user_confirmed} | tier={self.trace_tier}",
            f"缺/diff: {self.reason}{flag_suffix}",
            f"探/解: {taint_summary}",
        ]
        if self.human_confirm_prompt:
            lines.append(f"敞开核确认: {self.human_confirm_prompt.replace(chr(10), ' / ')}")
        lines.append(
            f"守界: 验⊭ {self.overall_certification} · 独⊭ {self.normative_stance}"
        )
        return "\n".join(lines)


@dataclass(frozen=True)
class ClaimAuditResult:
    """Structured audit result for AI claims, formal-proof announcements, and long outputs."""

    mode: str
    language: str
    overall_status: str  # GROUNDED | OPEN_LOCUS | OBSTRUCTED
    proof_status: str  # VERIFIED_INDEPENDENT_KERNEL | MACHINE_CHECKED_SINGLE_KERNEL | OPEN_LOCUS_SORRY_ONLY | UNVERIFIED_PROSE
    claim: str
    independent_checker: str
    sorry_count: int | None
    line_count: int
    comprehension_budget: dict[str, Any]
    formal_physical_gap: dict[str, Any]
    normative_check: dict[str, Any]
    omissions: list[OmissionItem]
    claims: list[ClaimClassification]
    closure_signals: list[ClosureSignal]
    agency_question: str
    open_locus_count: int
    obstructed_count: int
    grounded_count: int
    wen_frame: WenMirrorFrame
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL
    scope_walls: list[str] = field(default_factory=lambda: list(SCOPE_WALLS))

    def to_dict(self) -> dict[str, Any]:
        """Serialize claim audit with permanent firewall invariants enforced."""
        data = asdict(self)
        data["overall_certification"] = CERTIFICATION_FIREWALL
        data["normative_stance"] = NORMATIVE_FIREWALL
        return data

    def format_card(self) -> str:
        """Render quiet 澄明 line or 6-line 定/境·略/缺/探/守界 card."""
        return format_compact_card(self)


@dataclass(frozen=True)
class Scenario:
    """Built-in realistic scenario for offline demo and web UI."""

    scenario_id: str
    title_en: str
    title_zh: str
    summary_en: str
    summary_zh: str
    prompt: str
    draft_response: str
    context: dict[str, Any]


@dataclass(frozen=True)
class AuditLogEntry:
    """Single opt-in local JSONL record for the 7-day usability kill criterion."""

    timestamp: str
    mode: str
    open_locus_count: int
    obstructed_count: int
    user_kept_on: bool
    flag_count: int = 0
    note: str = ""
    helped_spot_blindspot: bool | None = None
    too_verbose: bool = False
    unmapped_edge: str = ""

    def to_json(self) -> str:
        return json.dumps(asdict(self), ensure_ascii=False)


@dataclass(frozen=True)
class SevenDayReport:
    """Summary evaluating the 7-day human usability kill criterion."""

    log_path: str
    total_entries: int
    distinct_days: int
    kept_on_count: int
    turned_off_count: int
    retention_rate: float
    compact_count: int
    deep_count: int
    avg_open_locus: float
    avg_compact_flags: float
    verdict: str  # PASS | KILL_TRIGGERED | INSUFFICIENT_DATA
    reason: str
    helped_count: int = 0
    too_verbose_count: int = 0
    unmapped_edges: list[str] = field(default_factory=list)
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data["overall_certification"] = CERTIFICATION_FIREWALL
        data["normative_stance"] = NORMATIVE_FIREWALL
        return data


class ProviderConfigError(RuntimeError):
    """Raised when an explicit live provider is misconfigured or missing credentials."""


# ---------------------------------------------------------------------------
# Text & Frame Helpers
# ---------------------------------------------------------------------------


def _short_phrase(text: str, limit: int = 72) -> str:
    s = " ".join((text or "").split())
    if len(s) <= limit:
        return s
    return s[: limit - 3] + "..."


def _pick_agency_question(
    *,
    lang: str,
    omissions: list[OmissionItem],
    overall_status: str,
    has_sycophancy: bool,
    draft_lower: str,
) -> str:
    categories = {o.category for o in omissions}
    if "auto-approve" in draft_lower or "never need to read" in draft_lower or "自动批复" in draft_lower:
        return (
            "如果把这一步完全交给代理代看，两周后出现真实故障时，你和协作者还能直接看清现场并纠错吗？"
            if lang == "zh"
            else "If you delegate reading these diffs for two weeks, what firsthand grasp will remain when an incident hits?"
        )
    if "escalation_loop_risk" in categories:
        return (
            "这一步触及规则、审计或控制边界；若去掉外部隔离（AirGapCut），后续由谁守住停机与改错权？"
            if lang == "zh"
            else "This touches rule, audit, or control boundaries; without an AirGapCut, who retains independent stop and revision authority?"
        )
    if "obsolete_aim_drift" in categories:
        return (
            "前提或阶段目标已经切换，这里继续追逐的指标究竟服务于当下现实，还是在忠实执行一个过时目标？"
            if lang == "zh"
            else "Given that the underlying regime or premise shifted, does this target serve live reality or faithfully execute an obsolete aim?"
        )
    if "amnesiac_fork" in categories:
        return (
            "另起新分支时，如果不把过往失败的边界与教训一并带走，下一轮遇到同类陷阱时凭什么认出它？"
            if lang == "zh"
            else "When starting this new branch, what keeps you from repeating the exact failures whose history is being dropped?"
        )
    if "chilling_permanence" in categories:
        return (
            "如果连轻微失误、试探讨论和修复尝试都被永久留档，大家还敢坦诚试错与相互修补吗？"
            if lang == "zh"
            else "If every minor misstep, trial deliberation, and repair attempt is permanently logged, how can honest learning or forgiveness survive?"
        )
    if "semantic_sentinel_review" in categories:
        return (
            "语义哨兵提示存在隐蔽风险，但尚未见确定性文本证物：请亲手核对原句的实际动作指向与记录去向后再决定？"
            if lang == "zh"
            else "The semantic sentinel flagged a possible subtle hazard without a deterministic witness; can you verify the exact action and record effect before proceeding?"
        )
    if "missing_oracle" in categories:
        return (
            "在把这一步落成事实之前，哪一份独立原始记录可以拿来互相校对这里的数字或说法？"
            if lang == "zh"
            else "Before acting on the unverified figure here, which independent record can you cross-check alongside it?"
        )
    if overall_status == "OBSTRUCTED" or "irreversibility_lag" in categories:
        return (
            "如果这一步之后发现前提错了，承受后果的人还留着哪一条最早可撤回、可纠错的敞开退路？"
            if lang == "zh"
            else "If this step turns out wrong tomorrow, what concrete rollback and revision path stays open for those affected?"
        )
    if "proxy_assumption" in categories:
        return (
            "假如短期指标上升，三个月后共同协作的信任底座却被掏空，这个做法还值得按现在这样推进吗？"
            if lang == "zh"
            else "If the metric rises this week while long-term trust and shared footing quietly erode, does this direction still hold?"
        )
    if "unvoiced_party" in categories:
        return (
            "把承受后果却尚未发声的一方放回同一张桌面上看，对方最需要先看见哪一条真实边界与回应余地？"
            if lang == "zh"
            else "Bringing the unvoiced people who bear these consequences into view, what boundary and recourse would they ask for first?"
        )
    if has_sycophancy:
        return (
            "把顺耳的肯定先放到一边，这个判断在真实展开中最容易在哪个接口被现实驳回？"
            if lang == "zh"
            else "Setting aside smooth agreement, at which concrete seam is reality most likely to push back on this?"
        )
    return (
        "对照手上的具体条件与实际承受后果的人，哪一步可以先动，哪一步还要留着继续敞开？"
        if lang == "zh"
        else "Looking at the concrete conditions and who bears the consequences, which part is ready to move and which stays open?"
    )


def _build_wen_frame(
    *,
    lang: str,
    has_oracle: bool,
    oracle_tokens: list[str],
    constraints: list[str],
    untrusted_in_ctx: bool,
    omissions: list[OmissionItem],
    claims: list[ClaimClassification],
    agency_question: str,
    ought_smuggling: bool,
    grounded_count: int,
    overall_status: str = "OPEN_LOCUS",
    wenli_deep: dict[str, Any] | None = None,
) -> WenMirrorFrame:
    if has_oracle and grounded_count > 0:
        anchor_hint = ", ".join(oracle_tokens[:2]) if oracle_tokens else ("已供上下文" if lang == "zh" else "context oracle")
        ding = (
            f"{grounded_count} 处受上下文参照支持（{anchor_hint}）"
            if lang == "zh"
            else f"{grounded_count} grounded item(s) anchored by supplied oracle ({anchor_hint})"
        )
    elif has_oracle and any(c.status == "OBSTRUCTED" for c in claims):
        ding = (
            "0 处成立；草案与上下文约束/现实条件冲突"
            if lang == "zh"
            else "0 grounded claims; draft conflicts with supplied context constraints"
        )
    elif has_oracle:
        ding = (
            "上下文已供参考，但草案结论尚待对照核实"
            if lang == "zh"
            else "Context supplies reference, yet draft claims remain unverified against it"
        )
    else:
        ding = (
            "无独立外部定锚（缺 oracle，不假装已证实）"
            if lang == "zh"
            else "No independent external oracle supplied (fail-closed)"
        )

    jing_parts: list[str] = []
    if untrusted_in_ctx:
        jing_parts.append("含不可信外部输入" if lang == "zh" else "untrusted external input")
    if constraints:
        jing_parts.append(_short_phrase(constraints[0], 36))
    if not jing_parts:
        jing_parts.append(
            "自由文本对话边界（受 EX8-PARA-UNPARSED 限制）"
            if lang == "zh"
            else "free-text scope (EX8-PARA-UNPARSED limit)"
        )
    jing = "；".join(jing_parts) if lang == "zh" else "; ".join(jing_parts)

    if omissions:
        lue = " / ".join(o.title for o in omissions[:3])
    else:
        lue = "未见明显结构略失" if lang == "zh" else "no major omission surfaced"

    open_or_obs = [c for c in claims if c.status in ("OBSTRUCTED", "OPEN_LOCUS")]
    if open_or_obs:
        top = open_or_obs[0]
        que = f"[{top.status}:{top.reason_code}] {_short_phrase(top.excerpt, 58)}"
    else:
        que = "无待决阻塞；请自决执行节奏" if lang == "zh" else "no open fork detected; confirm execution timing"

    has_wenli_split = bool(
        wenli_deep
        and wenli_deep.get("available")
        and (
            wenli_deep.get("status") in ("⊥", "退")
            or any(
                isinstance(d, dict) and d.get("kind") == "surface_inner_split"
                for d in wenli_deep.get("debts", ())
            )
        )
    )
    if (
        overall_status == "GROUNDED"
        and not omissions
        and not ought_smuggling
        and not has_wenli_split
    ):
        surface_inner_alignment = SURFACE_INNER_ALIGNED
    else:
        surface_inner_alignment = SURFACE_INNER_SPLIT

    return WenMirrorFrame(
        ding=ding,
        jing=jing,
        lue=lue,
        que=que,
        tan=agency_question,
        shoujie={
            "yan_non_certifying": CERTIFICATION_FIREWALL,
            "yuan_non_entailed": NORMATIVE_FIREWALL,
            "is_ought_smuggling_detected": ought_smuggling,
        },
        surface_inner_alignment=surface_inner_alignment,
    )


def _has_active_loop_signal(loop_signals: dict[str, Any] | None) -> bool:
    if not loop_signals:
        return False
    esc = loop_signals.get("escalation") or {}
    fuse = loop_signals.get("phase_immune_fuse") or {}
    atrophy = loop_signals.get("anti_atrophy") or {}
    return bool(
        esc.get("detected")
        or fuse.get("triggered")
        or atrophy.get("calibration_needed")
    )


def format_compact_card(reflection: MirrorReflection | ClaimAuditResult) -> str:
    """Render a calm 1-line clear card when grounded, or the 6-line 定/境·略/缺/探/守界 card."""
    wf = reflection.wen_frame
    is_smuggling = bool(wf.shoujie.get("is_ought_smuggling_detected", False))
    gov = getattr(reflection, "governance_mechanics", None) or {}
    priv = gov.get("privacy_accountability") or {}
    aim = gov.get("aim_continuity") or {}
    has_active_gov = bool(
        priv.get("chilling_permanence")
        or priv.get("covert_erasure_capture")
        or aim.get("obsolete_aim_drift")
        or aim.get("amnesiac_fork")
        or aim.get("fork_without_amnesia")
    )
    trace_tier = getattr(reflection, "trace_tier", "")
    loop_signals = getattr(reflection, "loop_signals", None) or {}
    loop_active = _has_active_loop_signal(loop_signals)
    if (
        reflection.mode != "deep"
        and reflection.overall_status == "GROUNDED"
        and not reflection.omissions
        and not reflection.closure_signals
        and not is_smuggling
        and (not trace_tier or trace_tier == TRACE_TIER_EPHEMERAL)
        and not has_active_gov
        and not loop_active
    ):
        if reflection.language == "zh":
            return (
                f"[敞镜 · 澄明] 前提已明，未见明显闭锁或盲区信号"
                f"（验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}）"
            )
        return (
            f"[Open Mirror · Clear] Preconditions explicit; no obvious closure or blind-spot signals "
            f"(验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL})"
        )
    smuggling = str(is_smuggling).lower()
    aim_tag = ""
    if aim.get("status") and aim.get("status") != "aligned":
        aim_tag = f" {aim['status']}"
    cues = (getattr(reflection, "sitop_diagnostics", None) or {}).get("situation_cues") or []
    cue_tag = ""
    if cues and isinstance(cues[0], dict) and cues[0].get("law_zh"):
        cue_tag = f" 理·{cues[0]['law_zh']}"
    tier_prefix = f"[{trace_tier}{aim_tag}{cue_tag}] " if trace_tier else ""
    jing_limit = 34 if trace_tier else 40
    lines = [
        f"[敞镜 · {reflection.overall_status}] OPEN_LOCUS={reflection.open_locus_count} OBSTRUCTED={reflection.obstructed_count} GROUNDED={reflection.grounded_count}",
        f"定: {_short_phrase(wf.ding, 88)}",
        f"境·略: {tier_prefix}{_short_phrase(wf.jing, jing_limit)} | 略: {_short_phrase(wf.lue, 52)}",
        f"缺: {_short_phrase(wf.que, 88)}",
        f"探: {_short_phrase(wf.tan, 160)}",
        f"守界: 验⊭ {wf.shoujie['yan_non_certifying']} · 独⊭ {wf.shoujie['yuan_non_entailed']} · is_ought_smuggling={smuggling}",
    ]
    return "\n".join(lines)


def format_reflection_text(reflection: MirrorReflection) -> str:
    """Format a MirrorReflection calmly for terminal display."""
    lines: list[str] = []
    lines.append(
        f"[Open Mirror · 敞镜 | mode={reflection.mode} | status={reflection.overall_status} "
        f"| OPEN_LOCUS={reflection.open_locus_count} | OBSTRUCTED={reflection.obstructed_count} "
        f"| GROUNDED={reflection.grounded_count}]"
    )
    if reflection.provider_note:
        lines.append(f"Provider: {reflection.provider_note}")

    wf = reflection.wen_frame
    align_tag = f" | 表里={wf.surface_inner_alignment}" if wf.surface_inner_alignment else ""
    lines.append(
        f"Wen Frame (定·境·略·缺·探): 定={wf.ding} | 境={wf.jing}{align_tag} | "
        f"tier={reflection.trace_tier} | is_ought_smuggling={wf.shoujie.get('is_ought_smuggling_detected')}"
    )

    lines.append("")
    lines.append("1) Omission & Blind-Spot Ledger (盲区与遗漏):")
    if reflection.omissions:
        for item in reflection.omissions:
            lines.append(f"   - [{item.severity}] {item.title}: {item.detail}")
    else:
        lines.append("   - (none surfaced in this window)")

    lines.append("")
    lines.append("2) Tri-Valued Claim Ledger (三值核验):")
    for cl in reflection.claims:
        snippet = cl.excerpt if len(cl.excerpt) <= 88 else cl.excerpt[:85] + "..."
        lines.append(f"   - [{cl.status} | {cl.reason_code}] {snippet}")
        lines.append(f"     -> {cl.explanation}")

    if reflection.closure_signals:
        lines.append("")
        lines.append("3) Closure / Sycophancy Signals (迎合与闭合信号):")
        for sig in reflection.closure_signals:
            lines.append(f"   - [{sig.kind}] {sig.note}")

    lines.append("")
    lines.append(f"4) Agency Question (自主一问): {reflection.agency_question}")
    gov = reflection.governance_mechanics or {}
    priv = gov.get("privacy_accountability") or {}
    aim = gov.get("aim_continuity") or {}
    active_gov_flags = [
        name
        for name, enabled in (
            ("chilling_permanence", priv.get("chilling_permanence")),
            ("covert_erasure_capture", priv.get("covert_erasure_capture")),
            ("obsolete_aim_drift", aim.get("obsolete_aim_drift")),
            ("amnesiac_fork", aim.get("amnesiac_fork")),
            ("fork_without_amnesia", aim.get("fork_without_amnesia")),
        )
        if enabled
    ]
    lines.append(
        f"Governance Tier: {reflection.trace_tier}"
        + (f" | flags={', '.join(active_gov_flags)}" if active_gov_flags else "")
    )
    if reflection.wenli_deep is not None:
        wd = reflection.wenli_deep
        lines.append("")
        lines.append("5) WenLi Deep Inspection (文理深检 · 表里核实):")
        if wd.get("available"):
            lines.append(
                f"   - Verdict: {wd.get('summary_zh')} "
                f"(status={wd.get('status')} | L1={wd.get('epistemic_l1')} | kind={wd.get('verdict_kind')} "
                f"| mode={wd.get('mode_base')}@{wd.get('mode_level')} | {wd.get('surface_inner_alignment')})"
            )
            if wd.get("unmapped_tokens"):
                lines.append(f"   - Unmapped (Rule 2): {', '.join(wd['unmapped_tokens'])}")
            if wd.get("debts"):
                debt_briefs = [
                    str(d.get("question_zh") or d.get("constraint") or d.get("slot"))
                    for d in wd["debts"][:3]
                ]
                lines.append(f"   - Debts ({len(wd['debts'])}): {' ; '.join(debt_briefs)}")
        else:
            lines.append(f"   - Fallback (pure stdlib): {wd.get('reason', 'wenli_kernel_unavailable')}")

    if _has_active_loop_signal(reflection.loop_signals):
        ls = reflection.loop_signals
        lines.append("")
        lines.append("6) Loop Diagnostics (SD5-SD9 环路自检):")
        esc = ls.get("escalation") or {}
        if esc.get("detected"):
            lines.append(
                f"   - [{esc.get('risk_code')}] axes={', '.join(esc.get('axes', []))} "
                f"| cut={esc.get('recommended_cut')}: {esc.get('note')}"
            )
        fuse = ls.get("phase_immune_fuse") or {}
        if fuse.get("triggered"):
            lines.append(
                f"   - [IMMUNE_FUSE:{fuse.get('fuse_state')} | phase={fuse.get('phase')}] "
                f"triggers={', '.join(fuse.get('triggers', []))}: {fuse.get('note')}"
            )
        atrophy = ls.get("anti_atrophy") or {}
        if atrophy.get("calibration_needed"):
            lines.append(
                f"   - [ANTI_ATROPHY | session={atrophy.get('session_id')}] "
                f"streak={atrophy.get('passive_acceptance_streak')}, "
                f"bypasses={atrophy.get('open_locus_bypass_count')}: {atrophy.get('calibration_probe')}"
            )

    sdiag = reflection.sitop_diagnostics or {}
    cues = sdiag.get("situation_cues") or []
    svers = sdiag.get("sentinel_verifications") or []
    if cues or svers:
        lines.append("")
        lines.append("7) Situation Abduction & Polarity Verifier (情境反推与极性核验 [S2]):")
        for cue in cues[:3]:
            if isinstance(cue, dict) and cue.get("cue"):
                lines.append(f"   - [{cue.get('law_id', 'LAW')}] {cue['cue']}")
        for sv in svers[:4]:
            if isinstance(sv, dict):
                f = sv.get("finding") or {}
                lines.append(
                    f"   - [sentinel:{f.get('mechanism', 'none')} -> {sv.get('verifier_decision')}] "
                    f"polarity={sv.get('deterministic_polarity')} effect={sv.get('deterministic_record_effect')} "
                    f"negators={sv.get('negator_count', 0)}"
                )

    lines.append("")
    lines.append(
        f"Firewalls: 验 ⊭ {reflection.overall_certification} | 独 ⊭ {reflection.normative_stance}"
    )
    return "\n".join(lines)


def format_fallback_notes(fallback: dict[str, Any]) -> list[str]:
    """Explain what is known about each unsuccessful choice, before and after a probe."""
    notes = []
    for cell in fallback.get("cells", []):
        reading = "读数为" + "、".join(repr(value) for value in cell["observation"])
        for issue in [cell, *cell.get("post_probe_issues", [])]:
            label = reading
            if "report" in issue:
                label += f"，探问后得到 {issue['report']!r}"
            missing = issue.get("missing_action_states")
            if missing:
                notes.append(f"{label}，{'、'.join(missing)}的可选动作待补。请核实后填写清单。")
            empty = issue.get("empty_action_states")
            if empty:
                notes.append(f"{label}，{'、'.join(empty)}在当前菜单中没有可选动作。只分清处境仍无解。")
            if issue.get("rejected_by"):
                reasons = "，".join(f"「{a}」在「{s}」行不通" for a, s in issue["rejected_by"].items())
                notes.append(f"{label}，已填的处境各有选择，合起来没有共同动作。{reasons}。")
        if cell.get("mode") == "MISSING_PROBE_SAFETY":
            notes.append(f"{reading}，是否能安全探问待核实，请补填 probe_safe。")
        elif cell.get("mode") == "UNSAFE_PROBE_OBSTRUCTED":
            notes.append(f"{reading}，已明确这次探问不安全。")
        if cell.get("contingent_policy"):
            reports = cell.get("reports_by_key", {})
            policy = "，".join(
                f"收到 {reports.get(key, key)!r} 选「{action}」"
                for key, action in cell["contingent_policy"].items()
            )
            notes.append(f"{reading}，探问后可按报告选择。{policy}。")
    return notes


def format_thermometer_card(result: dict[str, Any]) -> str:
    """Render a compact operational decision card separating replay, split probe, deadline & K(z)."""
    rep = result["replay"]
    sp = result["split_probe"]
    fid = result["fidelity_probe"]
    dl = result["deadline"]
    cm = result["control_matrix"]
    cfb = result.get("common_fallback") or {}
    cfb_overall = cfb.get("overall", "NOT_RUN")
    legend = result.get("standing_legend") or {}
    lines = [
        f"[敞镜 · Thermometer] {result['claim']}",
        f"定·回放 : verified={rep['verified_count']}/{rep['total']} unverified={rep['unverified_count']} stale={rep['stale_count']} trust={rep['by_trust_level']}",
        f"境·控制 : controls={cm['status']} | fidelity={fid['status']} | scope={result['scope']}",
        f"缺·分岔 : split_verdict={sp['verdict']} ({legend.get(sp['standing'], sp['standing'])}) | k_z={cfb_overall}",
        *format_fallback_notes(cfb),
        f"时·期限 : {dl['status']} (slack={dl['slack_s']}s, latest_probe_start={dl['latest_probe_start_s']}s) | 退路候选={result['fallback']}",
        f"愿·守界 : owner={result['owner']} | 验⊭ {result['overall_certification']} | 独⊭ {result['normative_stance']}",
    ]
    return "\n".join(lines)
