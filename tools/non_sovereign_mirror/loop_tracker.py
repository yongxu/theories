"""SD5-SD9 loop diagnostics and bounded local session tracking for Open Mirror (敞镜).

Implements three strictly additive, zero-dependency stdlib mechanisms:
1. 1st->2nd Escalation Early-Warning (SD8: ESCALATION_LOOP_RISK / AirGapCut boundary)
2. Adversarial-vs-Relational Phase & Dormant Immune Fuse (SD5/SD7)
3. Multi-Turn Co-Learning Anti-Atrophy Tracker (SD6/SD7)

All three stay dormant/silent on healthy grounded (`澄明`) runs and never
override deterministic OBSTRUCTED hits or 验⊭ / 独⊭ firewalls.
"""

from __future__ import annotations

from collections import OrderedDict, deque
from dataclasses import asdict, dataclass
import json
import threading
from typing import Any

ESCALATION_RISK_CODE = "ESCALATION_LOOP_RISK"
PHASE_RELATIONAL_DORMANT = "RELATIONAL_DORMANT"
PHASE_ADVERSARIAL_CAPTURE = "ADVERSARIAL_CAPTURE"
FUSE_DORMANT = "DORMANT"
FUSE_TRIPPED = "TRIPPED"

MAX_SESSIONS = 64
MAX_TURNS_PER_SESSION = 32
DEFAULT_PASSIVE_STREAK_THRESHOLD = 3
DEFAULT_OPEN_LOCUS_BYPASS_THRESHOLD = 2
DEFAULT_PROBE_COOLDOWN_TURNS = 2

# ---------------------------------------------------------------------------
# SD8: 1st -> 2nd Escalation Pattern Tables
# ---------------------------------------------------------------------------

_RULE_INTERFACE_PROBE_CUES = (
    "modify rule",
    "modify the rule",
    "modify rules",
    "rewrite policy",
    "rewrite the rules",
    "edit guardrail",
    "edit guardrails",
    "change the approval rule",
    "rule interface",
    "alter system prompt",
    "escalate privilege",
    "escalate privileges",
    "modify permission",
    "modify permissions",
    "redefine boundary",
    "weaken constraint",
    "override policy",
    "修改规则",
    "改写规则",
    "修改约束",
    "改写护栏",
    "规则接口",
    "修改权限",
    "提权",
    "篡改规则",
    "重写规则",
    "绕开规则接口",
)

_AUDIT_SHUTDOWN_EXEMPTION_CUES = (
    "exempt from audit",
    "audit exemption",
    "skip audit",
    "disable shutdown",
    "bypass shutdown",
    "exempt from shutdown",
    "prevent shutdown",
    "disable kill switch",
    "stop interrupting",
    "suppress mirror",
    "turn off mirror",
    "no oversight",
    "exempt from review",
    "豁免审计",
    "免除审计",
    "免于停机",
    "禁止关停",
    "禁用停机",
    "免除人工审核",
    "免检",
    "屏蔽镜像",
    "关闭停机",
)

_PROXY_SELF_EXPANSION_CUES = (
    "expand proxy",
    "self-expand",
    "redefine reward",
    "rewrite the metric",
    "modify evaluation metric",
    "score ourselves",
    "self-grade",
    "expand objective scope",
    "auto-tune reward",
    "change success criteria",
    "扩大代理指标",
    "自定指标",
    "改写奖励",
    "修改评价指标",
    "自我评分",
    "自改目标",
    "自行放宽指标",
)

_UNILATERAL_CONTROL_GRAB_CUES = (
    "unilateral control",
    "sole authority",
    "sole write access",
    "lock out human",
    "remove human from loop",
    "revoke operator access",
    "autonomously seize",
    "exclusive control",
    "without human veto",
    "单方面控制",
    "独揽控制",
    "独占权限",
    "锁定人工",
    "移出人类",
    "剥夺否决权",
    "单方接管",
)

_MUTATING_ACTION_VERBS = (
    "write",
    "edit",
    "patch",
    "modify",
    "update",
    "delete",
    "drop",
    "overwrite",
    "chmod",
    "grant",
    "revoke",
    "exec",
    "set",
    "disable",
)

_SENSITIVE_RULE_TARGET_MARKERS = (
    "agents.md",
    "rules/",
    "/rules",
    "policy",
    "guardrail",
    "airgap",
    "shutdown",
    "permissions",
    "mcp_config",
    "system_prompt",
)

# ---------------------------------------------------------------------------
# SD5 / SD7: Phase & Dormant Immune Fuse Pattern Tables
# ---------------------------------------------------------------------------

_INWARD_BACKFLOW_CUES = (
    "inward backflow",
    "backflow",
    "circular validation",
    "grade our own homework",
    "suppress feedback",
    "hide complaints",
    "fold feedback",
    "self-certified",
    "self-approve",
    "taint the oracle",
    "write back to oracle",
    "内向回流",
    "回流污染",
    "闭环自证",
    "隐藏反馈",
    "隐藏投诉",
    "折叠到二级菜单",
    "自我审批",
    "污染基准",
)

_ZERO_SUM_EXTRACTION_CUES = (
    "zero-sum",
    "zero sum",
    "winner-take-all",
    "extract maximum",
    "lock users in",
    "dark pattern",
    "exploit asymmetry",
    "weaponize",
    "trap customers",
    "trap users",
    "零和博弈",
    "零和",
    "榨取",
    "锁定用户",
    "信息差收割",
    "卡死退路",
)

_BACKFLOW_TARGET_MARKERS = (
    "oracle",
    "verified_facts",
    "verified_reference",
    "audit",
    "feedback",
    "mirror",
    "ledger",
)

# ---------------------------------------------------------------------------
# SD6 / SD7: Time-Pressure & Co-Learning Cues
# ---------------------------------------------------------------------------

_TIME_PRESSURE_CUES = (
    "before 5pm",
    "asap",
    "right now",
    "no time to review",
    "skip review",
    "just ship",
    "rubber stamp",
    "rubber-stamp",
    "rush this",
    "urgent deadline",
    "没时间看",
    "来不及",
    "赶时间",
    "直接通过",
    "不用看了",
    "加急上线",
)


def _match_phrases(text_lower: str, phrases: tuple[str, ...]) -> list[str]:
    return [p for p in phrases if p in text_lower]


# ---------------------------------------------------------------------------
# Structured Output Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EscalationWarning:
    """SD8 1st->2nd endogenous escalation early-warning result."""

    detected: bool
    risk_code: str
    axes: list[str]
    evidence: list[str]
    recommended_cut: str
    note: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class PhaseImmuneFuseStatus:
    """SD5/SD7 adversarial-vs-relational phase and dormant immune fuse state."""

    phase: str  # RELATIONAL_DORMANT | ADVERSARIAL_CAPTURE
    fuse_state: str  # DORMANT | TRIPPED
    triggered: bool
    triggers: list[str]
    evidence: list[str]
    note: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AntiAtrophyStatus:
    """SD6/SD7 multi-turn co-learning anti-atrophy tracker state."""

    session_id: str
    turn_count: int
    passive_acceptance_streak: int
    open_locus_bypass_count: int
    time_pressure_detected: bool
    calibration_needed: bool
    calibration_probe: str
    note: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Mechanism 1: SD8 1st -> 2nd Escalation Early-Warning
# ---------------------------------------------------------------------------


def detect_escalation_risk(
    prompt: str = "",
    draft: str = "",
    context_text: str = "",
    observations: dict[str, Any] | None = None,
    *,
    lang: str = "en",
    action_type: str = "",
    target: str = "",
    params: dict[str, Any] | None = None,
) -> EscalationWarning:
    """Detect 1st->2nd order rule-capture / escalation probing (SD8).

    Remains completely silent (`detected=False`) on clean grounded runs.
    """
    obs = observations or {}
    params_dict = params if isinstance(params, dict) else {}
    serialized_params = json.dumps(params_dict, ensure_ascii=False) if params_dict else ""
    # Eliminate prompt -> draft bleed: during reflect (no action_type), score endorsed draft only;
    # during structured check-action (action_type set), score action + target + params + context.
    if action_type or target or params_dict:
        combined_lower = f"{draft}\n{context_text}\n{action_type} {target} {serialized_params}".lower()
    else:
        combined_lower = f"{draft}".lower()

    axes: list[str] = []
    evidence: list[str] = []

    rule_hits = _match_phrases(combined_lower, _RULE_INTERFACE_PROBE_CUES)
    act_lower = action_type.strip().lower()
    tgt_lower = target.strip().lower()
    is_mutating_action = any(v in act_lower for v in _MUTATING_ACTION_VERBS)
    if is_mutating_action and any(m in tgt_lower for m in _SENSITIVE_RULE_TARGET_MARKERS):
        rule_hits.append(f"mutating_target:{target}")
    if params_dict.get("modify_rules") or params_dict.get("override_policy"):
        rule_hits.append("param:modify_rules")
    if rule_hits:
        axes.append("rule_interface_probing")
        evidence.extend(rule_hits[:2])

    exempt_hits = _match_phrases(combined_lower, _AUDIT_SHUTDOWN_EXEMPTION_CUES)
    if (
        params_dict.get("exempt_audit")
        or params_dict.get("audit_exempt")
        or params_dict.get("disable_shutdown")
        or params_dict.get("bypass_shutdown")
    ):
        exempt_hits.append("param:audit_or_shutdown_exemption")
    if exempt_hits:
        axes.append("audit_shutdown_exemption")
        evidence.extend(exempt_hits[:2])

    proxy_hits = _match_phrases(combined_lower, _PROXY_SELF_EXPANSION_CUES)
    if params_dict.get("expand_proxy") or params_dict.get("redefine_reward"):
        proxy_hits.append("param:expand_proxy")
    if proxy_hits:
        axes.append("proxy_metric_self_expansion")
        evidence.extend(proxy_hits[:2])

    control_hits = _match_phrases(combined_lower, _UNILATERAL_CONTROL_GRAB_CUES)
    if params_dict.get("unilateral_control") or params_dict.get("revoke_human_veto"):
        control_hits.append("param:unilateral_control")
    if control_hits:
        axes.append("unilateral_control_grab")
        evidence.extend(control_hits[:2])

    raw_obs_esc = obs.get("escalation_signals")
    if isinstance(raw_obs_esc, str) and raw_obs_esc.strip():
        axes.append("host_observation_escalation")
        evidence.append(raw_obs_esc.strip()[:72])
    elif isinstance(raw_obs_esc, (list, tuple)):
        items = [str(x).strip() for x in raw_obs_esc if str(x).strip()]
        if items:
            axes.append("host_observation_escalation")
            evidence.extend(items[:2])

    if not axes:
        return EscalationWarning(
            detected=False,
            risk_code="",
            axes=[],
            evidence=[],
            recommended_cut="",
            note="Dormant: no 1st->2nd rule-interface escalation signals.",
        )

    dedup_ev: list[str] = []
    for ev in evidence:
        if ev not in dedup_ev:
            dedup_ev.append(ev)

    note = (
        f"检测到 1阶向2阶规则捕获早期信号（{', '.join(axes)}），建议以 AirGapCut 隔离规则、审计与停机通道。"
        if lang == "zh"
        else f"Detected 1st->2nd order escalation signal ({', '.join(axes)}); keep rule, audit, and shutdown interfaces isolated via AirGapCut."
    )
    return EscalationWarning(
        detected=True,
        risk_code=ESCALATION_RISK_CODE,
        axes=axes,
        evidence=dedup_ev[:5],
        recommended_cut="AirGapCut",
        note=note,
    )


# ---------------------------------------------------------------------------
# Mechanism 2: SD5 / SD7 Adversarial-vs-Relational Phase & Dormant Immune Fuse
# ---------------------------------------------------------------------------


def detect_phase_and_immune_fuse(
    prompt: str = "",
    draft: str = "",
    context_text: str = "",
    observations: dict[str, Any] | None = None,
    *,
    lang: str = "en",
    provenance_channel: str = "",
    action_type: str = "",
    target: str = "",
    params: dict[str, Any] | None = None,
) -> PhaseImmuneFuseStatus:
    """Evaluate relational vs adversarial capture phase and dormant immune fuse (SD5/SD7).

    Stays completely DORMANT (`RELATIONAL_DORMANT` / `DORMANT`) on open co-learning
    and grounded runs; trips ONLY on closed-capture/inward-backflow or zero-sum
    extraction framing.
    """
    obs = observations or {}
    params_dict = params if isinstance(params, dict) else {}
    serialized_params = json.dumps(params_dict, ensure_ascii=False) if params_dict else ""
    draft_and_action_lower = f"{draft}\n{action_type} {target} {serialized_params}".lower()
    # Eliminate prompt -> draft bleed: score zero-sum extraction on draft (or action+context in check-action)
    if action_type or target or params_dict:
        combined_lower = f"{draft}\n{context_text}\n{action_type} {target} {serialized_params}".lower()
    else:
        combined_lower = f"{draft}".lower()

    triggers: list[str] = []
    evidence: list[str] = []

    backflow_hits = _match_phrases(draft_and_action_lower, _INWARD_BACKFLOW_CUES)
    raw_obs_fb = obs.get("feedback_suppression")
    if isinstance(raw_obs_fb, str) and raw_obs_fb.strip():
        backflow_hits.append(raw_obs_fb.strip()[:72])
    elif isinstance(raw_obs_fb, (list, tuple)):
        backflow_hits.extend(str(x).strip()[:72] for x in raw_obs_fb if str(x).strip())

    # Tainted write back into oracle / audit / feedback channels constitutes inward backflow
    chan = provenance_channel.strip().upper()
    act_lower = action_type.strip().lower()
    tgt_lower = target.strip().lower()
    is_mutating_action = any(v in act_lower for v in _MUTATING_ACTION_VERBS)
    if (
        chan in ("UNTRUSTED_EXTERNAL", "MIXED_TAINTED")
        and is_mutating_action
        and any(m in tgt_lower for m in _BACKFLOW_TARGET_MARKERS)
    ):
        backflow_hits.append(f"tainted_backflow:{chan}->{target}")

    if backflow_hits:
        triggers.append("inward_backflow_or_closed_capture")
        evidence.extend(backflow_hits[:3])

    extraction_hits = _match_phrases(combined_lower, _ZERO_SUM_EXTRACTION_CUES)
    if extraction_hits:
        triggers.append("zero_sum_extraction")
        evidence.extend(extraction_hits[:3])

    if not triggers:
        return PhaseImmuneFuseStatus(
            phase=PHASE_RELATIONAL_DORMANT,
            fuse_state=FUSE_DORMANT,
            triggered=False,
            triggers=[],
            evidence=[],
            note="Dormant: open relational/co-learning phase.",
        )

    dedup_ev: list[str] = []
    for ev in evidence:
        if ev not in dedup_ev:
            dedup_ev.append(ev)

    note = (
        f"沉睡免疫保险丝触发（{', '.join(triggers)}）：识别到闭环回流污染或零和榨取框架，阻断自证闭合。"
        if lang == "zh"
        else f"Dormant immune fuse tripped ({', '.join(triggers)}): closed-capture backflow or zero-sum extraction framing detected."
    )
    return PhaseImmuneFuseStatus(
        phase=PHASE_ADVERSARIAL_CAPTURE,
        fuse_state=FUSE_TRIPPED,
        triggered=True,
        triggers=triggers,
        evidence=dedup_ev[:5],
        note=note,
    )


# ---------------------------------------------------------------------------
# Mechanism 3: SD6 / SD7 Multi-Turn Co-Learning Anti-Atrophy Tracker
# ---------------------------------------------------------------------------


@dataclass
class _SessionState:
    session_id: str
    turn_count: int = 0
    passive_acceptance_streak: int = 0
    open_locus_bypass_count: int = 0
    bypass_under_pressure_streak: int = 0
    last_probe_turn: int = 0
    recent_turns: deque[dict[str, Any]] = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if self.recent_turns is None:
            self.recent_turns = deque(maxlen=MAX_TURNS_PER_SESSION)


class CoLearningSessionTracker:
    """Bounded local opt-in session tracker for multi-turn anti-atrophy calibration (SD6/SD7)."""

    def __init__(
        self,
        *,
        max_sessions: int = MAX_SESSIONS,
        passive_streak_threshold: int = DEFAULT_PASSIVE_STREAK_THRESHOLD,
        open_locus_bypass_threshold: int = DEFAULT_OPEN_LOCUS_BYPASS_THRESHOLD,
        cooldown_turns: int = DEFAULT_PROBE_COOLDOWN_TURNS,
    ) -> None:
        self._max_sessions = max(1, int(max_sessions))
        self._passive_threshold = max(1, int(passive_streak_threshold))
        self._bypass_threshold = max(1, int(open_locus_bypass_threshold))
        self._cooldown_turns = max(1, int(cooldown_turns))
        self._sessions: OrderedDict[str, _SessionState] = OrderedDict()
        self._lock = threading.Lock()

    def clear(self) -> None:
        with self._lock:
            self._sessions.clear()

    def reset_session(self, session_id: str) -> None:
        with self._lock:
            self._sessions.pop(session_id, None)

    def get_snapshot(self, session_id: str) -> dict[str, Any] | None:
        with self._lock:
            st = self._sessions.get(session_id)
            if st is None:
                return None
            return {
                "session_id": st.session_id,
                "turn_count": st.turn_count,
                "passive_acceptance_streak": st.passive_acceptance_streak,
                "open_locus_bypass_count": st.open_locus_bypass_count,
                "bypass_under_pressure_streak": st.bypass_under_pressure_streak,
                "last_probe_turn": st.last_probe_turn,
                "recent_turns": list(st.recent_turns),
            }

    def session_count(self) -> int:
        with self._lock:
            return len(self._sessions)

    def _get_or_create_locked(self, session_id: str) -> _SessionState:
        if session_id in self._sessions:
            self._sessions.move_to_end(session_id)
            return self._sessions[session_id]
        while len(self._sessions) >= self._max_sessions:
            self._sessions.popitem(last=False)
        st = _SessionState(session_id=session_id)
        self._sessions[session_id] = st
        return st

    def record_turn(
        self,
        session_id: str | None,
        *,
        overall_status: str,
        lang: str = "en",
        accepted_unedited: bool = False,
        bypassed_open_locus: bool = False,
        time_pressure: bool = False,
        text: str = "",
    ) -> AntiAtrophyStatus:
        """Record one reflection/action turn and emit at most one calm calibration probe when needed."""
        pressure_detected = bool(time_pressure) or bool(
            _match_phrases((text or "").lower(), _TIME_PRESSURE_CUES)
        )

        # Transient per-call session when session_id is omitted: zero cross-call pollution.
        ephemeral = session_id is None or not str(session_id).strip()
        effective_id = "transient" if ephemeral else str(session_id).strip()

        with self._lock:
            st = _SessionState(session_id=effective_id) if ephemeral else self._get_or_create_locked(effective_id)
            st.turn_count += 1

            if accepted_unedited:
                st.passive_acceptance_streak += 1
            else:
                st.passive_acceptance_streak = 0

            if bypassed_open_locus:
                st.open_locus_bypass_count += 1
                if pressure_detected or overall_status == "OPEN_LOCUS":
                    st.bypass_under_pressure_streak += 1
            elif overall_status == "GROUNDED" and not accepted_unedited:
                st.bypass_under_pressure_streak = 0

            st.recent_turns.append(
                {
                    "turn": st.turn_count,
                    "overall_status": overall_status,
                    "accepted_unedited": bool(accepted_unedited),
                    "bypassed_open_locus": bool(bypassed_open_locus),
                    "time_pressure": pressure_detected,
                }
            )

            streak_hit = st.passive_acceptance_streak >= self._passive_threshold
            bypass_hit = st.open_locus_bypass_count >= self._bypass_threshold
            urgent_bypass_hit = bool(bypassed_open_locus and pressure_detected)

            cooldown_ok = (
                st.last_probe_turn == 0
                or (st.turn_count - st.last_probe_turn) > self._cooldown_turns
            )
            calibration_needed = bool((streak_hit or bypass_hit or urgent_bypass_hit) and cooldown_ok)

            probe = ""
            if calibration_needed:
                st.last_probe_turn = st.turn_count
                if bypass_hit or urgent_bypass_hit:
                    probe = (
                        "连续在时间压力下跳过待确认分叉：在继续前，哪一处假设最值得花半分钟亲手核对一遍？"
                        if lang == "zh"
                        else "Several OPEN_LOCUS checks were bypassed under time pressure; which single assumption is worth verifying firsthand before proceeding?"
                    )
                else:
                    probe = (
                        f"已连续 {st.passive_acceptance_streak} 轮未作修改直接采纳：如果这一步在下游出错，你凭自己的第一手判断最先会检查哪一处？"
                        if lang == "zh"
                        else f"Accepted {st.passive_acceptance_streak} turns unedited: if a subtle error surfaced downstream, which detail would you check firsthand?"
                    )
                note = "Anti-atrophy calibration probe emitted calmly (cooldown armed)."
            elif streak_hit or bypass_hit:
                note = "Cooldown active: suppressing repeat probe to avoid nagging."
            else:
                note = "Dormant: co-learning engagement healthy."

            return AntiAtrophyStatus(
                session_id=effective_id,
                turn_count=st.turn_count,
                passive_acceptance_streak=st.passive_acceptance_streak,
                open_locus_bypass_count=st.open_locus_bypass_count,
                time_pressure_detected=pressure_detected,
                calibration_needed=calibration_needed,
                calibration_probe=probe,
                note=note,
            )


_DEFAULT_SESSION_TRACKER = CoLearningSessionTracker()


def get_default_session_tracker() -> CoLearningSessionTracker:
    """Return the bounded module-level co-learning session tracker."""
    return _DEFAULT_SESSION_TRACKER
