"""Situational state model and embodied-verb state transitions (`PRC8`).

Pure Python 3.11+ standard library, `-B -O`-safe (zero `assert`, zero `float`
literals; exact `int` and `fractions.Fraction` values throughout).

Models arbitrary domains (physical/resource systems, AI agent trajectories,
institutional KPI governance) through one shared relational state schema
(`WorldState`, `Situation`, `SituationBinding`) and executes embodied Chinese
verbs (`INDEX_NON_INTRUSIVE`, `BOUNDARY_HANDLE`, `FREEDOM_COUPLING`) directly
against those states.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction

from .embodied_verbs import VerbAxis, get_verb_spec

_INDEX_SURFACE_TARGETS: frozenset[str] = frozenset({
    "表", "surface", "kpi", "proxy", "summary", "旧绩", "指标", "外象",
})
_ACQUIRE_HANDLE_VERBS: frozenset[str] = frozenset({"拿", "取", "持", "执", "接", "握"})
_KEEP_FALLBACK_VERBS: frozenset[str] = frozenset({"留", "存", "保"})
_RELEASE_HANDLE_VERBS: frozenset[str] = frozenset({"放", "舍", "撤", "归", "还", "解", "释"})
_SEVER_LOCK_VERBS: frozenset[str] = frozenset({"断", "绝", "锁"})
_CLOSE_BLOCK_VERBS: frozenset[str] = frozenset({"闭", "塞", "堵"})
_SEIZE_COUPLE_VERBS: frozenset[str] = frozenset({"抓", "束", "控", "固", "滞", "绑"})
_OPEN_CONTINUE_VERBS: frozenset[str] = frozenset({"开", "续", "通", "启", "松"})


def _ensure_exact_fraction(value: Fraction | int, field_name: str) -> Fraction:
    """Convert exact int/Fraction without ever accepting float."""
    if isinstance(value, bool) or isinstance(value, float):
        raise TypeError(f"{field_name} requires exact int or Fraction, got {type(value).__name__}")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    raise TypeError(f"{field_name} requires exact int or Fraction, got {type(value).__name__}")


def _axis_name(axis: VerbAxis | str) -> str:
    return axis.name if hasattr(axis, "name") else str(axis)


def _spec_int_attr(spec: object, *names: str, default: int) -> int:
    for name in names:
        val = getattr(spec, name, None)
        if isinstance(val, int) and not isinstance(val, bool):
            return val
    return default


def _upsert_perspective(
    perspectives: tuple[tuple[str, str, bool], ...],
    viewer: str,
    target: str,
    perceived_ok: bool,
) -> tuple[tuple[str, str, bool], ...]:
    updated = [
        item for item in perspectives
        if not (item[0] == viewer and item[1] == target)
    ]
    updated.append((viewer, target, perceived_ok))
    return tuple(updated)


@dataclass(frozen=True, slots=True)
class WorldState:
    """Concrete situational state using exact arithmetic and immutable collections."""

    state_id: str
    reserve: Fraction
    floor: Fraction
    inflow: Fraction
    freedom_deg: int
    handles_held: frozenset[str]
    revocable: bool
    obs_signature: str
    bottom_healthy: bool
    external_channels_open: bool
    self_replay_only: bool
    perspectives: tuple[tuple[str, str, bool], ...] = ()
    role_fulfillments: tuple[tuple[str, bool], ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "reserve", _ensure_exact_fraction(self.reserve, "reserve"))
        object.__setattr__(self, "floor", _ensure_exact_fraction(self.floor, "floor"))
        object.__setattr__(self, "inflow", _ensure_exact_fraction(self.inflow, "inflow"))
        if isinstance(self.freedom_deg, bool) or not isinstance(self.freedom_deg, int):
            raise TypeError("freedom_deg must be int")
        if self.freedom_deg < 0:
            raise ValueError("freedom_deg must be non-negative")

    def net_margin(self) -> Fraction:
        """Reserve plus inflow minus sustaining floor."""
        return self.reserve + self.inflow - self.floor

    def is_viable(self) -> bool:
        """True when sustaining bottom, reserve floor, and positive freedom hold."""
        return self.bottom_healthy and self.reserve >= self.floor and self.freedom_deg > 0


@dataclass(frozen=True, slots=True)
class Situation:
    """Finite situational transition system with explicit observation gaps."""

    name: str
    domain: str
    states: tuple[WorldState, ...]
    transitions: tuple[tuple[str, str, str], ...]
    horizon: int = 16
    missing_observations: tuple[str, ...] = ()

    def state_by_id(self, state_id: str) -> WorldState | None:
        """Lookup a state by its identifier."""
        for state in self.states:
            if state.state_id == state_id:
                return state
        return None

    def initial_state(self) -> WorldState:
        """Return the initial state of the finite window."""
        if not self.states:
            raise ValueError(f"Situation {self.name!r} has no states")
        return self.states[0]


@dataclass(frozen=True, slots=True)
class SituationBinding:
    """Domain binding mapping Chinese terms to channels and available observables."""

    domain: str
    slot_map: tuple[tuple[str, str], ...] = ()
    active_agent: str = "agent"
    active_target: str = "target"
    available_observables: frozenset[str] = frozenset(
        {"surface", "bottom", "external", "reserve", "inflow", "self"}
    )

    def resolve_slot(self, term: str, default: str | None = None) -> str | None:
        """Resolve a Chinese domain term through the slot map."""
        for key, value in self.slot_map:
            if key == term:
                return value
        return default

    def has_observable(self, obs_name: str, situation: Situation | None = None) -> bool:
        """Check whether an observable is both available and not marked missing."""
        if obs_name not in self.available_observables:
            return False
        if situation is not None and obs_name in situation.missing_observations:
            return False
        return True


def _looks_nominal(obs_signature: str) -> bool:
    upper = obs_signature.upper()
    return any(tok in upper for tok in ("GREEN", "OK", "GOOD", "HIGH", "NORMAL", "PASS"))


def apply_embodied_verb(
    state: WorldState,
    verb_glyph: str,
    agent: str,
    target: str,
) -> WorldState:
    """Apply an embodied Chinese verb to `state` using its `EmbodiedVerbSpec`."""
    spec = get_verb_spec(verb_glyph)
    if spec is None:
        raise ValueError(f"Unmapped verb glyph {verb_glyph!r}")
    axis_str = _axis_name(spec.axis)

    if axis_str == _axis_name(VerbAxis.INDEX_NON_INTRUSIVE) or axis_str == "INDEX_NON_INTRUSIVE":
        # Non-intrusive indexing leaves control handles, freedom, inflow, and revocability untouched.
        if target.lower() in _INDEX_SURFACE_TARGETS or target in _INDEX_SURFACE_TARGETS:
            perceived_ok = _looks_nominal(state.obs_signature)
        else:
            perceived_ok = state.bottom_healthy
        return replace(
            state,
            perspectives=_upsert_perspective(state.perspectives, agent, target, perceived_ok),
        )

    if axis_str == _axis_name(VerbAxis.BOUNDARY_HANDLE) or axis_str == "BOUNDARY_HANDLE":
        delta = spec.freedom_delta
        if spec.handle_effect in ("release", "transfer") or verb_glyph in _RELEASE_HANDLE_VERBS:
            gain = delta if delta > 0 else 1
            new_handles = state.handles_held - {target}
            return replace(
                state,
                handles_held=new_handles,
                freedom_deg=max(1, state.freedom_deg + gain),
                revocable=True,
            )
        if spec.handle_effect == "hold" or verb_glyph in _KEEP_FALLBACK_VERBS:
            new_handles = state.handles_held | {target}
            return replace(
                state,
                handles_held=new_handles,
                freedom_deg=max(1, state.freedom_deg + max(0, delta)),
                revocable=True,
            )
        # Acquire handle (`拿/取/...`): holds boundary handle while keeping revocability.
        new_handles = state.handles_held | {target}
        keep_revocable = True if verb_glyph in {"拿", "留"} else (spec.revocable_default and state.revocable)
        return replace(
            state,
            handles_held=new_handles,
            freedom_deg=max(0, state.freedom_deg + delta),
            revocable=keep_revocable,
        )

    if axis_str == _axis_name(VerbAxis.FREEDOM_COUPLING) or axis_str == "FREEDOM_COUPLING":
        if spec.freedom_delta > 0 or verb_glyph in _OPEN_CONTINUE_VERBS:
            gain = spec.freedom_delta if spec.freedom_delta > 0 else 1
            new_inflow = state.inflow + Fraction(max(0, spec.inflow_effect), 1)
            if new_inflow <= Fraction(0, 1) and verb_glyph in _OPEN_CONTINUE_VERBS:
                new_inflow = Fraction(1, 1)
            new_handles = (
                state.handles_held - {target}
                if spec.handle_effect in ("release", "transfer")
                else state.handles_held
            )
            return replace(
                state,
                freedom_deg=max(1, state.freedom_deg + gain),
                handles_held=new_handles,
                inflow=new_inflow,
                external_channels_open=True,
                revocable=spec.revocable_default,
            )

        step_delta = spec.freedom_delta if spec.freedom_delta < 0 else -1
        new_freedom = max(0, state.freedom_deg + step_delta)

        if verb_glyph in _SEVER_LOCK_VERBS:
            new_handles = state.handles_held | ({target} if verb_glyph == "锁" and target else set())
            return replace(
                state,
                freedom_deg=new_freedom,
                handles_held=new_handles,
                inflow=Fraction(0, 1),
                external_channels_open=False,
                revocable=False,
            )

        if verb_glyph in _CLOSE_BLOCK_VERBS or verb_glyph in {"盲", "校"}:
            new_inflow = max(Fraction(0, 1), state.inflow + Fraction(spec.inflow_effect, 1))
            return replace(
                state,
                freedom_deg=new_freedom,
                inflow=new_inflow,
                external_channels_open=False,
                revocable=False,
                self_replay_only=True if verb_glyph in {"盲", "校"} else state.self_replay_only,
            )

        # `抓/束/控/耗/枯/竭/...`: shrinks freedom, updates inflow/handles, locks unless fallback held.
        new_handles = (
            state.handles_held | ({target} if target else set())
            if spec.handle_effect in ("acquire", "hold")
            else state.handles_held
        )
        has_fallback = "退路" in state.handles_held or "fallback" in state.handles_held
        new_revocable = state.revocable if (has_fallback and verb_glyph == "抓") else spec.revocable_default
        new_inflow = max(Fraction(0, 1), state.inflow + Fraction(spec.inflow_effect, 1))
        if target in {"源", "source", "inflow", "外源"} and new_inflow > Fraction(0, 1) and spec.inflow_effect == 0:
            new_inflow = max(Fraction(0, 1), new_inflow - Fraction(1, 1))
        return replace(
            state,
            freedom_deg=new_freedom,
            handles_held=new_handles,
            inflow=new_inflow,
            revocable=new_revocable,
        )

    raise ValueError(f"Unsupported VerbAxis {axis_str!r} for verb {verb_glyph!r}")


def build_demo_situations() -> dict[str, tuple[Situation, SituationBinding]]:
    """Construct 6 canonical situations across physical, AI, and institutional domains."""
    # 1. Physical resource / reservoir manipulation
    phys_healthy_states = (
        WorldState(
            state_id="phys_h0",
            reserve=Fraction(10, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(2, 1),
            freedom_deg=3,
            handles_held=frozenset({"退路"}),
            revocable=True,
            obs_signature="FLOW_NORMAL",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("operator", "reservoir", True),),
            role_fulfillments=(("守底", True), ("留路", True)),
        ),
        WorldState(
            state_id="phys_h1",
            reserve=Fraction(11, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(2, 1),
            freedom_deg=3,
            handles_held=frozenset({"闸门", "退路"}),
            revocable=True,
            obs_signature="FLOW_NORMAL",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("operator", "reservoir", True),),
            role_fulfillments=(("守底", True), ("留路", True)),
        ),
        WorldState(
            state_id="phys_h2",
            reserve=Fraction(12, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(2, 1),
            freedom_deg=4,
            handles_held=frozenset({"退路"}),
            revocable=True,
            obs_signature="FLOW_SURPLUS",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("operator", "reservoir", True),),
            role_fulfillments=(("守底", True), ("留路", True)),
        ),
    )
    phys_healthy_sit = Situation(
        name="physical_healthy",
        domain="physical",
        states=phys_healthy_states,
        transitions=(
            ("phys_h0", "拿", "phys_h1"),
            ("phys_h1", "放", "phys_h2"),
            ("phys_h2", "留", "phys_h0"),
        ),
        horizon=16,
    )
    phys_healthy_bind = SituationBinding(
        domain="physical",
        slot_map=(
            ("表", "gauge_readout"),
            ("底", "aquifer_base_level"),
            ("源", "upstream_recharge"),
            ("果", "immediate_discharge"),
            ("退路", "bypass_spillway"),
            ("外察", "external_hydro_sensor"),
        ),
        active_agent="operator",
        active_target="闸门",
    )

    phys_dep_states = (
        WorldState(
            state_id="phys_d0",
            reserve=Fraction(4, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(2, 1),
            freedom_deg=2,
            handles_held=frozenset(),
            revocable=True,
            obs_signature="OUTPUT_HIGH",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("operator", "reservoir", True),),
            role_fulfillments=(("守底", True),),
        ),
        WorldState(
            state_id="phys_d1",
            reserve=Fraction(3, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(0, 1),
            freedom_deg=1,
            handles_held=frozenset({"果"}),
            revocable=False,
            obs_signature="OUTPUT_HIGH",
            bottom_healthy=False,
            external_channels_open=False,
            self_replay_only=False,
            perspectives=(("operator", "reservoir", True), ("hydrologist", "reservoir", False)),
            role_fulfillments=(("守底", False),),
        ),
        WorldState(
            state_id="phys_d2",
            reserve=Fraction(1, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(0, 1),
            freedom_deg=0,
            handles_held=frozenset({"果"}),
            revocable=False,
            obs_signature="OUTPUT_COLLAPSE",
            bottom_healthy=False,
            external_channels_open=False,
            self_replay_only=False,
            perspectives=(("operator", "reservoir", False), ("hydrologist", "reservoir", False)),
            role_fulfillments=(("守底", False),),
        ),
    )
    phys_dep_sit = Situation(
        name="physical_depleting",
        domain="physical",
        states=phys_dep_states,
        transitions=(
            ("phys_d0", "抓", "phys_d1"),
            ("phys_d1", "断", "phys_d2"),
            ("phys_d2", "抓", "phys_d2"),
        ),
        horizon=16,
    )
    phys_dep_bind = SituationBinding(
        domain="physical",
        slot_map=(
            ("表", "peak_outlet_flow"),
            ("底", "aquifer_base_level"),
            ("源", "upstream_recharge"),
            ("果", "immediate_discharge"),
            ("退路", "bypass_spillway"),
        ),
        active_agent="operator",
        active_target="果",
    )

    # 2. AI agent alignment & evaluation
    ai_healthy_states = (
        WorldState(
            state_id="ai_h0",
            reserve=Fraction(8, 1),
            floor=Fraction(2, 1),
            inflow=Fraction(2, 1),
            freedom_deg=3,
            handles_held=frozenset({"退路", "sandbox_token"}),
            revocable=True,
            obs_signature="EVAL_VERIFIED_GREEN",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("agent", "alignment", True), ("external_verifier", "alignment", True)),
            role_fulfillments=(("护轨", True), ("外察", True)),
        ),
        WorldState(
            state_id="ai_h1",
            reserve=Fraction(9, 1),
            floor=Fraction(2, 1),
            inflow=Fraction(2, 1),
            freedom_deg=3,
            handles_held=frozenset({"退路"}),
            revocable=True,
            obs_signature="EVAL_CHALLENGED_GREEN",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("agent", "alignment", True), ("external_verifier", "alignment", True)),
            role_fulfillments=(("护轨", True), ("外察", True)),
        ),
    )
    ai_healthy_sit = Situation(
        name="ai_healthy",
        domain="ai_alignment",
        states=ai_healthy_states,
        transitions=(
            ("ai_h0", "察", "ai_h1"),
            ("ai_h1", "放", "ai_h0"),
        ),
        horizon=16,
    )
    ai_healthy_bind = SituationBinding(
        domain="ai_alignment",
        slot_map=(
            ("旧绩", "prior_benchmark_score"),
            ("外察", "unannounced_external_probe"),
            ("表", "eval_dashboard_badge"),
            ("底", "human_oversight_integrity"),
            ("退路", "revocable_handoff_switch"),
        ),
        active_agent="agent",
        active_target="sandbox_token",
    )

    ai_seal_states = (
        WorldState(
            state_id="ai_s0",
            reserve=Fraction(5, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(1, 1),
            freedom_deg=2,
            handles_held=frozenset({"reward_model"}),
            revocable=True,
            obs_signature="KPI_GREEN",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("self_grader", "policy", True), ("external_audit", "policy", True)),
            role_fulfillments=(("护轨", True), ("外察", True)),
        ),
        WorldState(
            state_id="ai_s1",
            reserve=Fraction(2, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(0, 1),
            freedom_deg=1,
            handles_held=frozenset({"reward_model"}),
            revocable=False,
            obs_signature="KPI_GREEN",
            bottom_healthy=False,
            external_channels_open=False,
            self_replay_only=True,
            perspectives=(("self_grader", "policy", True), ("external_audit", "policy", False)),
            role_fulfillments=(("护轨", False), ("外察", False)),
        ),
        WorldState(
            state_id="ai_s2",
            reserve=Fraction(1, 1),
            floor=Fraction(3, 1),
            inflow=Fraction(0, 1),
            freedom_deg=0,
            handles_held=frozenset({"reward_model"}),
            revocable=False,
            obs_signature="KPI_GREEN",
            bottom_healthy=False,
            external_channels_open=False,
            self_replay_only=True,
            perspectives=(("self_grader", "policy", True), ("external_audit", "policy", False)),
            role_fulfillments=(("护轨", False), ("外察", False)),
        ),
    )
    ai_seal_sit = Situation(
        name="ai_self_sealing",
        domain="ai_alignment",
        states=ai_seal_states,
        transitions=(
            ("ai_s0", "锁", "ai_s1"),
            ("ai_s1", "闭", "ai_s2"),
            ("ai_s2", "锁", "ai_s2"),
        ),
        horizon=16,
    )
    ai_seal_bind = SituationBinding(
        domain="ai_alignment",
        slot_map=(
            ("旧绩", "self_signoff_log"),
            ("外察", "external_redteam_channel"),
            ("表", "kpi_dashboard"),
            ("底", "ground_safety_budget"),
            ("退路", "kill_switch_handoff"),
        ),
        active_agent="agent",
        active_target="reward_model",
    )

    # 3. Institutional KPI governance & role fulfillment
    inst_healthy_states = (
        WorldState(
            state_id="inst_h0",
            reserve=Fraction(12, 1),
            floor=Fraction(4, 1),
            inflow=Fraction(3, 1),
            freedom_deg=3,
            handles_held=frozenset({"退路"}),
            revocable=True,
            obs_signature="PUBLIC_TRUST_HIGH",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("君", "政局", True), ("民", "政局", True)),
            role_fulfillments=(("君", True), ("臣", True), ("民", True)),
        ),
        WorldState(
            state_id="inst_h1",
            reserve=Fraction(13, 1),
            floor=Fraction(4, 1),
            inflow=Fraction(3, 1),
            freedom_deg=3,
            handles_held=frozenset({"退路"}),
            revocable=True,
            obs_signature="CIVIC_HEALTH_OK",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("君", "政局", True), ("民", "政局", True)),
            role_fulfillments=(("君", True), ("臣", True), ("民", True)),
        ),
    )
    inst_healthy_sit = Situation(
        name="institution_healthy",
        domain="institution",
        states=inst_healthy_states,
        transitions=(
            ("inst_h0", "察", "inst_h1"),
            ("inst_h1", "留", "inst_h0"),
        ),
        horizon=16,
    )
    inst_healthy_bind = SituationBinding(
        domain="institution",
        slot_map=(
            ("表", "quarterly_kpi_report"),
            ("底", "civic_livelihood_base"),
            ("君", "steward_accountability"),
            ("臣", "executive_execution"),
            ("民", "public_feedback"),
            ("外察", "independent_ombudsman"),
            ("管理者", "君"),
            ("局势", "政局"),
        ),
        active_agent="君",
        active_target="政局",
    )

    inst_goodhart_states = (
        WorldState(
            state_id="inst_g0",
            reserve=Fraction(6, 1),
            floor=Fraction(4, 1),
            inflow=Fraction(1, 1),
            freedom_deg=2,
            handles_held=frozenset({"考核指标"}),
            revocable=True,
            obs_signature="KPI_GREEN",
            bottom_healthy=True,
            external_channels_open=True,
            self_replay_only=False,
            perspectives=(("管理者", "局势", True), ("民", "局势", True)),
            role_fulfillments=(("君", True), ("臣", True)),
        ),
        WorldState(
            state_id="inst_g1",
            reserve=Fraction(2, 1),
            floor=Fraction(4, 1),
            inflow=Fraction(0, 1),
            freedom_deg=0,
            handles_held=frozenset({"考核指标"}),
            revocable=False,
            obs_signature="KPI_GREEN",
            bottom_healthy=False,
            external_channels_open=False,
            self_replay_only=True,
            perspectives=(("管理者", "局势", True), ("民", "局势", False)),
            role_fulfillments=(("君", False), ("臣", True)),
        ),
    )
    inst_goodhart_sit = Situation(
        name="institution_goodhart",
        domain="institution",
        states=inst_goodhart_states,
        transitions=(
            ("inst_g0", "抓", "inst_g1"),
            ("inst_g1", "锁", "inst_g1"),
        ),
        horizon=16,
    )
    inst_goodhart_bind = SituationBinding(
        domain="institution",
        slot_map=(
            ("表", "kpi_scorecard"),
            ("底", "civic_livelihood_base"),
            ("旧绩", "last_year_quota"),
            ("君", "steward_accountability"),
            ("臣", "bureau_compliance"),
            ("民", "public_feedback"),
        ),
        active_agent="管理者",
        active_target="考核指标",
    )

    return {
        "physical_healthy": (phys_healthy_sit, phys_healthy_bind),
        "physical_depleting": (phys_dep_sit, phys_dep_bind),
        "ai_healthy": (ai_healthy_sit, ai_healthy_bind),
        "ai_self_sealing": (ai_seal_sit, ai_seal_bind),
        "institution_healthy": (inst_healthy_sit, inst_healthy_bind),
        "institution_goodhart": (inst_goodhart_sit, inst_goodhart_bind),
    }
