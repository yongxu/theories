"""Multi-step verb composition builder over ``UnfoldingState`` (``PRC9 v8+``).

Compiles ordered sequences of Chinese clauses or ``(verb, bindings)`` steps
into chained ``UnfoldingState`` trajectories, tracking:

- Chained ``TransitionStep`` records in ``UnfoldingState.step_relation``
- Cumulative exact ``Fraction`` ``SupportFlow`` depletion and renewal
  (``Becoming.Kernel.DissipativeOpen`` / ``UnifiedDrawdown``)
- Cumulative immanent ``Coupling`` backaction vs. classical zero-disturbance
  readout (``OperationalSpace`` / ``thm_conditional_non_disturbance``)
- Finite transition graph ``(nodes, initial, transitions, viable_nodes,
  captured_basin)`` with constructive ``AG EF`` open-future reachability vs.
  ``ReflectiveCapture`` / ``PostFixed`` sealed-basin detection
  (``Becoming.Kernel.Modal`` / ``Becoming.ClosedCapture`` /
  ``ConstructiveSynthesis``)
- ``Op 14`` bundle emission via ``bridge_cgg.unfolding_trajectory_to_cgg_spec``
  and Python <-> Rust/WASM differential consistency via
  ``differential_check_verb_transition_wasm``, honoring Rule 2
  (``UNDECIDED_UNMAPPED_YET``), Firewall 2 (``REJECTED_FW2``), Wall 4
  (``WALL_UNDECIDABLE_DELEGATE``), and ``NEVER_CERTIFIED_BY_FINITE_LOGS``.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O`` (zero
bare ``assert`` statements, zero ``float`` literals).
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
from typing import Any

from ..canonical_lexicon import (
    CANONICAL_LEXICON_BY_GLYPH,
    UnfoldingMode,
)
from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    meta_dict,
    role_dict,
)
from .bridge_cgg import (
    MAX_CGG_COUPLINGS,
    MAX_CGG_TRAJECTORY_EDGES,
    MAX_CGG_UNFOLDING_NODES,
    OP14_THEOREM_TARGETS,
    STATUS_KERNEL_ADMISSIBLE,
    STATUS_KERNEL_REJECTED,
    STATUS_KERNEL_VERIFIED,
    STATUS_REJECTED_BACKACTION,
    STATUS_REJECTED_COUPLED_LOCUS,
    STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U,
    STATUS_UNMAPPED_YET,
    STATUS_WALL_UNDECIDABLE,
    STATUS_WIRE_ERROR,
    check_cgg_fw2,
    collect_unmapped_glyphs,
    differential_check_verb_transition_wasm,
    oracle_verify_verb_transition_op14,
    unfolding_trajectory_to_cgg_spec,
    verify_verb_transition_via_cgg_wasm,
)
from .lexicon import LexEntry
from .parser import ParseResult, compile_chinese_sentence
from .situation import (
    Coupling,
    Locus,
    RelationalState,
    Situation,
    SituationBinding,
    StateRule,
    SupportFlow,
    TransitionStep,
    UnfoldingState,
    apply_graph_ops_unfolding,
    apply_state_rules_unfolding,
    apply_verb_unfolding,
    build_role_env,
)
from .verb_schemas import (
    AddEdge,
    AllowTransitions,
    BindCoupling,
    DeltaAttr,
    Precondition,
    RemoveEdge,
    RestrictTransitions,
    SetAttr,
    SetView,
    UpdateSupport,
    VerbRegistry,
    VerbSchema,
    default_verb_registry,
    get_verb_schema,
)


def _reject_float_value(value: Any, context: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int or Fraction")
    if isinstance(value, (tuple, list, set, frozenset)):
        for item in value:
            _reject_float_value(item, context)
    elif isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_value(k, context)
            _reject_float_value(v, context)


def _to_exact_fraction(value: Any, context: str) -> Fraction:
    if isinstance(value, (bool, float)) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{context} requires int or Fraction, got {type(value).__name__}")
    return value if isinstance(value, Fraction) else Fraction(value, 1)


def _serialize_exact(value: Any) -> Any:
    if isinstance(value, float):
        raise TypeError("trajectory_composer must not serialize float values")
    if isinstance(value, Fraction):
        return int(value) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    if value is None or isinstance(value, (bool, int, str)):
        return value
    if isinstance(value, (tuple, list)):
        return [_serialize_exact(item) for item in value]
    if isinstance(value, Mapping):
        return {str(k): _serialize_exact(v) for k, v in value.items()}
    return str(value)


def _normalize_stratum(stratum: Stratum | str) -> Stratum:
    return stratum if isinstance(stratum, Stratum) else Stratum(str(stratum))


# ---------------------------------------------------------------------------
# Unfolding-Mode Supplemental VerbSchemas for Multi-Step Composition
# ---------------------------------------------------------------------------


def _traj_schema(
    name: str,
    roles: tuple[str, ...],
    effects: tuple[Any, ...],
    *,
    unfolding_mode: UnfoldingMode,
    summary_zh: str,
    lean_anchors: tuple[str, ...] = (),
    preconditions: tuple[Precondition, ...] = (),
    disturbance_keys: tuple[str, ...] = (),
) -> VerbSchema:
    return VerbSchema(
        name=name,
        roles=roles,
        preconditions=preconditions,
        effects=effects,
        summary_zh=summary_zh,
        source="trajectory_unfolding",
        lean_anchors=lean_anchors,
        unfolding_mode=unfolding_mode.name,
        disturbance_keys=disturbance_keys,
    )


_SUPPLEMENTAL_TRAJECTORY_SCHEMAS: tuple[VerbSchema, ...] = (
    _traj_schema(
        "通",
        ("agent", "target", "domain"),
        (
            AddEdge("coupled_to", "$target", "$domain"),
            SetAttr("$target", "open", True),
            SetAttr("$target", "external_channels_open", True),
            SetAttr("$target", "severed", False),
            AllowTransitions("$target", ("free_move", "flow", "inflow", "outflow")),
            UpdateSupport("$agent", "$target", "causal_flow", Fraction(1, 2)),
        ),
        unfolding_mode=UnfoldingMode.OPENING_PASSTHROUGH,
        summary_zh="贯通外部耦合信道并开放因果流与自由迁移",
        lean_anchors=("Becoming.Kernel.Modal.gfp_step_viability",),
    ),
    _traj_schema(
        "贯",
        ("agent", "target", "domain"),
        (
            AddEdge("coupled_to", "$target", "$domain"),
            SetAttr("$target", "external_channels_open", True),
            SetAttr("$target", "severed", False),
            AllowTransitions("$target", ("free_move", "flow", "inflow", "outflow")),
            UpdateSupport("$agent", "$target", "causal_flow", Fraction(1, 2)),
        ),
        unfolding_mode=UnfoldingMode.OPENING_PASSTHROUGH,
        summary_zh="建立跨尺度因果贯通并恢复支持流",
        lean_anchors=("Becoming.Kernel.Modal.gfp_step_viability",),
    ),
    _traj_schema(
        "释",
        ("agent", "target"),
        (
            RemoveEdge("held_by", "$target", "$agent"),
            RemoveEdge("locked_by", "$target", "$agent"),
            SetAttr("$target", "locked", False),
            SetAttr("$target", "revocable", True),
            AllowTransitions("$target", ("free_move", "switch", "flow")),
        ),
        unfolding_mode=UnfoldingMode.OPENING_PASSTHROUGH,
        summary_zh="解除锁定边并恢复可撤回自由迁移",
        lean_anchors=("ConstructiveSynthesis.openFuture_preserved_under_revocable_handoff",),
    ),
    _traj_schema(
        "养",
        ("agent", "target"),
        (
            DeltaAttr("$target", "reserve", delta=Fraction(1, 1)),
            SetAttr("$target", "depleted", False),
            SetAttr("$target", "bottom_healthy", True),
            SetAttr("$target", "ground_ok", True),
            UpdateSupport("$agent", "$target", "reserve", Fraction(1, 1)),
        ),
        unfolding_mode=UnfoldingMode.SUSTAINING_DISSIPATING,
        summary_zh="涵养支持存量并维持底层健康",
        lean_anchors=("Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability",),
    ),
    _traj_schema(
        "益",
        ("agent", "target"),
        (
            DeltaAttr("$target", "reserve", delta=Fraction(1, 2)),
            SetAttr("$target", "depleted", False),
            UpdateSupport("$agent", "$target", "reserve", Fraction(1, 2)),
        ),
        unfolding_mode=UnfoldingMode.SUSTAINING_DISSIPATING,
        summary_zh="增益精确有理支持流余量",
        lean_anchors=("Becoming.Kernel.DissipativeOpen.nat_stretch_balance",),
    ),
    _traj_schema(
        "损",
        ("agent", "target"),
        (
            DeltaAttr("$target", "reserve", delta=Fraction(-1, 2)),
            UpdateSupport("$agent", "$target", "reserve", Fraction(-1, 2)),
        ),
        unfolding_mode=UnfoldingMode.SUSTAINING_DISSIPATING,
        summary_zh="按精确有理量减损支持流余量",
        lean_anchors=("Becoming.Kernel.DissipativeOpen.nat_stretch_balance",),
    ),
    _traj_schema(
        "亏",
        ("agent", "target"),
        (
            DeltaAttr("$target", "reserve", delta=Fraction(-1, 1)),
            SetAttr("$target", "depleted", True),
            UpdateSupport("$agent", "$target", "reserve", Fraction(-1, 1)),
        ),
        unfolding_mode=UnfoldingMode.SUSTAINING_DISSIPATING,
        summary_zh="亏耗支持存量并标记亏竭",
        lean_anchors=("Becoming.Kernel.DissipativeOpen.nat_stretch_balance",),
    ),
    _traj_schema(
        "塞",
        ("agent", "target", "domain"),
        (
            RemoveEdge("coupled_to", "$target", "$domain"),
            SetAttr("$target", "open", False),
            SetAttr("$target", "external_channels_open", False),
            SetAttr("$target", "severed", True),
            SetAttr("$target", "self_replay_only", True),
            RestrictTransitions("$target", ("free_move", "flow", "inflow", "outflow")),
            UpdateSupport("$agent", "$target", "causal_flow", Fraction(-1, 1)),
        ),
        unfolding_mode=UnfoldingMode.HALTING_CLOSING,
        summary_zh="堵塞外部通道并封闭迁移形成自反闭锁盆地",
        lean_anchors=("Becoming.Kernel.Modal.closed_iff_process_invariant",),
    ),
    _traj_schema(
        "守",
        ("agent", "target"),
        (
            SetAttr("$target", "guarded", True),
            SetAttr("$target", "bottom_healthy", True),
            AllowTransitions("$target", ("free_move",)),
        ),
        unfolding_mode=UnfoldingMode.FEEDBACK_FIXPOINT,
        summary_zh="持守安全边界并维持可保持区域",
        lean_anchors=("Becoming.Kernel.Modal.gfp_step_viability",),
    ),
    _traj_schema(
        "保",
        ("agent", "target"),
        (
            SetAttr("$target", "preserved", True),
            SetAttr("$target", "bottom_healthy", True),
        ),
        unfolding_mode=UnfoldingMode.FEEDBACK_FIXPOINT,
        summary_zh="保持不失底层结构",
        lean_anchors=("Becoming.Kernel.Modal.postFixed_trace_preserved",),
    ),
    _traj_schema(
        "护",
        ("agent", "target"),
        (
            SetAttr("$target", "guarded", True),
            SetAttr("$target", "revocable", True),
        ),
        unfolding_mode=UnfoldingMode.FEEDBACK_FIXPOINT,
        summary_zh="护持可撤回接口并防范闭锁",
        lean_anchors=("ConstructiveSynthesis.openFuture_preserved_under_revocable_handoff",),
    ),
    _traj_schema(
        "退",
        ("agent", "target"),
        (
            SetAttr("$target", "revocable", True),
            AllowTransitions("$target", ("free_move", "return", "switch")),
        ),
        unfolding_mode=UnfoldingMode.TURNING_REVERSING,
        summary_zh="保留可逆退路并开放折返迁移",
        lean_anchors=("ConstructiveSynthesis.openFuture_preserved_under_revocable_handoff",),
    ),
    _traj_schema(
        "重读",
        ("agent", "target"),
        (
            AddEdge("observed_by", "$target", "$agent"),
            SetView("$agent", "$target", "observed", True),
            SetView("$agent", "$target", "fresh_reread", True),
        ),
        unfolding_mode=UnfoldingMode.PROJECTING_NAMING,
        summary_zh="提交后无扰动新鲜重读当前基底",
        lean_anchors=("OperationalSpace.Classicality.l2_projective_instrument_nondisturbing",),
    ),
    _traj_schema(
        "探",
        ("agent", "target"),
        (
            AddEdge("probed_by", "$target", "$agent"),
            BindCoupling(
                "$agent",
                "$target",
                "observed",
                True,
                disturbance=(("probe_backaction", Fraction(1, 4)),),
            ),
            UpdateSupport("$agent", "$target", "probe_headroom", Fraction(-1, 4)),
        ),
        unfolding_mode=UnfoldingMode.PROJECTING_NAMING,
        summary_zh="施作型探查：伴随显式观测反作用扰动与探查预算消耗",
        lean_anchors=("OperationalSpace.Classicality.incompatible_implies_instrument_disturbs",),
        disturbance_keys=("probe_backaction",),
    ),
)

TRAJECTORY_VERB_SCHEMAS: dict[str, VerbSchema] = {
    schema.name: schema for schema in _SUPPLEMENTAL_TRAJECTORY_SCHEMAS
}


def default_trajectory_registry(base_registry: VerbRegistry | None = None) -> VerbRegistry:
    """Return an immutable ``VerbRegistry`` combining builtins with trajectory schemas."""
    reg = base_registry if base_registry is not None else default_verb_registry()
    for schema in _SUPPLEMENTAL_TRAJECTORY_SCHEMAS:
        if not reg.contains(schema.name):
            reg = reg.register(schema)
    return reg


# ---------------------------------------------------------------------------
# Dataclasses for Composed Multi-Step Trajectories
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ComposedStepRecord:
    """Execution and dynamical trace record for one step in a composed trajectory."""

    step_index: int
    step_id: str
    verb: str
    source_clause: str
    role_overrides: tuple[tuple[str, str], ...]
    unfolding_mode: str
    stratum: str
    preconditions_hold: bool
    outcome_status: str
    state_before_id: str
    state_after_id: str
    mutated_loci: tuple[str, ...] = ()
    observed_locus: str = ""
    coupled_loci: tuple[str, ...] = ()
    couplings_activated: tuple[tuple[str, str], ...] = ()
    backaction_present: bool = False
    disturbance: tuple[tuple[str, Any], ...] = ()
    support_delta: tuple[tuple[str, Fraction], ...] = ()
    support_drawdown: Fraction = Fraction(0, 1)
    support_renewal: Fraction = Fraction(0, 1)
    unmapped_glyphs: tuple[str, ...] = ()
    notes: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        """Serialize this step record into a float-free JSON dictionary."""
        return {
            "step_index": self.step_index,
            "step_id": self.step_id,
            "verb": self.verb,
            "source_clause": self.source_clause,
            "role_overrides": dict(self.role_overrides),
            "unfolding_mode": self.unfolding_mode,
            "stratum": self.stratum,
            "preconditions_hold": self.preconditions_hold,
            "outcome_status": self.outcome_status,
            "state_before_id": self.state_before_id,
            "state_after_id": self.state_after_id,
            "mutated_loci": list(self.mutated_loci),
            "observed_locus": self.observed_locus,
            "coupled_loci": list(self.coupled_loci),
            "couplings_activated": [list(pair) for pair in self.couplings_activated],
            "backaction_present": self.backaction_present,
            "disturbance": [[k, _serialize_exact(v)] for k, v in self.disturbance],
            "support_delta": [[ch, _serialize_exact(d)] for ch, d in self.support_delta],
            "support_drawdown": _serialize_exact(self.support_drawdown),
            "support_renewal": _serialize_exact(self.support_renewal),
            "unmapped_glyphs": list(self.unmapped_glyphs),
            "notes": list(self.notes),
        }


@dataclass(frozen=True, slots=True)
class ComposedTrajectory:
    """Complete multi-step ``UnfoldingState`` composition and ``Becoming.*`` analysis."""

    trajectory_id: str
    initial_state: UnfoldingState
    final_state: UnfoldingState
    states: tuple[UnfoldingState, ...]
    steps: tuple[ComposedStepRecord, ...]
    transition_graph: dict[str, Any]
    dynamical_regime: str
    open_future: bool
    post_fixed_capture: bool
    causal_pass_through: bool
    support_balance: dict[str, Any]
    coupling_summary: dict[str, Any]
    becoming_correspondence: dict[str, Any]
    stratum: Stratum
    status: str
    ok: bool
    unmapped_glyphs: tuple[str, ...] = ()
    firewall_flags: tuple[str, ...] = ()
    op14_spec: dict[str, Any] | None = None
    op14_oracle: dict[str, Any] | None = None
    op14_wasm: dict[str, Any] | None = None
    differential_check: dict[str, Any] | None = None
    delegate_to: str | None = None
    overall_certification: str = OVERALL_CERTIFICATION

    def to_dict(self) -> dict[str, Any]:
        """Serialize this composed trajectory into a float-free JSON dictionary."""
        return {
            "trajectory_id": self.trajectory_id,
            "stratum": self.stratum.value,
            "status": self.status,
            "ok": self.ok,
            "dynamical_regime": self.dynamical_regime,
            "open_future": self.open_future,
            "post_fixed_capture": self.post_fixed_capture,
            "causal_pass_through": self.causal_pass_through,
            "step_count": len(self.steps),
            "steps": [step.to_dict() for step in self.steps],
            "transition_graph": _serialize_exact(self.transition_graph),
            "support_balance": _serialize_exact(self.support_balance),
            "coupling_summary": _serialize_exact(self.coupling_summary),
            "becoming_correspondence": _serialize_exact(self.becoming_correspondence),
            "unmapped_glyphs": list(self.unmapped_glyphs),
            "firewall_flags": list(self.firewall_flags),
            "delegate_to": self.delegate_to,
            "op14_spec": _serialize_exact(self.op14_spec) if self.op14_spec is not None else None,
            "op14_oracle": _serialize_exact(self.op14_oracle) if self.op14_oracle is not None else None,
            "op14_wasm": _serialize_exact(self.op14_wasm) if self.op14_wasm is not None else None,
            "differential_check": (
                _serialize_exact(self.differential_check)
                if self.differential_check is not None
                else None
            ),
            "overall_certification": self.overall_certification,
        }


# ---------------------------------------------------------------------------
# Viability, Graph Reachability, Support Balance & Coupling Summaries
# ---------------------------------------------------------------------------


def _default_target_locus(
    u_state: UnfoldingState,
    binding: SituationBinding | None,
    explicit_target: str | None,
) -> str:
    if explicit_target:
        return binding.resolve_entity(explicit_target) if binding is not None else explicit_target
    if binding is not None:
        return binding.resolve_entity(binding.active_target)
    if u_state.has_locus("system"):
        return "system"
    for lid, _ in u_state.loci:
        if lid not in ("agent", "obs", "observer", "external", "aside"):
            return lid
    return u_state.loci[0][0] if u_state.loci else "system"


def _is_locus_viable(state: UnfoldingState, target_locus: str) -> bool:
    """Domain-neutral viability predicate over an ``UnfoldingState`` locus."""
    locus = state.get_locus(target_locus)
    if locus is None:
        return False
    if state.get_attr(target_locus, "alive", True) is False:
        return False
    if state.get_attr(target_locus, "ground_ok", True) is False:
        return False
    if state.get_attr(target_locus, "bottom_healthy", True) is False:
        return False
    if state.get_attr(target_locus, "open", True) is False:
        return False
    if state.get_attr(target_locus, "severed", False) is True:
        return False
    if state.get_attr(target_locus, "locked", False) is True:
        return False
    if state.get_attr(target_locus, "depleted", False) is True:
        return False
    if state.get_attr(target_locus, "exhausted", False) is True:
        return False
    if state.get_attr(target_locus, "revocable", True) is False:
        return False
    freedom_deg = state.get_attr(target_locus, "freedom_deg", 1)
    if isinstance(freedom_deg, (int, Fraction)) and not isinstance(freedom_deg, bool):
        if freedom_deg <= 0:
            return False
    if state.get_attr(target_locus, "self_replay_only", False) and not state.get_attr(
        target_locus, "external_channels_open", True
    ):
        return False
    for act in ("free_move", "inflow", "flow"):
        if state.is_transition_blocked(target_locus, act):
            return False
    reserve = state.get_attr(target_locus, "reserve", None)
    floor = state.get_attr(target_locus, "floor", None)
    if (
        isinstance(reserve, (int, Fraction))
        and not isinstance(reserve, bool)
        and isinstance(floor, (int, Fraction))
        and not isinstance(floor, bool)
        and reserve < floor
    ):
        return False
    if isinstance(reserve, (int, Fraction)) and not isinstance(reserve, bool):
        if reserve < 0:
            return False
    return True


def _is_capture_state(state: UnfoldingState, target_locus: str) -> bool:
    """Return True iff ``target_locus`` exhibits self-sealing/halted closure."""
    if not state.has_locus(target_locus):
        return True
    if not _is_locus_viable(state, target_locus):
        return True
    return False


def _has_causal_pass_through(state: UnfoldingState, target_locus: str) -> bool:
    """Return True iff causal pass-through remains open at ``target_locus``."""
    if not _is_locus_viable(state, target_locus):
        return False
    if state.get_attr(target_locus, "external_channels_open", True) is False:
        return False
    if state.get_attr(target_locus, "self_replay_only", False) is True:
        return False
    return True


def analyze_transition_graph(
    nodes: Sequence[str],
    initial: str,
    transitions: Sequence[Sequence[str] | tuple[str, str]],
    viable_nodes: Sequence[str],
    explicit_captured_basin: Sequence[str] = (),
) -> dict[str, Any]:
    """Analyze ``AG EF`` open future vs. ``PostFixed`` capture basin on a finite graph."""
    node_list = [str(n) for n in nodes]
    if not node_list:
        return {
            "nodes": [],
            "initial": "",
            "transitions": [],
            "viable_nodes": [],
            "captured_basin": [],
            "entering_capture_basin": [],
            "reachable_from_initial": [],
            "can_reach_viable": [],
            "shortest_viable_paths": {},
            "dynamical_regime": "empty_undecided",
            "open_future": False,
            "post_fixed_capture": False,
        }

    node_set = set(node_list)
    norm_edges: list[list[str]] = []
    seen_edges: set[tuple[str, str]] = set()
    for pair in transitions:
        u, v = str(pair[0]), str(pair[1])
        if u in node_set and v in node_set and (u, v) not in seen_edges:
            seen_edges.add((u, v))
            norm_edges.append([u, v])
    if not norm_edges:
        norm_edges = [[initial, initial]]

    adj: dict[str, list[str]] = {n: [] for n in node_list}
    radj: dict[str, list[str]] = {n: [] for n in node_list}
    for u, v in norm_edges:
        adj[u].append(v)
        radj[v].append(u)

    reachable_q0_set: set[str] = {initial}
    fq: deque[str] = deque([initial])
    while fq:
        u = fq.popleft()
        for v in adj[u]:
            if v not in reachable_q0_set:
                reachable_q0_set.add(v)
                fq.append(v)

    viable_list = [str(v) for v in viable_nodes if str(v) in node_set]
    viable_set = set(viable_list)
    can_reach_viable_set: set[str] = set(viable_set)
    next_hop: dict[str, str] = {}
    target_viable: dict[str, str] = {v: v for v in viable_list}
    rq: deque[str] = deque(viable_list)
    while rq:
        v = rq.popleft()
        for u in radj[v]:
            if u not in can_reach_viable_set:
                can_reach_viable_set.add(u)
                next_hop[u] = v
                target_viable[u] = target_viable[v]
                rq.append(u)

    reachable_ordered = [n for n in node_list if n in reachable_q0_set]
    can_reach_ordered = [n for n in node_list if n in can_reach_viable_set]

    open_future = bool(viable_set) and all(n in can_reach_viable_set for n in reachable_ordered)

    shortest_paths: dict[str, list[str]] = {}
    if open_future:
        for n in reachable_ordered:
            path = [n]
            cur = n
            while cur not in viable_set and cur in next_hop:
                cur = next_hop[cur]
                path.append(cur)
            shortest_paths[n] = path

    non_returning = [n for n in reachable_ordered if n not in can_reach_viable_set]
    non_ret_set = set(non_returning)
    # Iteratively prune nodes with an edge outside non_ret_set to isolate the maximal closed sink
    closed_set = set(non_ret_set)
    changed = True
    while changed:
        changed = False
        for n in list(closed_set):
            if any(dst not in closed_set for dst in adj[n]):
                closed_set.remove(n)
                changed = True
    closed_trap = [n for n in node_list if n in closed_set]

    exp_basin = [str(n) for n in explicit_captured_basin if str(n) in node_set]
    if exp_basin:
        basin_set = set(exp_basin)
        basin_ok = (
            initial in basin_set
            and all(u not in basin_set or v in basin_set for u, v in norm_edges)
            and not (basin_set & viable_set)
        )
        captured_basin = exp_basin
        entering_basin: list[str] = []
        regime = "post_fixed_capture" if basin_ok else "undecided"
        open_future = False
    elif open_future:
        captured_basin = []
        entering_basin = []
        regime = "open_future"
    elif initial in non_ret_set and closed_trap:
        captured_basin = reachable_ordered
        entering_basin = []
        regime = "post_fixed_capture"
    elif closed_trap:
        captured_basin = closed_trap
        entering_basin = closed_trap
        regime = "entering_capture_basin"
    else:
        captured_basin = []
        entering_basin = []
        regime = "undecided"

    return {
        "nodes": node_list,
        "initial": initial,
        "transitions": norm_edges,
        "viable_nodes": viable_list,
        "captured_basin": captured_basin,
        "entering_capture_basin": entering_basin,
        "reachable_from_initial": reachable_ordered,
        "can_reach_viable": can_reach_ordered,
        "shortest_viable_paths": shortest_paths,
        "dynamical_regime": regime,
        "open_future": open_future,
        "post_fixed_capture": regime in ("post_fixed_capture", "entering_capture_basin"),
    }


def compute_support_balance(
    initial_state: UnfoldingState,
    final_state: UnfoldingState,
    steps: Sequence[ComposedStepRecord],
    *,
    target_locus: str,
) -> dict[str, Any]:
    """Compute exact ``Fraction`` cumulative support drawdown vs. renewal."""
    total_drawdown = Fraction(0, 1)
    total_renewal = Fraction(0, 1)
    per_channel: dict[str, dict[str, Fraction]] = {}

    for step in steps:
        total_drawdown += step.support_drawdown
        total_renewal += step.support_renewal
        for ch, delta in step.support_delta:
            entry = per_channel.setdefault(
                ch,
                {
                    "drawdown": Fraction(0, 1),
                    "renewal": Fraction(0, 1),
                    "net_delta": Fraction(0, 1),
                },
            )
            if delta < Fraction(0, 1):
                entry["drawdown"] += -delta
            elif delta > Fraction(0, 1):
                entry["renewal"] += delta
            entry["net_delta"] += delta

    net_delta = total_renewal - total_drawdown
    init_res_raw = initial_state.get_attr(target_locus, "reserve", None)
    final_res_raw = final_state.get_attr(target_locus, "reserve", None)
    init_res = (
        _to_exact_fraction(init_res_raw, "initial_reserve")
        if isinstance(init_res_raw, (int, Fraction)) and not isinstance(init_res_raw, bool)
        else None
    )
    final_res = (
        _to_exact_fraction(final_res_raw, "final_reserve")
        if isinstance(final_res_raw, (int, Fraction)) and not isinstance(final_res_raw, bool)
        else None
    )
    reserve_delta = (
        final_res - init_res
        if init_res is not None and final_res is not None
        else None
    )

    active_flows = [
        {
            "source_locus": fl.source_locus,
            "sink_locus": fl.sink_locus,
            "channel": fl.channel,
            "capacity": fl.capacity,
            "flow_rate": fl.flow_rate,
            "depleted": fl.depleted,
        }
        for fl in final_state.support_flows
    ]
    depleted_channels = [
        fl.channel for fl in final_state.support_flows if fl.depleted
    ]

    if depleted_channels or final_state.get_attr(target_locus, "depleted", False) or (
        final_res is not None and final_res < Fraction(0, 1)
    ):
        balance_status = "depleted"
    elif net_delta < Fraction(0, 1) or (
        reserve_delta is not None and reserve_delta < Fraction(0, 1)
    ):
        balance_status = "net_drawdown"
    else:
        balance_status = "neutral_or_renewing"

    return {
        "target_locus": target_locus,
        "total_drawdown": total_drawdown,
        "total_renewal": total_renewal,
        "net_support_delta": net_delta,
        "initial_reserve": init_res,
        "final_reserve": final_res,
        "reserve_net_delta": reserve_delta,
        "per_channel": per_channel,
        "active_flows": active_flows,
        "depleted_channels": depleted_channels,
        "balance_status": balance_status,
        "becoming_anchor": "Becoming.Kernel.DissipativeOpen.nat_stretch_balance",
    }


def compute_coupling_summary(
    final_state: UnfoldingState,
    steps: Sequence[ComposedStepRecord],
    *,
    claim_non_disturbance: bool = False,
) -> dict[str, Any]:
    """Summarize immanent couplings and performative backaction vs. classicality."""
    classical: list[dict[str, Any]] = []
    performative: list[dict[str, Any]] = []
    for c in final_state.couplings:
        item = {
            "observer_locus": c.observer_locus,
            "observed_locus": c.observed_locus,
            "fiber_map": {k: v for k, v in c.fiber_map},
            "disturbance": {k: v for k, v in c.disturbance},
            "classical_zero_backaction": c.is_classical,
        }
        if c.is_classical:
            classical.append(item)
        else:
            performative.append(item)

    step_disturbances = [
        {
            "step_index": st.step_index,
            "verb": st.verb,
            "couplings_activated": [list(p) for p in st.couplings_activated],
            "disturbance": {k: v for k, v in st.disturbance},
        }
        for st in steps
        if st.backaction_present
    ]
    backaction_present = bool(performative) or bool(step_disturbances)
    if backaction_present and claim_non_disturbance:
        disturbance_branch = "backaction_refuted"
    elif backaction_present:
        disturbance_branch = "performative_backaction"
    else:
        disturbance_branch = "zero_disturbance"

    return {
        "coupling_count": len(final_state.couplings),
        "classical_coupling_count": len(classical),
        "performative_coupling_count": len(performative),
        "classical_couplings": classical,
        "performative_couplings": performative,
        "step_disturbances": step_disturbances,
        "backaction_present": backaction_present,
        "claim_non_disturbance": claim_non_disturbance,
        "disturbance_branch": disturbance_branch,
        "becoming_anchor": "OperationalSpace.Classicality.incompatible_implies_instrument_disturbs",
    }


def compute_becoming_correspondence(
    transition_graph: Mapping[str, Any],
    support_balance: Mapping[str, Any],
    coupling_summary: Mapping[str, Any],
    steps: Sequence[ComposedStepRecord],
    *,
    causal_pass_through: bool,
) -> dict[str, Any]:
    """Map trajectory dynamics onto ``Becoming.*`` & ``Op 14`` theorems."""
    open_future = bool(transition_graph.get("open_future"))
    post_fixed = bool(transition_graph.get("post_fixed_capture"))
    all_pre_ok = all(s.outcome_status != "BLOCKED_PRECONDITION" for s in steps)
    dist_branch = str(coupling_summary.get("disturbance_branch", "zero_disturbance"))

    if open_future:
        open_branch = "open_future"
        open_anchor = "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture.openFuture_preserved_under_revocable_handoff"
        open_module = "ConstructiveSynthesis"
    elif post_fixed:
        open_branch = "post_fixed_capture"
        open_anchor = "Becoming.ClosedCapture"
        open_module = "Becoming.Kernel.Modal"
    else:
        open_branch = "undecided"
        open_anchor = "Becoming.Kernel.Modal"
        open_module = "Becoming.Kernel.Modal"

    return {
        "thm_open_future_or_capture": {
            "branch": open_branch,
            "open_future": open_future,
            "post_fixed_capture": post_fixed,
            "causal_pass_through": causal_pass_through,
            "becoming_module": open_module,
            "becoming_anchor": open_anchor,
            "viable_nodes": list(transition_graph.get("viable_nodes", ())),
            "captured_basin": list(transition_graph.get("captured_basin", ())),
        },
        "thm_unfolding_step": {
            "branch": "admissible" if all_pre_ok else "precondition_blocked",
            "preconditions_hold": all_pre_ok,
            "step_count": len(steps),
            "becoming_anchor": "Becoming.Kernel.Modal.closed_iff_process_invariant",
        },
        "thm_uncoupled_invariance": {
            "branch": "uncoupled_invariant",
            "becoming_anchor": "OperationalSpace.Base.OperationalChannel.baseNorm_dpi",
        },
        "thm_conditional_non_disturbance": {
            "branch": dist_branch,
            "backaction_present": bool(coupling_summary.get("backaction_present")),
            "becoming_anchor": (
                "OperationalSpace.Classicality.incompatible_implies_instrument_disturbs"
                if coupling_summary.get("backaction_present")
                else "OperationalSpace.Classicality.l2_projective_instrument_nondisturbing"
            ),
        },
        "dissipative_drawdown_vs_renewal": {
            "balance_status": support_balance.get("balance_status"),
            "total_drawdown": support_balance.get("total_drawdown"),
            "total_renewal": support_balance.get("total_renewal"),
            "net_support_delta": support_balance.get("net_support_delta"),
            "depleted_channels": list(support_balance.get("depleted_channels", ())),
            "becoming_anchor": "Becoming.Kernel.DissipativeOpen.nat_stretch_balance",
        },
    }


# ---------------------------------------------------------------------------
# Internal Step Normalization, Diffing & Execution
# ---------------------------------------------------------------------------


def _initial_unfolding_state(
    state_or_sit: UnfoldingState | RelationalState | Situation,
) -> tuple[UnfoldingState, tuple[StateRule, ...]]:
    if isinstance(state_or_sit, Situation):
        init_st = state_or_sit.initial_state()
        u_init = (
            init_st
            if isinstance(init_st, UnfoldingState)
            else UnfoldingState.from_relational_state(init_st)
        )
        return u_init, state_or_sit.dynamics_rules
    if isinstance(state_or_sit, UnfoldingState):
        return state_or_sit, ()
    if isinstance(state_or_sit, RelationalState):
        return UnfoldingState.from_relational_state(state_or_sit), ()
    raise TypeError(
        "compose_verb_sequence expects an UnfoldingState, RelationalState, or Situation"
    )


def _normalize_step_input(
    item: str | Mapping[str, Any] | tuple[str, Mapping[str, Any] | None],
) -> dict[str, Any]:
    if isinstance(item, str):
        return {"verb": item, "bindings": {}, "source_clause": item}
    if isinstance(item, tuple) and len(item) == 2 and isinstance(item[0], str):
        raw_b = dict(item[1]) if item[1] is not None else {}
        _reject_float_value(raw_b, f"step({item[0]!r}).bindings")
        return {"verb": item[0], "bindings": raw_b, "source_clause": item[0]}
    if isinstance(item, Mapping):
        raw_item = dict(item)
        _reject_float_value(raw_item, "step")
        verb = raw_item.get("verb")
        if not isinstance(verb, str) or not verb:
            raise ValueError("Each step mapping must include a non-empty string 'verb'")
        raw_b = raw_item.get("bindings")
        if raw_b is None:
            bindings = {
                k: v
                for k, v in raw_item.items()
                if k not in ("verb", "source_clause", "stratum", "is_unmapped", "unmapped_glyphs")
            }
        elif isinstance(raw_b, Mapping):
            bindings = dict(raw_b)
        else:
            raise TypeError("step['bindings'] must be a mapping")
        out = {
            "verb": verb,
            "bindings": bindings,
            "source_clause": str(raw_item.get("source_clause", verb)),
        }
        for extra_k in ("stratum", "is_unmapped", "unmapped_glyphs", "lean_anchors"):
            if extra_k in raw_item:
                out[extra_k] = raw_item[extra_k]
        return out
    raise TypeError(
        "Each step must be a verb str, (verb, bindings_dict) tuple, or step mapping"
    )


def _compute_mutated_loci(
    before: UnfoldingState,
    after: UnfoldingState,
    *,
    disturbed_targets: Sequence[str] = (),
) -> tuple[str, ...]:
    mutated: list[str] = []
    before_map = dict(before.loci)
    after_map = dict(after.loci)
    for lid in sorted(set(before_map) | set(after_map)):
        if before_map.get(lid) != after_map.get(lid):
            mutated.append(lid)

    # Non-observation edges added/removed mutate their endpoint loci
    diff_edges = before.edges ^ after.edges
    for rel, src, dst in sorted(diff_edges):
        if rel == "observed_by":
            continue
        for lid in (src, dst):
            if lid not in mutated:
                mutated.append(lid)

    for dt in disturbed_targets:
        if dt and dt not in mutated:
            mutated.append(dt)

    return tuple(sorted(mutated))


def _select_uncoupled_locus(
    final_state: UnfoldingState,
    mutated_loci: Sequence[str],
    explicit_observed_locus: str | None,
) -> str:
    if explicit_observed_locus is not None:
        return explicit_observed_locus

    mut_set = set(mutated_loci)
    adj: dict[str, set[str]] = {lid: set() for lid, _ in final_state.loci}
    for _rel, src, dst in final_state.edges:
        adj.setdefault(src, set()).add(dst)
    for c in final_state.couplings:
        if not c.is_classical:
            adj.setdefault(c.observer_locus, set()).add(c.observed_locus)
            adj.setdefault(c.observed_locus, set()).add(c.observer_locus)

    coupled: set[str] = set(mut_set)
    q: deque[str] = deque(mut_set)
    while q:
        cur = q.popleft()
        for nxt in adj.get(cur, ()):
            if nxt not in coupled:
                coupled.add(nxt)
                q.append(nxt)

    for lid, _ in final_state.loci:
        if lid not in coupled:
            return lid
    return "_uncoupled_witness"


def _unfolding_mode_for_verb(verb: str, schema: VerbSchema | None) -> str:
    if schema is not None and schema.unfolding_mode:
        return schema.unfolding_mode
    lex = CANONICAL_LEXICON_BY_GLYPH.get(verb)
    if lex is not None and lex.unfolding_mode is not None:
        return lex.unfolding_mode.name
    return "UNMAPPED_YET" if schema is None else "CONSTRUCTIVE_STEP"


def _allocate_state_id(idx: int, used_ids: set[str]) -> str:
    cand = f"q{idx}"
    if cand not in used_ids:
        used_ids.add(cand)
        return cand
    k = idx
    while f"q_step_{k}" in used_ids:
        k += 1
    out = f"q_step_{k}"
    used_ids.add(out)
    return out


# ---------------------------------------------------------------------------
# Core Multi-Step Composition Engine (`compose_verb_sequence`)
# ---------------------------------------------------------------------------


def compose_verb_sequence(
    initial_state: UnfoldingState | RelationalState | Situation,
    steps: Sequence[str | Mapping[str, Any] | tuple[str, Mapping[str, Any] | None]],
    *,
    binding: SituationBinding | None = None,
    registry: VerbRegistry | None = None,
    rules: tuple[StateRule, ...] = (),
    stratum: Stratum | str = Stratum.S1,
    lean_anchors: Sequence[str] | None = None,
    target_locus: str | None = None,
    observed_locus: str | None = None,
    viable_predicate: Callable[[UnfoldingState], bool] | None = None,
    capture_predicate: Callable[[UnfoldingState], bool] | None = None,
    claim_non_disturbance: bool = False,
    expected_step_admissible: bool | None = None,
    unbounded: bool = False,
    quantifier: str | None = None,
    verify_wasm: bool = False,
    differential_check: bool = False,
    export_lean: bool = False,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    trajectory_id: str = "composed_trajectory",
    extra_transitions: Sequence[tuple[str, str]] = (),
) -> ComposedTrajectory:
    """Compile an ordered sequence of ``(verb, bindings)`` steps over ``UnfoldingState``."""
    u_init, sit_rules = _initial_unfolding_state(initial_state)
    eff_rules = rules if rules else sit_rules
    eff_reg = default_trajectory_registry(registry)
    eff_stratum = _normalize_stratum(stratum)
    eff_binding = binding or SituationBinding(
        domain="unfolding_trajectory",
        active_agent="agent",
        active_target=_default_target_locus(u_init, None, target_locus),
    )
    eff_target_locus = _default_target_locus(u_init, eff_binding, target_locus)

    normalized_steps = [_normalize_step_input(item) for item in steps]

    used_node_ids: set[str] = {u_init.state_id or "q0"}
    if not u_init.state_id:
        u_init = replace(u_init, state_id="q0")

    states: list[UnfoldingState] = [u_init]
    step_records: list[ComposedStepRecord] = []
    all_mutated: list[str] = []
    all_unmapped: list[str] = []
    firewall_flags: list[str] = []
    saw_anchors: list[str] = [str(a) for a in (lean_anchors or ())]
    cur_stratum = eff_stratum

    # Scan initial state for Rule 2 unmapped loci
    for lid, _ in u_init.loci:
        if lid in ("依然未知", "unmapped_yet", "UNMAPPED_YET") and lid not in all_unmapped:
            all_unmapped.append(lid)

    cur_state = u_init
    for idx, step_spec in enumerate(normalized_steps, start=1):
        verb = step_spec["verb"]
        source_clause = step_spec["source_clause"]
        bindings = dict(step_spec["bindings"])
        step_stratum = (
            _normalize_stratum(step_spec["stratum"])
            if "stratum" in step_spec
            else eff_stratum
        )
        if step_stratum is Stratum.U or cur_stratum is Stratum.U:
            if step_stratum is not cur_stratum:
                firewall_flags.append("E-READ-IMPORT: mixed isolated [U] stratum")
            cur_stratum = Stratum.U
        elif step_stratum is Stratum.S3 or cur_stratum is Stratum.S3:
            cur_stratum = Stratum.S3
        elif step_stratum is Stratum.S2:
            cur_stratum = Stratum.S2

        if "lean_anchors" in step_spec:
            for anc in step_spec["lean_anchors"]:
                if str(anc) not in saw_anchors:
                    saw_anchors.append(str(anc))

        step_unmapped: list[str] = [
            str(g) for g in step_spec.get("unmapped_glyphs", ())
        ]
        schema = get_verb_schema(verb, eff_reg)
        is_unmapped = bool(step_spec.get("is_unmapped")) or (
            verb in ("依然未知", "unmapped_yet", "UNMAPPED_YET", "如")
        ) or (schema is None and not bindings.get("omit_action"))

        if is_unmapped:
            ug = verb if verb not in step_unmapped else None
            if ug is not None and ug not in step_unmapped:
                step_unmapped.append(ug)
            for g in step_unmapped:
                if g not in all_unmapped:
                    all_unmapped.append(g)
            nxt_id = _allocate_state_id(idx, used_node_ids)
            undec_step = TransitionStep(
                step_id=f"step_{idx - 1}_{verb}",
                verb=verb,
                actor_locus=eff_binding.resolve_entity(
                    str(bindings.get("agent", eff_binding.active_agent))
                ),
                target_locus=eff_binding.resolve_entity(
                    str(bindings.get("target", eff_target_locus))
                ),
                outcome_status="UNDECIDED",
            )
            nxt_state = replace(cur_state.with_step(undec_step), state_id=nxt_id)
            states.append(nxt_state)
            step_records.append(
                ComposedStepRecord(
                    step_index=idx - 1,
                    step_id=undec_step.step_id,
                    verb=verb,
                    source_clause=source_clause,
                    role_overrides=(),
                    unfolding_mode="UNMAPPED_YET",
                    stratum=step_stratum.value,
                    preconditions_hold=True,
                    outcome_status="UNDECIDED",
                    state_before_id=cur_state.state_id,
                    state_after_id=nxt_id,
                    unmapped_glyphs=tuple(step_unmapped),
                    notes=("Rule 2: UNMAPPED_YET preserved as undecided, never deadwood",),
                )
            )
            cur_state = nxt_state
            continue

        if bindings.get("omit_action"):
            nxt_id = _allocate_state_id(idx, used_node_ids)
            cur_tick = cur_state.get_attr("system", "tick", 0)
            ticked = (
                cur_state.with_attr("system", "tick", cur_tick + 1)
                if isinstance(cur_tick, int) and not isinstance(cur_tick, bool)
                else cur_state
            )
            if eff_rules:
                ticked = apply_state_rules_unfolding(ticked, eff_rules)
            omit_step = TransitionStep(
                step_id=f"step_{idx - 1}_omit_{verb}",
                verb=verb,
                actor_locus=eff_binding.resolve_entity(eff_binding.active_agent),
                target_locus=eff_target_locus,
                outcome_status="APPLIED",
            )
            nxt_state = replace(ticked.with_step(omit_step), state_id=nxt_id)
            mutated = _compute_mutated_loci(cur_state, nxt_state)
            for m in mutated:
                if m not in all_mutated:
                    all_mutated.append(m)
            states.append(nxt_state)
            step_records.append(
                ComposedStepRecord(
                    step_index=idx - 1,
                    step_id=omit_step.step_id,
                    verb=verb,
                    source_clause=source_clause,
                    role_overrides=(),
                    unfolding_mode="NEGATED_OMIT",
                    stratum=step_stratum.value,
                    preconditions_hold=True,
                    outcome_status="APPLIED",
                    state_before_id=cur_state.state_id,
                    state_after_id=nxt_id,
                    mutated_loci=mutated,
                    notes=("Negated verb step omitted action and advanced rules/tick",),
                )
            )
            cur_state = nxt_state
            continue

        # Extract role overrides from step bindings
        raw_overrides = dict(bindings.get("role_overrides", {})) if isinstance(bindings.get("role_overrides"), Mapping) else {}
        for rname in (
            "agent",
            "target",
            "recipient",
            "owner",
            "observer",
            "prop",
            "means",
            "direction",
            "domain",
            "context",
        ):
            if rname in bindings and rname not in raw_overrides:
                raw_overrides[rname] = str(bindings[rname])
        if "observer" in bindings and "agent" not in raw_overrides:
            raw_overrides["agent"] = str(bindings["observer"])
        if "observed" in bindings and "target" not in raw_overrides:
            raw_overrides["target"] = str(bindings["observed"])
        if "target" not in raw_overrides:
            raw_overrides["target"] = eff_target_locus
        if schema is not None and "domain" in schema.roles and "domain" not in raw_overrides:
            raw_overrides["domain"] = "external"

        step_rules = tuple(bindings.get("rules", ())) or eff_rules
        pre_step_count = len(cur_state.step_relation)
        nxt_state = apply_verb_unfolding(
            cur_state,
            verb,
            eff_binding,
            role_overrides=raw_overrides,
            registry=eff_reg,
            rules=step_rules,
        )
        recorded_step = nxt_state.step_relation[pre_step_count]
        role_env = build_role_env(eff_binding, raw_overrides)
        obs_locus = role_env.get("observer", role_env.get("agent", "agent"))
        tgt_locus = role_env.get("target", eff_target_locus)

        # Optional explicit step disturbance override
        extra_dist_raw = bindings.get("disturbance")
        extra_dist: tuple[tuple[str, Any], ...] = ()
        if extra_dist_raw:
            if isinstance(extra_dist_raw, Mapping):
                extra_dist = tuple((str(k), v) for k, v in extra_dist_raw.items())
            else:
                extra_dist = tuple((str(k), v) for k, v in extra_dist_raw)
            view_key = str(bindings.get("view_key", "observed"))
            view_val = bindings.get("view_value", True)
            nxt_state = apply_graph_ops_unfolding(
                nxt_state,
                (
                    BindCoupling(
                        observer=obs_locus,
                        observed=tgt_locus,
                        key=view_key,
                        value=view_val,
                        disturbance=extra_dist,
                    ),
                ),
                role_env,
                rules=step_rules,
            )
            couplings_act = tuple(
                dict.fromkeys((*recorded_step.couplings_activated, (obs_locus, tgt_locus)))
            )
            recorded_step = replace(recorded_step, couplings_activated=couplings_act)

        # Optional explicit step support_delta override
        extra_sup_raw = bindings.get("support_delta")
        extra_sup_ops: list[UpdateSupport] = []
        extra_sup_deltas: list[tuple[str, Fraction]] = []
        if extra_sup_raw is not None:
            if isinstance(extra_sup_raw, (int, Fraction)) and not isinstance(extra_sup_raw, bool):
                ch = str(bindings.get("channel", "reserve"))
                d_frac = _to_exact_fraction(extra_sup_raw, f"step({verb!r}).support_delta")
                extra_sup_ops.append(UpdateSupport(obs_locus, tgt_locus, ch, d_frac))
                extra_sup_deltas.append((ch, d_frac))
            elif isinstance(extra_sup_raw, Mapping):
                for ch, dv in extra_sup_raw.items():
                    d_frac = _to_exact_fraction(dv, f"step({verb!r}).support_delta[{ch!r}]")
                    extra_sup_ops.append(UpdateSupport(obs_locus, tgt_locus, str(ch), d_frac))
                    extra_sup_deltas.append((str(ch), d_frac))
            else:
                for ch, dv in extra_sup_raw:
                    d_frac = _to_exact_fraction(dv, f"step({verb!r}).support_delta[{ch!r}]")
                    extra_sup_ops.append(UpdateSupport(obs_locus, tgt_locus, str(ch), d_frac))
                    extra_sup_deltas.append((str(ch), d_frac))
            if extra_sup_ops:
                nxt_state = apply_graph_ops_unfolding(
                    nxt_state,
                    tuple(extra_sup_ops),
                    role_env,
                    rules=step_rules,
                )
                recorded_step = replace(
                    recorded_step,
                    support_delta=(*recorded_step.support_delta, *extra_sup_deltas),
                )

        # Replace final step_relation entry with updated recorded_step and assign unique state_id
        nxt_steps = (*nxt_state.step_relation[:-1], recorded_step)
        nxt_id = _allocate_state_id(idx, used_node_ids)
        nxt_state = replace(nxt_state, state_id=nxt_id, step_relation=nxt_steps)

        # Inspect coupling disturbance produced/active on activated couplings
        step_dist_items: dict[str, Any] = {}
        disturbed_tgts: list[str] = []
        for c_obs, c_tgt in recorded_step.couplings_activated:
            c_obj = nxt_state.get_coupling(c_obs, c_tgt)
            if c_obj is not None and c_obj.disturbance:
                for dk, dv in c_obj.disturbance:
                    step_dist_items[dk] = dv
                disturbed_tgts.append(c_tgt)
        step_dist = tuple(sorted(step_dist_items.items()))

        mutated = _compute_mutated_loci(cur_state, nxt_state, disturbed_targets=disturbed_tgts)
        for m in mutated:
            if m not in all_mutated:
                all_mutated.append(m)

        drawdown = Fraction(0, 1)
        renewal = Fraction(0, 1)
        for _ch, dv in recorded_step.support_delta:
            if dv < Fraction(0, 1):
                drawdown += -dv
            elif dv > Fraction(0, 1):
                renewal += dv

        states.append(nxt_state)
        step_records.append(
            ComposedStepRecord(
                step_index=idx - 1,
                step_id=recorded_step.step_id,
                verb=verb,
                source_clause=source_clause,
                role_overrides=tuple(sorted(raw_overrides.items())),
                unfolding_mode=_unfolding_mode_for_verb(verb, schema),
                stratum=step_stratum.value,
                preconditions_hold=(recorded_step.outcome_status != "BLOCKED_PRECONDITION"),
                outcome_status=recorded_step.outcome_status,
                state_before_id=cur_state.state_id,
                state_after_id=nxt_id,
                mutated_loci=mutated,
                observed_locus=tgt_locus if recorded_step.couplings_activated else "",
                coupled_loci=tuple(
                    sorted({loc for pair in recorded_step.couplings_activated for loc in pair})
                ),
                couplings_activated=recorded_step.couplings_activated,
                backaction_present=bool(step_dist),
                disturbance=step_dist,
                support_delta=recorded_step.support_delta,
                support_drawdown=drawdown,
                support_renewal=renewal,
                unmapped_glyphs=(),
            )
        )
        cur_state = nxt_state

    # Build finite transition graph over trajectory states
    nodes = [st.state_id for st in states]
    transitions: list[list[str]] = [
        [states[i].state_id, states[i + 1].state_id] for i in range(len(states) - 1)
    ]
    for src, dst in extra_transitions:
        transitions.append([str(src), str(dst)])
    # Ensure terminal state has a self-loop transition for infinite-horizon AG EF / Closed checks
    terminal_id = states[-1].state_id
    if not any(u == terminal_id for u, _ in transitions):
        transitions.append([terminal_id, terminal_id])

    is_viable_fn = (
        viable_predicate
        if viable_predicate is not None
        else (lambda st: _is_locus_viable(st, eff_target_locus))
    )
    viable_nodes = [st.state_id for st in states if is_viable_fn(st)]

    explicit_basin: list[str] = []
    if capture_predicate is not None:
        explicit_basin = [st.state_id for st in states if capture_predicate(st) and st.state_id not in viable_nodes]

    graph_analysis = analyze_transition_graph(
        nodes,
        nodes[0],
        transitions,
        viable_nodes,
        explicit_captured_basin=explicit_basin,
    )
    transition_graph = {
        "nodes": graph_analysis["nodes"],
        "initial": graph_analysis["initial"],
        "transitions": graph_analysis["transitions"],
        "viable_nodes": graph_analysis["viable_nodes"],
        "captured_basin": graph_analysis["captured_basin"],
        "entering_capture_basin": graph_analysis["entering_capture_basin"],
        "reachable_from_initial": graph_analysis["reachable_from_initial"],
        "can_reach_viable": graph_analysis["can_reach_viable"],
        "shortest_viable_paths": graph_analysis["shortest_viable_paths"],
    }

    support_balance = compute_support_balance(
        u_init,
        cur_state,
        step_records,
        target_locus=eff_target_locus,
    )
    coupling_summary = compute_coupling_summary(
        cur_state,
        step_records,
        claim_non_disturbance=claim_non_disturbance,
    )
    causal_pass = _has_causal_pass_through(cur_state, eff_target_locus)
    becoming_corr = compute_becoming_correspondence(
        graph_analysis,
        support_balance,
        coupling_summary,
        step_records,
        causal_pass_through=causal_pass,
    )

    # Lower to Op 14 bundle
    op14_traj: dict[str, Any] = {
        "nodes": transition_graph["nodes"],
        "initial": transition_graph["initial"],
        "transitions": transition_graph["transitions"],
        "viable_nodes": transition_graph["viable_nodes"],
        "captured_basin": transition_graph["captured_basin"],
    }
    if (
        graph_analysis["dynamical_regime"] == "entering_capture_basin"
        and graph_analysis["entering_capture_basin"]
    ):
        op14_traj = {
            "nodes": transition_graph["nodes"],
            "initial": graph_analysis["entering_capture_basin"][0],
            "transitions": transition_graph["transitions"],
            "viable_nodes": transition_graph["viable_nodes"],
            "captured_basin": graph_analysis["entering_capture_basin"],
        }

    eff_observed_locus = _select_uncoupled_locus(
        cur_state,
        all_mutated,
        observed_locus,
    )
    all_pre_hold = all(sr.outcome_status != "BLOCKED_PRECONDITION" for sr in step_records)
    eff_expected_adm = (
        expected_step_admissible
        if expected_step_admissible is not None
        else all_pre_hold
    )
    verb_label = "→".join(sr.verb for sr in step_records) if step_records else "identity"

    unmapped_slots = [f"unmapped:{g}" for g in all_unmapped]
    op14_spec = unfolding_trajectory_to_cgg_spec(
        cur_state,
        trajectory=op14_traj,
        unfolding_step={
            "verb": verb_label,
            "preconditions_hold": all_pre_hold,
            "expected_step_admissible": eff_expected_adm,
            "mutated_loci": sorted(all_mutated),
            "observed_locus": eff_observed_locus,
            "causal_edges": [[src, dst] for _r, src, dst in sorted(cur_state.edges)],
        },
        stratum=cur_stratum,
        claim_non_disturbance=claim_non_disturbance,
        unmapped_slots=unmapped_slots,
        lean_anchors=saw_anchors,
        unbounded=unbounded,
        quantifier=quantifier,
        export_lean=export_lean,
        raise_on_fw2=False,
    )
    op14_oracle = oracle_verify_verb_transition_op14(op14_spec)

    if cur_stratum in (Stratum.S3, Stratum.U) and saw_anchors:
        firewall_flags.append(
            f"E-FW2-SMUGGLE: Stratum {cur_stratum.value} trajectory cannot declare lean_anchors"
        )

    op14_wasm: dict[str, Any] | None = None
    diff_res: dict[str, Any] | None = None
    if differential_check:
        diff_res = differential_check_verb_transition_wasm(
            op14_spec,
            repo_root=repo_root,
            export_lean=export_lean,
            node_bin=node_bin,
        )
        op14_wasm = diff_res.get("wasm_result")
    elif verify_wasm:
        op14_wasm = verify_verb_transition_via_cgg_wasm(
            op14_spec,
            repo_root=repo_root,
            export_lean=export_lean,
            node_bin=node_bin,
        )

    active_res = op14_wasm if op14_wasm is not None else op14_oracle
    status = str(active_res.get("status", op14_oracle.get("status", STATUS_WIRE_ERROR)))
    ok = bool(active_res.get("ok"))

    if firewall_flags and status == STATUS_REJECTED_FW2:
        dyn_regime = "rejected_fw2"
    elif status == STATUS_REJECTED_FW2:
        dyn_regime = "rejected_fw2"
    elif status == STATUS_REJECTED_READING_U:
        dyn_regime = "rejected_reading_u"
    elif status == STATUS_UNMAPPED_YET:
        dyn_regime = "undecided_unmapped_yet"
    elif status == STATUS_WALL_UNDECIDABLE:
        dyn_regime = "wall_undecidable_delegate"
    elif status == STATUS_REJECTED_BACKACTION:
        dyn_regime = "backaction_refuted"
    elif status == STATUS_REJECTED_COUPLED_LOCUS:
        dyn_regime = "rejected_coupled_locus"
    elif not all_pre_hold:
        dyn_regime = (
            "precondition_blocked"
            if status == STATUS_KERNEL_REJECTED
            else str(graph_analysis["dynamical_regime"])
        )
    else:
        dyn_regime = str(graph_analysis["dynamical_regime"])

    return ComposedTrajectory(
        trajectory_id=trajectory_id,
        initial_state=u_init,
        final_state=cur_state,
        states=tuple(states),
        steps=tuple(step_records),
        transition_graph=transition_graph,
        dynamical_regime=dyn_regime,
        open_future=bool(graph_analysis["open_future"]),
        post_fixed_capture=bool(graph_analysis["post_fixed_capture"]),
        causal_pass_through=causal_pass,
        support_balance=support_balance,
        coupling_summary=coupling_summary,
        becoming_correspondence=becoming_corr,
        stratum=cur_stratum,
        status=status,
        ok=ok,
        unmapped_glyphs=tuple(all_unmapped),
        firewall_flags=tuple(dict.fromkeys(firewall_flags)),
        op14_spec=op14_spec,
        op14_oracle=op14_oracle,
        op14_wasm=op14_wasm,
        differential_check=diff_res,
        delegate_to=active_res.get("delegate_to"),
        overall_certification=OVERALL_CERTIFICATION,
    )


# ---------------------------------------------------------------------------
# Chinese Clause/Sentence Trajectory Compiler (`compose_chinese_trajectory`)
# ---------------------------------------------------------------------------


def _resolve_ast_locus(
    node: SemExpr | None,
    *,
    binding: SituationBinding | None,
    u_state: UnfoldingState,
    default_locus: str,
) -> str:
    if node is None:
        return default_locus
    cur = node
    while cur.kind in (OperatorKind.RESTRICT, OperatorKind.REL):
        rd = role_dict(cur)
        head = rd.get("head")
        if isinstance(head, SemExpr):
            cur = head
        else:
            break
    if cur.kind is OperatorKind.REIFY:
        rd = role_dict(cur)
        body = rd.get("body")
        if isinstance(body, SemExpr):
            cur = body
    lbl = cur.label.strip()
    if not lbl or lbl in ("主体", "自", "己", "我"):
        return default_locus
    if binding is not None:
        ent_map = dict(binding.entity_map)
        if lbl in ent_map:
            return ent_map[lbl]
        if u_state.has_locus(lbl):
            return lbl
        attr_map = dict(binding.attr_map)
        if lbl in attr_map or lbl in ("储", "底", "表", "源", "余量"):
            return default_locus
        return binding.resolve_entity(lbl)
    if u_state.has_locus(lbl):
        return lbl
    if lbl in ("储", "底", "表", "源", "余量"):
        return default_locus
    return lbl


def _extract_steps_from_sem_expr(
    expr: SemExpr,
    *,
    source_clause: str,
    binding: SituationBinding | None,
    u_state: UnfoldingState,
    registry: VerbRegistry,
    default_target: str,
    default_agent: str,
    inherited_stratum: Stratum,
) -> list[dict[str, Any]]:
    """Decompose a compiled ``SemExpr`` into an ordered list of trajectory steps."""
    steps: list[dict[str, Any]] = []
    expr_stratum = expr.taint.stratum
    eff_stratum = (
        Stratum.U
        if expr_stratum is Stratum.U or inherited_stratum is Stratum.U
        else (
            Stratum.S3
            if expr_stratum is Stratum.S3 or inherited_stratum is Stratum.S3
            else (
                Stratum.S2
                if expr_stratum is Stratum.S2 or inherited_stratum is Stratum.S2
                else Stratum.S1
            )
        )
    )

    if expr.kind is OperatorKind.AND:
        for child in expr.args:
            steps.extend(
                _extract_steps_from_sem_expr(
                    child,
                    source_clause=source_clause,
                    binding=binding,
                    u_state=u_state,
                    registry=registry,
                    default_target=default_target,
                    default_agent=default_agent,
                    inherited_stratum=eff_stratum,
                )
            )
        return steps

    if expr.kind is OperatorKind.IMPLIES and len(expr.args) >= 2:
        for child in expr.args:
            steps.extend(
                _extract_steps_from_sem_expr(
                    child,
                    source_clause=source_clause,
                    binding=binding,
                    u_state=u_state,
                    registry=registry,
                    default_target=default_target,
                    default_agent=default_agent,
                    inherited_stratum=eff_stratum,
                )
            )
        return steps

    if expr.kind is OperatorKind.FW1_WINDOW:
        for child in expr.args:
            steps.extend(
                _extract_steps_from_sem_expr(
                    child,
                    source_clause=source_clause,
                    binding=binding,
                    u_state=u_state,
                    registry=registry,
                    default_target=default_target,
                    default_agent=default_agent,
                    inherited_stratum=Stratum.S2,
                )
            )
        return steps

    if expr.kind is OperatorKind.UNMAPPED_YET:
        md = meta_dict(expr)
        glyph = str(md.get("glyph") or expr.label or "依然未知")
        steps.append({
            "verb": glyph,
            "source_clause": source_clause,
            "is_unmapped": True,
            "unmapped_glyphs": (glyph,),
            "stratum": eff_stratum,
            "bindings": {},
        })
        return steps

    if expr.kind is OperatorKind.META_QUOTE:
        steps.append({
            "verb": expr.label,
            "source_clause": source_clause,
            "stratum": Stratum.U,
            "bindings": {"omit_action": True},
        })
        return steps

    if expr.kind is OperatorKind.FW2_OFFER:
        steps.append({
            "verb": expr.label,
            "source_clause": source_clause,
            "stratum": Stratum.S3,
            "bindings": {"omit_action": True},
        })
        return steps

    if expr.kind is OperatorKind.NOT:
        rd = role_dict(expr)
        inner = rd.get("inner") or (expr.args[0] if expr.args else None)
        if isinstance(inner, SemExpr):
            sub_steps = _extract_steps_from_sem_expr(
                inner,
                source_clause=source_clause,
                binding=binding,
                u_state=u_state,
                registry=registry,
                default_target=default_target,
                default_agent=default_agent,
                inherited_stratum=eff_stratum,
            )
            for ss in sub_steps:
                if not ss.get("is_unmapped"):
                    b = dict(ss.get("bindings", {}))
                    b["omit_action"] = True
                    ss["bindings"] = b
            return sub_steps
        return []

    if expr.kind is OperatorKind.RESTRICT:
        rd = role_dict(expr)
        head = rd.get("head")
        if isinstance(head, SemExpr):
            return _extract_steps_from_sem_expr(
                head,
                source_clause=source_clause,
                binding=binding,
                u_state=u_state,
                registry=registry,
                default_target=default_target,
                default_agent=default_agent,
                inherited_stratum=eff_stratum,
            )

    if expr.kind is OperatorKind.PERSPECTIVE:
        rd = role_dict(expr)
        obs_node = rd.get("agent")
        tgt_node = rd.get("target")
        view_node = rd.get("view")
        obs_id = (
            _resolve_ast_locus(obs_node, binding=binding, u_state=u_state, default_locus=default_agent)
            if isinstance(obs_node, SemExpr)
            else default_agent
        )
        tgt_id = (
            _resolve_ast_locus(tgt_node, binding=binding, u_state=u_state, default_locus=default_target)
            if isinstance(tgt_node, SemExpr)
            else default_target
        )
        vkey = view_node.label if isinstance(view_node, SemExpr) else "observed"
        steps.append({
            "verb": "观",
            "source_clause": source_clause,
            "stratum": eff_stratum,
            "bindings": {
                "agent": obs_id,
                "observer": obs_id,
                "target": tgt_id,
                "observed": tgt_id,
                "view_key": vkey,
                "view_value": True,
            },
        })
        return steps

    if expr.kind in (OperatorKind.VERB_ACTION, OperatorKind.OBSERVE, OperatorKind.DO_INTERVENE):
        md = meta_dict(expr)
        rd = role_dict(expr)
        verb_name = str(md.get("verb") or expr.label)
        if verb_name.startswith("causative:"):
            verb_name = verb_name.split(":", 1)[1]

        if verb_name in ("使", "令"):
            eff_node = rd.get("effect") or (expr.args[2] if len(expr.args) >= 3 else None)
            if isinstance(eff_node, SemExpr) and eff_node is not expr:
                caus_tgt = rd.get("target")
                eff_tgt = (
                    _resolve_ast_locus(caus_tgt, binding=binding, u_state=u_state, default_locus=default_target)
                    if isinstance(caus_tgt, SemExpr)
                    else default_target
                )
                return _extract_steps_from_sem_expr(
                    eff_node,
                    source_clause=source_clause,
                    binding=binding,
                    u_state=u_state,
                    registry=registry,
                    default_target=eff_tgt,
                    default_agent=default_agent,
                    inherited_stratum=eff_stratum,
                )

        # Gather role nodes from outer expression and inner effect if wrapped
        eff_node = rd.get("effect")
        eff_rd = role_dict(eff_node) if isinstance(eff_node, SemExpr) else {}
        agent_node = rd.get("agent") or rd.get("observer") or eff_rd.get("agent")
        tgt_node = rd.get("target") or rd.get("observed") or eff_rd.get("target")
        if tgt_node is None and expr.args:
            for arg in expr.args:
                if isinstance(arg, SemExpr) and arg.kind is OperatorKind.CARRIER:
                    tgt_node = arg
                    break

        agent_id = (
            _resolve_ast_locus(agent_node, binding=binding, u_state=u_state, default_locus=default_agent)
            if isinstance(agent_node, SemExpr)
            else default_agent
        )
        tgt_id = (
            _resolve_ast_locus(tgt_node, binding=binding, u_state=u_state, default_locus=default_target)
            if isinstance(tgt_node, SemExpr)
            else default_target
        )
        step_bindings: dict[str, Any] = {
            "agent": agent_id,
            "target": tgt_id,
        }
        dom_node = rd.get("domain") or eff_rd.get("domain")
        if isinstance(dom_node, SemExpr):
            step_bindings["domain"] = dom_node.label
        dir_node = rd.get("direction") or eff_rd.get("direction")
        if isinstance(dir_node, SemExpr):
            step_bindings["direction"] = dir_node.label

        unmapped_sub = collect_unmapped_glyphs(expr)
        steps.append({
            "verb": verb_name,
            "source_clause": source_clause,
            "stratum": eff_stratum,
            "is_unmapped": get_verb_schema(verb_name, registry) is None or bool(unmapped_sub),
            "unmapped_glyphs": tuple(unmapped_sub),
            "bindings": step_bindings,
        })
        return steps

    # Fallback: collect nested unmapped or verb nodes if present
    unmapped_sub = collect_unmapped_glyphs(expr)
    if unmapped_sub:
        steps.append({
            "verb": unmapped_sub[0],
            "source_clause": source_clause,
            "stratum": eff_stratum,
            "is_unmapped": True,
            "unmapped_glyphs": tuple(unmapped_sub),
            "bindings": {},
        })
    return steps


def _blocked_parse_trajectory(
    u_init: UnfoldingState,
    *,
    trajectory_id: str,
    status: str,
    dyn_regime: str,
    stratum: Stratum,
    firewall_flags: tuple[str, ...],
    unmapped_glyphs: tuple[str, ...],
    target_locus: str,
    lean_anchors: Sequence[str] = (),
    verify_wasm: bool = False,
    differential_check: bool = False,
    export_lean: bool = False,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> ComposedTrajectory:
    sid = u_init.state_id or "q0"
    u0 = replace(u_init, state_id=sid)
    graph = {
        "nodes": [sid],
        "initial": sid,
        "transitions": [[sid, sid]],
        "viable_nodes": [],
        "captured_basin": [],
        "entering_capture_basin": [],
        "reachable_from_initial": [sid],
        "can_reach_viable": [],
        "shortest_viable_paths": {},
    }
    support_balance = compute_support_balance(u0, u0, (), target_locus=target_locus)
    coupling_summary = compute_coupling_summary(u0, (), claim_non_disturbance=False)
    becoming_corr = compute_becoming_correspondence(
        graph,
        support_balance,
        coupling_summary,
        (),
        causal_pass_through=False,
    )
    eff_anchors = list(lean_anchors) if lean_anchors else (
        ["Becoming.Kernel.Modal.gfp_fixed"] if status == STATUS_REJECTED_FW2 else []
    )
    op14_spec = unfolding_trajectory_to_cgg_spec(
        u0,
        trajectory={
            "nodes": [sid],
            "initial": sid,
            "transitions": [[sid, sid]],
            "viable_nodes": [],
            "captured_basin": [],
        },
        stratum=stratum,
        lean_anchors=eff_anchors,
        unmapped_slots=[f"unmapped:{g}" for g in unmapped_glyphs],
        export_lean=export_lean,
        raise_on_fw2=False,
    )
    op14_oracle = oracle_verify_verb_transition_op14(op14_spec)
    op14_wasm = None
    diff_res = None
    if differential_check:
        diff_res = differential_check_verb_transition_wasm(
            op14_spec, repo_root=repo_root, export_lean=export_lean, node_bin=node_bin
        )
        op14_wasm = diff_res.get("wasm_result")
    elif verify_wasm:
        op14_wasm = verify_verb_transition_via_cgg_wasm(
            op14_spec, repo_root=repo_root, export_lean=export_lean, node_bin=node_bin
        )
    return ComposedTrajectory(
        trajectory_id=trajectory_id,
        initial_state=u0,
        final_state=u0,
        states=(u0,),
        steps=(),
        transition_graph=graph,
        dynamical_regime=dyn_regime,
        open_future=False,
        post_fixed_capture=False,
        causal_pass_through=False,
        support_balance=support_balance,
        coupling_summary=coupling_summary,
        becoming_correspondence=becoming_corr,
        stratum=stratum,
        status=status,
        ok=(status == STATUS_UNMAPPED_YET),
        unmapped_glyphs=unmapped_glyphs,
        firewall_flags=firewall_flags,
        op14_spec=op14_spec,
        op14_oracle=op14_oracle,
        op14_wasm=op14_wasm,
        differential_check=diff_res,
        overall_certification=OVERALL_CERTIFICATION,
    )


def compose_chinese_trajectory(
    initial_state: UnfoldingState | RelationalState | Situation,
    clauses_or_text: str | Sequence[str],
    *,
    binding: SituationBinding | None = None,
    registry: VerbRegistry | None = None,
    rules: tuple[StateRule, ...] = (),
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
    target_locus: str | None = None,
    observed_locus: str | None = None,
    viable_predicate: Callable[[UnfoldingState], bool] | None = None,
    capture_predicate: Callable[[UnfoldingState], bool] | None = None,
    claim_non_disturbance: bool = False,
    lean_anchors: Sequence[str] | None = None,
    unbounded: bool = False,
    quantifier: str | None = None,
    verify_wasm: bool = False,
    differential_check: bool = False,
    export_lean: bool = False,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    trajectory_id: str = "chinese_trajectory",
    extra_transitions: Sequence[tuple[str, str]] = (),
) -> ComposedTrajectory:
    """Compile Chinese clause(s) or a multi-clause sentence into a ``ComposedTrajectory``."""
    u_init, _ = _initial_unfolding_state(initial_state)
    eff_reg = default_trajectory_registry(registry)
    eff_target = _default_target_locus(u_init, binding, target_locus)
    eff_agent = (
        binding.resolve_entity(binding.active_agent)
        if binding is not None
        else "agent"
    )

    if isinstance(clauses_or_text, str):
        clause_inputs = [clauses_or_text]
    else:
        clause_inputs = [str(c) for c in clauses_or_text]

    extracted_steps: list[dict[str, Any]] = []
    agg_stratum = Stratum.S1
    agg_unmapped: list[str] = []
    fw_flags: list[str] = []

    for clause_text in clause_inputs:
        parse_res: ParseResult = compile_chinese_sentence(
            clause_text,
            context_school=context_school,
            custom_lexicon=custom_lexicon,
            registry=eff_reg,
        )
        for ug in parse_res.unmapped_glyphs:
            if ug not in agg_unmapped:
                agg_unmapped.append(ug)

        if not parse_res.ok:
            for diag in parse_res.diagnostics:
                fw_flags.append(f"{diag.code}: {diag.message}")
            codes = [d.code for d in parse_res.diagnostics]
            if any(c.startswith("E-READ") for c in codes):
                return _blocked_parse_trajectory(
                    u_init,
                    trajectory_id=trajectory_id,
                    status=STATUS_REJECTED_READING_U,
                    dyn_regime="rejected_reading_u",
                    stratum=Stratum.U,
                    firewall_flags=tuple(fw_flags),
                    unmapped_glyphs=tuple(agg_unmapped),
                    target_locus=eff_target,
                    lean_anchors=lean_anchors or (),
                    verify_wasm=verify_wasm,
                    differential_check=differential_check,
                    export_lean=export_lean,
                    repo_root=repo_root,
                    node_bin=node_bin,
                )
            if any(c.startswith("E-FW2") for c in codes):
                return _blocked_parse_trajectory(
                    u_init,
                    trajectory_id=trajectory_id,
                    status=STATUS_REJECTED_FW2,
                    dyn_regime="rejected_fw2",
                    stratum=Stratum.S3,
                    firewall_flags=tuple(fw_flags),
                    unmapped_glyphs=tuple(agg_unmapped),
                    target_locus=eff_target,
                    lean_anchors=lean_anchors or ("Becoming.Kernel.Modal.gfp_fixed",),
                    verify_wasm=verify_wasm,
                    differential_check=differential_check,
                    export_lean=export_lean,
                    repo_root=repo_root,
                    node_bin=node_bin,
                )
            return _blocked_parse_trajectory(
                u_init,
                trajectory_id=trajectory_id,
                status=STATUS_WIRE_ERROR,
                dyn_regime="compile_error",
                stratum=agg_stratum,
                firewall_flags=tuple(fw_flags),
                unmapped_glyphs=tuple(agg_unmapped),
                target_locus=eff_target,
                lean_anchors=lean_anchors or (),
                verify_wasm=verify_wasm,
                differential_check=differential_check,
                export_lean=export_lean,
                repo_root=repo_root,
                node_bin=node_bin,
            )

        if parse_res.expr is not None:
            fw2 = check_cgg_fw2(parse_res.expr)
            if not fw2["ok"]:
                for err in fw2["errors"]:
                    fw_flags.append(f"{err['code']}: {err['message']}")
                return _blocked_parse_trajectory(
                    u_init,
                    trajectory_id=trajectory_id,
                    status=STATUS_REJECTED_FW2,
                    dyn_regime="rejected_fw2",
                    stratum=Stratum.S3,
                    firewall_flags=tuple(fw_flags),
                    unmapped_glyphs=tuple(agg_unmapped),
                    target_locus=eff_target,
                    lean_anchors=lean_anchors or ("Becoming.Kernel.Modal.gfp_fixed",),
                    verify_wasm=verify_wasm,
                    differential_check=differential_check,
                    export_lean=export_lean,
                    repo_root=repo_root,
                    node_bin=node_bin,
                )

            expr_stratum = parse_res.expr.taint.stratum
            if expr_stratum is Stratum.U:
                agg_stratum = Stratum.U
            elif expr_stratum is Stratum.S3 and agg_stratum is not Stratum.U:
                agg_stratum = Stratum.S3
            elif expr_stratum is Stratum.S2 and agg_stratum is Stratum.S1:
                agg_stratum = Stratum.S2

            extracted_steps.extend(
                _extract_steps_from_sem_expr(
                    parse_res.expr,
                    source_clause=clause_text,
                    binding=binding,
                    u_state=u_init,
                    registry=eff_reg,
                    default_target=eff_target,
                    default_agent=eff_agent,
                    inherited_stratum=expr_stratum,
                )
            )

    if agg_unmapped and not any(st.get("is_unmapped") for st in extracted_steps):
        for g in agg_unmapped:
            extracted_steps.append({
                "verb": g,
                "source_clause": ",".join(clause_inputs),
                "is_unmapped": True,
                "unmapped_glyphs": (g,),
                "stratum": agg_stratum,
                "bindings": {},
            })

    return compose_verb_sequence(
        initial_state,
        extracted_steps,
        binding=binding,
        registry=eff_reg,
        rules=rules,
        stratum=agg_stratum,
        lean_anchors=lean_anchors,
        target_locus=target_locus,
        observed_locus=observed_locus,
        viable_predicate=viable_predicate,
        capture_predicate=capture_predicate,
        claim_non_disturbance=claim_non_disturbance,
        unbounded=unbounded,
        quantifier=quantifier,
        verify_wasm=verify_wasm,
        differential_check=differential_check,
        export_lean=export_lean,
        repo_root=repo_root,
        node_bin=node_bin,
        trajectory_id=trajectory_id,
        extra_transitions=extra_transitions,
    )


def verify_trajectory_op14(
    trajectory: ComposedTrajectory,
    *,
    export_lean: bool = False,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> ComposedTrajectory:
    """Run ``differential_check_verb_transition_wasm`` on an existing ``ComposedTrajectory``."""
    if trajectory.op14_spec is None:
        raise ValueError("ComposedTrajectory has no op14_spec to verify")
    diff = differential_check_verb_transition_wasm(
        trajectory.op14_spec,
        repo_root=repo_root,
        export_lean=export_lean,
        node_bin=node_bin,
    )
    wasm = diff.get("wasm_result")
    new_status = str(wasm.get("status", trajectory.status)) if isinstance(wasm, Mapping) else trajectory.status
    new_ok = bool(wasm.get("ok")) if isinstance(wasm, Mapping) else trajectory.ok
    return replace(
        trajectory,
        op14_wasm=wasm if isinstance(wasm, dict) else trajectory.op14_wasm,
        differential_check=diff,
        status=new_status,
        ok=new_ok,
    )


__all__ = [
    "ComposedStepRecord",
    "ComposedTrajectory",
    "TRAJECTORY_VERB_SCHEMAS",
    "analyze_transition_graph",
    "compose_chinese_trajectory",
    "compose_verb_sequence",
    "compute_becoming_correspondence",
    "compute_coupling_summary",
    "compute_support_balance",
    "default_trajectory_registry",
    "verify_trajectory_op14",
]
