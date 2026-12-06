"""Open domain-neutral relational state model and multi-domain situations (`PRC8 v2`).

Replaces the alignment-hardcoded ``WorldState`` of ``PRC8 v1`` with an open
typed relational state ``RelationalState(entities, attrs, edges, views,
transitions)`` over which any domain's physics, mereology, social obligations,
epistemic perspectives, or alignment dynamics can be expressed via declarative
``StateRule``s, ``PredicateSpec`` groundings, and ``SituationBinding`` maps.

Pure Python 3.11+ standard library; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals; exact ``int`` and
``fractions.Fraction`` arithmetic throughout).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Any

from .verb_schemas import (
    AddEdge,
    AddEntity,
    AllowTransitions,
    BindCoupling,
    DeltaAttr,
    MergeEntities,
    Precondition,
    RemoveEdge,
    RemoveEntity,
    RestrictTransitions,
    SetAttr,
    SetView,
    SplitEntity,
    UpdateSupport,
    VerbRegistry,
    get_verb_schema,
)

DEFAULT_COMPARE_VERBS: tuple[str, ...] = ("指", "拿", "抓", "放", "推", "切")

_VALID_PRED_KINDS: frozenset[str] = frozenset({
    "attr",
    "edge",
    "entity",
    "view",
    "view_eq_ground",
    "quotient",
    "callable",
})

_VALID_CMP_OPS: frozenset[str] = frozenset({"==", "!=", ">", ">=", "<", "<="})

_PLACEHOLDER_RE = re.compile(r"\$([A-Za-z0-9_]+)")


def _reject_float_recursive(value: Any, context: str) -> None:
    """Reject any ``float`` anywhere inside ``value``."""
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int or Fraction")
    if isinstance(value, (tuple, list, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, context)
    elif isinstance(value, dict):
        for k, v in value.items():
            _reject_float_recursive(k, context)
            _reject_float_recursive(v, context)


def _exact_add(lhs: Any, rhs: int | Fraction) -> int | Fraction:
    """Add exact ``int`` or ``Fraction`` values without introducing ``float``."""
    if isinstance(lhs, (bool, float)) or not isinstance(lhs, (int, Fraction)):
        raise TypeError(f"DeltaAttr requires numeric int/Fraction attribute, got {type(lhs).__name__}")
    if isinstance(rhs, (bool, float)) or not isinstance(rhs, (int, Fraction)):
        raise TypeError(f"DeltaAttr requires numeric int/Fraction delta, got {type(rhs).__name__}")
    if isinstance(lhs, Fraction) or isinstance(rhs, Fraction):
        l_frac = lhs if isinstance(lhs, Fraction) else Fraction(lhs, 1)
        r_frac = rhs if isinstance(rhs, Fraction) else Fraction(rhs, 1)
        res = l_frac + r_frac
        return int(res) if res.denominator == 1 else res
    return lhs + rhs


def compare_values(actual: Any, expected: Any, op: str = "==") -> bool:
    """Compare ``actual`` against ``expected`` using ``op`` without float coercion."""
    if op not in _VALID_CMP_OPS:
        raise ValueError(f"Unsupported comparison operator {op!r}")
    if op == "==":
        return bool(actual == expected)
    if op == "!=":
        return bool(actual != expected)
    if op == ">":
        return bool(actual > expected)
    if op == ">=":
        return bool(actual >= expected)
    if op == "<":
        return bool(actual < expected)
    return bool(actual <= expected)


@dataclass(frozen=True, slots=True)
class RelationalState:
    """Open typed relational state ``(E, A, R, V, T)`` using exact arithmetic."""

    state_id: str
    entities: frozenset[str] = frozenset()
    attrs: tuple[tuple[tuple[str, str], Any], ...] = ()
    edges: frozenset[tuple[str, str, str]] = frozenset()
    views: tuple[tuple[tuple[str, str, str], Any], ...] = ()
    transitions: frozenset[tuple[str, str, str]] = frozenset()

    def __post_init__(self) -> None:
        if not isinstance(self.entities, frozenset):
            object.__setattr__(self, "entities", frozenset(self.entities))
        if not isinstance(self.edges, frozenset):
            object.__setattr__(self, "edges", frozenset(self.edges))
        if not isinstance(self.transitions, frozenset):
            object.__setattr__(self, "transitions", frozenset(self.transitions))

        dedup_attrs: dict[tuple[str, str], Any] = {}
        for k, v in self.attrs:
            _reject_float_recursive(v, f"RelationalState.attrs[{k!r}]")
            dedup_attrs[(str(k[0]), str(k[1]))] = v
        object.__setattr__(self, "attrs", tuple(dedup_attrs.items()))

        dedup_views: dict[tuple[str, str, str], Any] = {}
        for k, v in self.views:
            _reject_float_recursive(v, f"RelationalState.views[{k!r}]")
            dedup_views[(str(k[0]), str(k[1]), str(k[2]))] = v
        object.__setattr__(self, "views", tuple(dedup_views.items()))

    def has_entity(self, entity: str) -> bool:
        """Return True iff ``entity`` is present in ``entities``."""
        return entity in self.entities

    def has_attr(self, entity: str, key: str) -> bool:
        """Return True iff attribute ``(entity, key)`` is recorded."""
        for (ent, attr_key), _ in self.attrs:
            if ent == entity and attr_key == key:
                return True
        return False

    def get_attr(self, entity: str, key: str, default: Any = None) -> Any:
        """Return attribute value for ``(entity, key)``, or ``default``."""
        for (ent, attr_key), val in self.attrs:
            if ent == entity and attr_key == key:
                return val
        return default

    def has_edge(self, rel: str, src: str, dst: str) -> bool:
        """Return True iff directed edge ``(rel, src, dst)`` is present."""
        return (rel, src, dst) in self.edges

    def has_view(self, viewer: str, target: str, key: str) -> bool:
        """Return True iff observer view ``(viewer, target, key)`` is recorded."""
        for (vw, tgt, k), _ in self.views:
            if vw == viewer and tgt == target and k == key:
                return True
        return False

    def get_view(self, viewer: str, target: str, key: str, default: Any = None) -> Any:
        """Return observer view value for ``(viewer, target, key)``, or ``default``."""
        for (vw, tgt, k), val in self.views:
            if vw == viewer and tgt == target and k == key:
                return val
        return default

    def is_transition_blocked(self, entity: str, action: str) -> bool:
        """Return True iff ``(entity, action, 'blocked')`` is active in ``transitions``."""
        return (entity, action, "blocked") in self.transitions

    def with_entity(self, entity: str) -> RelationalState:
        """Return a new state containing ``entity``."""
        if entity in self.entities:
            return self
        return replace(self, entities=self.entities | {entity})

    def without_entity(self, entity: str) -> RelationalState:
        """Return a new state with ``entity`` and its incident records removed."""
        if entity not in self.entities:
            return self
        new_attrs = tuple((k, v) for k, v in self.attrs if k[0] != entity)
        new_edges = frozenset(e for e in self.edges if e[1] != entity and e[2] != entity)
        new_views = tuple((k, v) for k, v in self.views if k[0] != entity and k[1] != entity)
        new_trans = frozenset(t for t in self.transitions if t[0] != entity)
        return replace(
            self,
            entities=self.entities - {entity},
            attrs=new_attrs,
            edges=new_edges,
            views=new_views,
            transitions=new_trans,
        )

    def with_attr(self, entity: str, key: str, value: Any) -> RelationalState:
        """Return a new state with ``(entity, key)`` updated to ``value``."""
        _reject_float_recursive(value, f"with_attr({entity!r}, {key!r})")
        updated = [item for item in self.attrs if not (item[0][0] == entity and item[0][1] == key)]
        updated.append(((entity, key), value))
        return replace(self, attrs=tuple(updated))

    def with_edge(self, rel: str, src: str, dst: str) -> RelationalState:
        """Return a new state with edge ``(rel, src, dst)`` added."""
        edge = (rel, src, dst)
        if edge in self.edges:
            return self
        return replace(self, edges=self.edges | {edge})

    def without_edge(self, rel: str, src: str, dst: str) -> RelationalState:
        """Return a new state with edge ``(rel, src, dst)`` removed."""
        edge = (rel, src, dst)
        if edge not in self.edges:
            return self
        return replace(self, edges=self.edges - {edge})

    def with_view(self, viewer: str, target: str, key: str, value: Any) -> RelationalState:
        """Return a new state with ``views[(viewer, target, key)]`` set to ``value``."""
        _reject_float_recursive(value, f"with_view({viewer!r}, {target!r}, {key!r})")
        updated = [
            item
            for item in self.views
            if not (item[0][0] == viewer and item[0][1] == target and item[0][2] == key)
        ]
        updated.append(((viewer, target, key), value))
        return replace(self, views=tuple(updated))

    def with_transition_status(self, entity: str, action: str, status: str) -> RelationalState:
        """Set transition status (e.g. ``'blocked'`` / ``'allowed'``) for ``(entity, action)``."""
        filtered = frozenset(
            t for t in self.transitions if not (t[0] == entity and t[1] == action)
        )
        return replace(self, transitions=filtered | {(entity, action, status)})

    def to_unfolding_state(self) -> UnfoldingState:
        """Lift this 5-domain ``RelationalState`` losslessly into ``UnfoldingState``."""
        return UnfoldingState.from_relational_state(self)

    @classmethod
    def from_unfolding_state(cls, state: UnfoldingState) -> RelationalState:
        """Project an ``UnfoldingState`` losslessly onto 5-domain ``RelationalState``."""
        return state.to_relational_state()


_VALID_STEP_OUTCOMES: frozenset[str] = frozenset({
    "APPLIED",
    "BLOCKED_PRECONDITION",
    "UNDECIDED",
})


def _to_exact_fraction(value: Any, context: str) -> Fraction:
    """Convert ``int`` or ``Fraction`` to exact ``Fraction``; reject ``bool`` and ``float``."""
    if isinstance(value, (bool, float)) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{context} requires int or Fraction, got {type(value).__name__}")
    return value if isinstance(value, Fraction) else Fraction(value, 1)


@dataclass(frozen=True, slots=True)
class Locus:
    """Relatively enduring locus/fiber formed within the causal unfolding."""

    locus_id: str
    kind: str = "entity"
    attrs: tuple[tuple[str, Any], ...] = ()
    allowed_transitions: tuple[str, ...] = ()
    blocked_transitions: tuple[str, ...] = ()
    extra_transitions: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        if not self.locus_id:
            raise ValueError("Locus.locus_id must be non-empty")
        dedup_attrs: dict[str, Any] = {}
        for k, v in self.attrs:
            _reject_float_recursive(v, f"Locus({self.locus_id!r}).attrs[{k!r}]")
            dedup_attrs[str(k)] = v
        object.__setattr__(
            self,
            "attrs",
            tuple(sorted(dedup_attrs.items(), key=lambda kv: kv[0])),
        )
        object.__setattr__(
            self,
            "allowed_transitions",
            tuple(sorted({str(a) for a in self.allowed_transitions})),
        )
        object.__setattr__(
            self,
            "blocked_transitions",
            tuple(sorted({str(a) for a in self.blocked_transitions})),
        )
        object.__setattr__(
            self,
            "extra_transitions",
            tuple(sorted({(str(act), str(st)) for act, st in self.extra_transitions})),
        )


@dataclass(frozen=True, slots=True)
class Coupling:
    """Immanent causal coupling between two loci inside the unfolding."""

    observer_locus: str
    observed_locus: str
    fiber_map: tuple[tuple[str, Any], ...] = ()
    disturbance: tuple[tuple[str, Any], ...] = ()

    def __post_init__(self) -> None:
        dedup_fiber: dict[str, Any] = {}
        for k, v in self.fiber_map:
            _reject_float_recursive(
                v,
                f"Coupling({self.observer_locus!r}->{self.observed_locus!r}).fiber_map[{k!r}]",
            )
            dedup_fiber[str(k)] = v
        object.__setattr__(
            self,
            "fiber_map",
            tuple(sorted(dedup_fiber.items(), key=lambda kv: kv[0])),
        )
        dedup_dist: dict[str, Any] = {}
        for k, v in self.disturbance:
            _reject_float_recursive(
                v,
                f"Coupling({self.observer_locus!r}->{self.observed_locus!r}).disturbance[{k!r}]",
            )
            dedup_dist[str(k)] = v
        object.__setattr__(
            self,
            "disturbance",
            tuple(sorted(dedup_dist.items(), key=lambda kv: kv[0])),
        )

    @property
    def is_classical(self) -> bool:
        """Return True iff coupling has zero backaction/disturbance."""
        return len(self.disturbance) == 0

    def has_fiber(self, key: str) -> bool:
        """Return True iff ``key`` is recorded in ``fiber_map``."""
        for k, _ in self.fiber_map:
            if k == key:
                return True
        return False

    def get_fiber(self, key: str, default: Any = None) -> Any:
        """Return fiber projection value for ``key``, or ``default``."""
        for k, v in self.fiber_map:
            if k == key:
                return v
        return default


@dataclass(frozen=True, slots=True)
class TransitionStep:
    """Explicit transition step recorded in ``UnfoldingState.step_relation``."""

    step_id: str
    verb: str
    actor_locus: str
    target_locus: str
    preconditions_checked: tuple[str, ...] = ()
    couplings_activated: tuple[tuple[str, str], ...] = ()
    support_delta: tuple[tuple[str, Fraction], ...] = ()
    outcome_status: str = "APPLIED"

    def __post_init__(self) -> None:
        if self.outcome_status not in _VALID_STEP_OUTCOMES:
            raise ValueError(
                f"TransitionStep.outcome_status must be in {sorted(_VALID_STEP_OUTCOMES)}; "
                f"got {self.outcome_status!r}"
            )
        object.__setattr__(
            self,
            "preconditions_checked",
            tuple(str(p) for p in self.preconditions_checked),
        )
        object.__setattr__(
            self,
            "couplings_activated",
            tuple((str(a), str(b)) for a, b in self.couplings_activated),
        )
        norm_deltas = tuple(
            (str(ch), _to_exact_fraction(delta, f"TransitionStep.support_delta[{ch!r}]"))
            for ch, delta in self.support_delta
        )
        object.__setattr__(self, "support_delta", norm_deltas)


@dataclass(frozen=True, slots=True)
class SupportFlow:
    """Directed support channel between loci with exact rational capacity and rate."""

    source_locus: str
    sink_locus: str
    channel: str
    capacity: Fraction
    flow_rate: Fraction
    depleted: bool = False

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "capacity",
            _to_exact_fraction(self.capacity, "SupportFlow.capacity"),
        )
        object.__setattr__(
            self,
            "flow_rate",
            _to_exact_fraction(self.flow_rate, "SupportFlow.flow_rate"),
        )
        object.__setattr__(self, "depleted", bool(self.depleted))


@dataclass(frozen=True, slots=True)
class UnfoldingState:
    """Immanent causal unfolding state ``(Loci, Edges, Couplings, StepRelation, SupportFlows)``."""

    state_id: str
    loci: tuple[tuple[str, Locus], ...] = ()
    edges: frozenset[tuple[str, str, str]] = frozenset()
    couplings: tuple[Coupling, ...] = ()
    step_relation: tuple[TransitionStep, ...] = ()
    support_flows: tuple[SupportFlow, ...] = ()

    def __post_init__(self) -> None:
        dedup_loci: dict[str, Locus] = {}
        for lid, locus in self.loci:
            if str(lid) != locus.locus_id:
                raise ValueError(
                    f"UnfoldingState.loci key {lid!r} does not match locus_id {locus.locus_id!r}"
                )
            dedup_loci[locus.locus_id] = locus
        object.__setattr__(
            self,
            "loci",
            tuple(sorted(dedup_loci.items(), key=lambda kv: kv[0])),
        )
        object.__setattr__(
            self,
            "edges",
            frozenset((str(r), str(s), str(d)) for r, s, d in self.edges),
        )
        merged_couplings: dict[tuple[str, str], Coupling] = {}
        for c in self.couplings:
            pair = (c.observer_locus, c.observed_locus)
            if pair in merged_couplings:
                prev = merged_couplings[pair]
                fmap = dict(prev.fiber_map)
                fmap.update(c.fiber_map)
                dmap = dict(prev.disturbance)
                dmap.update(c.disturbance)
                merged_couplings[pair] = Coupling(
                    observer_locus=pair[0],
                    observed_locus=pair[1],
                    fiber_map=tuple(fmap.items()),
                    disturbance=tuple(dmap.items()),
                )
            else:
                merged_couplings[pair] = c
        object.__setattr__(
            self,
            "couplings",
            tuple(
                merged_couplings[k]
                for k in sorted(merged_couplings.keys())
            ),
        )
        object.__setattr__(self, "step_relation", tuple(self.step_relation))
        dedup_flows: dict[tuple[str, str, str], SupportFlow] = {}
        for fl in self.support_flows:
            dedup_flows[(fl.source_locus, fl.sink_locus, fl.channel)] = fl
        object.__setattr__(
            self,
            "support_flows",
            tuple(dedup_flows[k] for k in sorted(dedup_flows.keys())),
        )

    def has_locus(self, locus_id: str) -> bool:
        """Return True iff ``locus_id`` is present in ``loci``."""
        for lid, _ in self.loci:
            if lid == locus_id:
                return True
        return False

    def has_entity(self, entity: str) -> bool:
        """Alias for ``has_locus`` matching ``RelationalState.has_entity``."""
        return self.has_locus(entity)

    def get_locus(self, locus_id: str) -> Locus | None:
        """Return ``Locus`` for ``locus_id``, or ``None``."""
        for lid, locus in self.loci:
            if lid == locus_id:
                return locus
        return None

    def has_attr(self, entity: str, key: str) -> bool:
        """Return True iff ``(entity, key)`` is recorded on ``Locus``."""
        locus = self.get_locus(entity)
        if locus is None:
            return False
        if key == "__locus_kind__":
            return locus.kind != "entity"
        for k, _ in locus.attrs:
            if k == key:
                return True
        return False

    def get_attr(self, entity: str, key: str, default: Any = None) -> Any:
        """Return attribute value for ``(entity, key)``, or ``default``."""
        locus = self.get_locus(entity)
        if locus is None:
            return default
        if key == "__locus_kind__":
            return locus.kind if locus.kind != "entity" else default
        for k, v in locus.attrs:
            if k == key:
                return v
        return default

    def has_edge(self, rel: str, src: str, dst: str) -> bool:
        """Return True iff directed edge ``(rel, src, dst)`` is present."""
        return (rel, src, dst) in self.edges

    def has_coupling(self, observer_locus: str, observed_locus: str) -> bool:
        """Return True iff a ``Coupling`` exists for ``(observer_locus, observed_locus)``."""
        return self.get_coupling(observer_locus, observed_locus) is not None

    def get_coupling(self, observer_locus: str, observed_locus: str) -> Coupling | None:
        """Return ``Coupling`` for ``(observer_locus, observed_locus)``, or ``None``."""
        for c in self.couplings:
            if c.observer_locus == observer_locus and c.observed_locus == observed_locus:
                return c
        return None

    def has_view(self, viewer: str, target: str, key: str) -> bool:
        """Return True iff ``Coupling(viewer, target)`` records ``key`` in ``fiber_map``."""
        coupling = self.get_coupling(viewer, target)
        return coupling is not None and coupling.has_fiber(key)

    def get_view(self, viewer: str, target: str, key: str, default: Any = None) -> Any:
        """Return ``Coupling(viewer, target).fiber_map[key]``, or ``default``."""
        coupling = self.get_coupling(viewer, target)
        if coupling is None:
            return default
        return coupling.get_fiber(key, default)

    def is_transition_blocked(self, entity: str, action: str) -> bool:
        """Return True iff ``action`` is in ``blocked_transitions`` for ``entity``."""
        locus = self.get_locus(entity)
        if locus is None:
            return False
        return action in locus.blocked_transitions

    def with_locus(self, locus_id: str, kind: str = "entity") -> UnfoldingState:
        """Return a new state containing ``locus_id``."""
        existing = self.get_locus(locus_id)
        if existing is not None:
            if kind == "entity" or existing.kind == kind:
                return self
            updated_loci = [
                (lid, replace(loc, kind=kind) if lid == locus_id else loc)
                for lid, loc in self.loci
            ]
            return replace(self, loci=tuple(updated_loci))
        new_locus = Locus(locus_id=locus_id, kind=kind)
        return replace(self, loci=(*self.loci, (locus_id, new_locus)))

    def with_entity(self, entity: str) -> UnfoldingState:
        """Alias for ``with_locus`` matching ``RelationalState.with_entity``."""
        return self.with_locus(entity)

    def without_locus(self, locus_id: str) -> UnfoldingState:
        """Return a new state with ``locus_id`` and its incident records removed."""
        if not self.has_locus(locus_id):
            return self
        new_loci = tuple((lid, loc) for lid, loc in self.loci if lid != locus_id)
        new_edges = frozenset(
            e for e in self.edges if e[1] != locus_id and e[2] != locus_id
        )
        new_couplings = tuple(
            c
            for c in self.couplings
            if c.observer_locus != locus_id and c.observed_locus != locus_id
        )
        new_flows = tuple(
            f
            for f in self.support_flows
            if f.source_locus != locus_id and f.sink_locus != locus_id
        )
        return replace(
            self,
            loci=new_loci,
            edges=new_edges,
            couplings=new_couplings,
            support_flows=new_flows,
        )

    def without_entity(self, entity: str) -> UnfoldingState:
        """Alias for ``without_locus`` matching ``RelationalState.without_entity``."""
        return self.without_locus(entity)

    def with_attr(self, entity: str, key: str, value: Any) -> UnfoldingState:
        """Return a new state with ``(entity, key)`` updated to ``value``."""
        _reject_float_recursive(value, f"UnfoldingState.with_attr({entity!r}, {key!r})")
        cur = self.with_locus(entity)
        updated_loci: list[tuple[str, Locus]] = []
        for lid, loc in cur.loci:
            if lid != entity:
                updated_loci.append((lid, loc))
                continue
            if key == "__locus_kind__":
                updated_loci.append((lid, replace(loc, kind=str(value))))
            else:
                amap = dict(loc.attrs)
                amap[key] = value
                updated_loci.append((lid, replace(loc, attrs=tuple(amap.items()))))
        return replace(cur, loci=tuple(updated_loci))

    def with_edge(self, rel: str, src: str, dst: str) -> UnfoldingState:
        """Return a new state with edge ``(rel, src, dst)`` added."""
        edge = (rel, src, dst)
        if edge in self.edges:
            return self
        return replace(self, edges=self.edges | {edge})

    def without_edge(self, rel: str, src: str, dst: str) -> UnfoldingState:
        """Return a new state with edge ``(rel, src, dst)`` removed."""
        edge = (rel, src, dst)
        if edge not in self.edges:
            return self
        return replace(self, edges=self.edges - {edge})

    def with_coupling(self, coupling: Coupling) -> UnfoldingState:
        """Insert or replace ``coupling`` keyed by ``(observer_locus, observed_locus)``."""
        filtered = [
            c
            for c in self.couplings
            if not (
                c.observer_locus == coupling.observer_locus
                and c.observed_locus == coupling.observed_locus
            )
        ]
        filtered.append(coupling)
        return replace(self, couplings=tuple(filtered))

    def with_view(
        self,
        viewer: str,
        target: str,
        key: str,
        value: Any,
        *,
        disturbance: tuple[tuple[str, Any], ...] = (),
    ) -> UnfoldingState:
        """Update immanent ``Coupling(viewer, target)`` with ``(key, value)`` and optional disturbance."""
        _reject_float_recursive(value, f"UnfoldingState.with_view({viewer!r}, {target!r}, {key!r})")
        existing = self.get_coupling(viewer, target)
        fmap = dict(existing.fiber_map) if existing is not None else {}
        fmap[key] = value
        dmap = dict(existing.disturbance) if existing is not None else {}
        for dk, dv in disturbance:
            dmap[str(dk)] = dv
        new_coupling = Coupling(
            observer_locus=viewer,
            observed_locus=target,
            fiber_map=tuple(fmap.items()),
            disturbance=tuple(dmap.items()),
        )
        return self.with_coupling(new_coupling)

    def with_transition_status(self, entity: str, action: str, status: str) -> UnfoldingState:
        """Set transition status (e.g. ``'blocked'`` / ``'allowed'``) for ``(entity, action)``."""
        cur = self.with_locus(entity)
        updated_loci: list[tuple[str, Locus]] = []
        for lid, loc in cur.loci:
            if lid != entity:
                updated_loci.append((lid, loc))
                continue
            allowed = [a for a in loc.allowed_transitions if a != action]
            blocked = [a for a in loc.blocked_transitions if a != action]
            extra = [(a, s) for a, s in loc.extra_transitions if a != action]
            if status == "allowed":
                allowed.append(action)
            elif status == "blocked":
                blocked.append(action)
            else:
                extra.append((action, status))
            updated_loci.append(
                (
                    lid,
                    replace(
                        loc,
                        allowed_transitions=tuple(allowed),
                        blocked_transitions=tuple(blocked),
                        extra_transitions=tuple(extra),
                    ),
                )
            )
        return replace(cur, loci=tuple(updated_loci))

    def with_support_flow(self, flow: SupportFlow) -> UnfoldingState:
        """Insert or replace a ``SupportFlow`` keyed by ``(source_locus, sink_locus, channel)``."""
        filtered = [
            f
            for f in self.support_flows
            if not (
                f.source_locus == flow.source_locus
                and f.sink_locus == flow.sink_locus
                and f.channel == flow.channel
            )
        ]
        filtered.append(flow)
        return replace(self, support_flows=tuple(filtered))

    def with_step(self, step: TransitionStep) -> UnfoldingState:
        """Append a ``TransitionStep`` to ``step_relation``."""
        return replace(self, step_relation=(*self.step_relation, step))

    def to_relational_state(self) -> RelationalState:
        """Project this ``UnfoldingState`` losslessly onto 5-domain ``RelationalState``."""
        entities = frozenset(locus_id for locus_id, _ in self.loci)
        attrs_list: list[tuple[tuple[str, str], Any]] = []
        trans_set: set[tuple[str, str, str]] = set()

        for locus_id, locus in self.loci:
            if locus.kind != "entity":
                locus_attr_items = sorted(
                    [*locus.attrs, ("__locus_kind__", locus.kind)],
                    key=lambda kv: kv[0],
                )
            else:
                locus_attr_items = list(locus.attrs)
            for k, v in locus_attr_items:
                attrs_list.append(((locus_id, k), v))
            for act in locus.allowed_transitions:
                trans_set.add((locus_id, act, "allowed"))
            for act in locus.blocked_transitions:
                trans_set.add((locus_id, act, "blocked"))
            for act, status in locus.extra_transitions:
                trans_set.add((locus_id, act, status))

        views_list: list[tuple[tuple[str, str, str], Any]] = []
        for coupling in self.couplings:
            for k, v in coupling.fiber_map:
                views_list.append(
                    ((coupling.observer_locus, coupling.observed_locus, k), v)
                )

        return RelationalState(
            state_id=self.state_id,
            entities=entities,
            attrs=tuple(attrs_list),
            edges=self.edges,
            views=tuple(views_list),
            transitions=frozenset(trans_set),
        )

    @classmethod
    def from_relational_state(cls, rel_state: RelationalState) -> UnfoldingState:
        """Lift a 5-domain ``RelationalState`` losslessly into ``UnfoldingState``."""
        entity_names: set[str] = set(rel_state.entities)
        attrs_by_ent: dict[str, dict[str, Any]] = {}
        kind_by_ent: dict[str, str] = {}
        for (ent, key), val in rel_state.attrs:
            entity_names.add(ent)
            if key == "__locus_kind__":
                kind_by_ent[ent] = str(val)
            else:
                attrs_by_ent.setdefault(ent, {})[key] = val

        allowed_by_ent: dict[str, list[str]] = {}
        blocked_by_ent: dict[str, list[str]] = {}
        extra_by_ent: dict[str, list[tuple[str, str]]] = {}
        for ent, act, status in rel_state.transitions:
            entity_names.add(ent)
            if status == "allowed":
                allowed_by_ent.setdefault(ent, []).append(act)
            elif status == "blocked":
                blocked_by_ent.setdefault(ent, []).append(act)
            else:
                extra_by_ent.setdefault(ent, []).append((act, status))

        loci_list: list[tuple[str, Locus]] = []
        for ent in sorted(entity_names):
            ent_attrs = tuple(sorted(attrs_by_ent.get(ent, {}).items(), key=lambda kv: kv[0]))
            locus = Locus(
                locus_id=ent,
                kind=kind_by_ent.get(ent, "entity"),
                attrs=ent_attrs,
                allowed_transitions=tuple(sorted(allowed_by_ent.get(ent, ()))),
                blocked_transitions=tuple(sorted(blocked_by_ent.get(ent, ()))),
                extra_transitions=tuple(sorted(extra_by_ent.get(ent, ()))),
            )
            loci_list.append((ent, locus))

        fibers_by_pair: dict[tuple[str, str], dict[str, Any]] = {}
        for (obs, tgt, key), val in rel_state.views:
            fibers_by_pair.setdefault((obs, tgt), {})[key] = val

        couplings_list = tuple(
            Coupling(
                observer_locus=obs,
                observed_locus=tgt,
                fiber_map=tuple(sorted(fmap.items(), key=lambda kv: kv[0])),
                disturbance=(),
            )
            for (obs, tgt), fmap in sorted(fibers_by_pair.items())
        )

        return cls(
            state_id=rel_state.state_id,
            loci=tuple(loci_list),
            edges=rel_state.edges,
            couplings=couplings_list,
            step_relation=(),
            support_flows=(),
        )


def relational_states_equivalent(a: RelationalState, b: RelationalState) -> bool:
    """Return True iff ``a`` and ``b`` agree across all 5 relational domains (order-invariant)."""
    return (
        a.state_id == b.state_id
        and a.entities == b.entities
        and a.edges == b.edges
        and a.transitions == b.transitions
        and dict(a.attrs) == dict(b.attrs)
        and dict(a.views) == dict(b.views)
    )


@dataclass(frozen=True, slots=True)
class StateRule:
    """Domain dynamical / physical / social / epistemic transition law."""

    name: str
    apply_fn: Any


@dataclass(frozen=True, slots=True)
class PredicateSpec:
    """Declarative grounding of a concept/predicate label onto ``RelationalState``."""

    kind: str
    subject: str = ""
    key_or_rel: str = ""
    target_or_value: Any = True
    op: str = "=="
    required_obs: tuple[str, ...] = ()
    check_fn: Any = None

    def __post_init__(self) -> None:
        if self.kind not in _VALID_PRED_KINDS:
            raise ValueError(
                f"PredicateSpec.kind must be in {sorted(_VALID_PRED_KINDS)}; got {self.kind!r}"
            )
        if self.op not in _VALID_CMP_OPS:
            raise ValueError(
                f"PredicateSpec.op must be in {sorted(_VALID_CMP_OPS)}; got {self.op!r}"
            )
        _reject_float_recursive(self.target_or_value, "PredicateSpec.target_or_value")


@dataclass(frozen=True, slots=True)
class SituationBinding:
    """Tarski interpretation map ``I`` grounding Chinese symbols onto a ``Situation``."""

    domain: str
    entity_map: tuple[tuple[str, str], ...] = ()
    attr_map: tuple[tuple[str, str], ...] = ()
    edge_map: tuple[tuple[str, str], ...] = ()
    pred_map: tuple[tuple[str, PredicateSpec], ...] = ()
    role_defs: tuple[tuple[str, Any], ...] = ()
    direction_deltas: tuple[tuple[str, int | Fraction], ...] = ()
    observable_reqs: tuple[tuple[str, tuple[str, ...]], ...] = ()
    active_agent: str = "agent"
    active_target: str = "target"
    active_recipient: str = "recipient"
    active_owner: str = "owner"
    active_prop: str = "prop"
    available_observables: frozenset[str] = frozenset({
        "surface",
        "bottom",
        "external",
        "reserve",
        "inflow",
        "self",
    })

    def __post_init__(self) -> None:
        for dir_lbl, delta in self.direction_deltas:
            if isinstance(delta, (bool, float)) or not isinstance(delta, (int, Fraction)):
                raise TypeError(
                    f"direction_deltas[{dir_lbl!r}] requires int or Fraction, got {type(delta).__name__}"
                )

    def resolve_entity(self, label: str) -> str:
        """Resolve a Chinese entity/slot label via ``entity_map``, falling back to ``label``."""
        for src, dst in self.entity_map:
            if src == label:
                return dst
        return label

    def resolve_attr(self, label: str) -> str:
        """Resolve an attribute label via ``attr_map``, falling back to ``label``."""
        for src, dst in self.attr_map:
            if src == label:
                return dst
        return label

    def resolve_edge(self, label: str) -> str:
        """Resolve a relation label via ``edge_map``, falling back to ``label``."""
        for src, dst in self.edge_map:
            if src == label:
                return dst
        return label

    def get_pred(self, label: str) -> PredicateSpec | None:
        """Return grounded ``PredicateSpec`` for ``label``, or ``None``."""
        for key, spec in self.pred_map:
            if key == label:
                return spec
        return None

    def get_role_def(self, label: str) -> Any:
        """Return constitutive role definition (``SemExpr`` or ``PredicateSpec``), or ``None``."""
        for key, val in self.role_defs:
            if key == label:
                return val
        return None

    def get_direction_delta(self, label: str) -> int | Fraction | None:
        """Return numeric delta for directional label ``label``, or ``None``."""
        for key, val in self.direction_deltas:
            if key == label:
                return val
        return None

    def direction_delta_dict(self) -> dict[str, int | Fraction]:
        """Return ``direction_deltas`` as a dictionary."""
        return dict(self.direction_deltas)

    def required_observables_for(self, label: str) -> tuple[str, ...]:
        """Return observable requirements declared for ``label``."""
        reqs: list[str] = []
        for key, obs_tuple in self.observable_reqs:
            if key == label:
                for obs in obs_tuple:
                    if obs not in reqs:
                        reqs.append(obs)
        spec = self.get_pred(label)
        if spec is not None:
            for obs in spec.required_obs:
                if obs not in reqs:
                    reqs.append(obs)
        return tuple(reqs)

    def has_observable(self, obs_name: str, situation: Situation | None = None) -> bool:
        """Return True iff ``obs_name`` is available in binding and not missing in ``situation``."""
        if obs_name not in self.available_observables:
            return False
        if situation is not None and obs_name in situation.missing_observations:
            return False
        return True


@dataclass(frozen=True, slots=True)
class Situation:
    """Finite situational transition system with open relational states and rules."""

    name: str
    domain: str
    states: tuple[RelationalState, ...]
    state_transitions: tuple[tuple[str, str, str], ...] = ()
    dynamics_rules: tuple[StateRule, ...] = ()
    horizon: int = 16
    missing_observations: tuple[str, ...] = ()
    obs_attr: str = "obs_sig"
    ground_attr: str = "ground_ok"
    quotient_entity: str = "system"

    def initial_state(self) -> RelationalState:
        """Return the initial state of this situation."""
        if not self.states:
            raise ValueError(f"Situation {self.name!r} has no states")
        return self.states[0]

    def state_by_id(self, state_id: str) -> RelationalState | None:
        """Lookup a state by ``state_id``."""
        for state in self.states:
            if state.state_id == state_id:
                return state
        return None

    def apply_rules(self, state: RelationalState | UnfoldingState, max_steps: int = 8) -> RelationalState | UnfoldingState:
        """Apply ``dynamics_rules`` until fixed point or ``max_steps``."""
        return apply_state_rules(state, self.dynamics_rules, max_steps=max_steps)


def apply_state_rules_unfolding(
    state: UnfoldingState,
    rules: tuple[StateRule, ...],
    *,
    max_steps: int = 8,
) -> UnfoldingState:
    """Apply ``rules`` to an ``UnfoldingState`` while preserving disturbance, steps, and flows."""
    if not rules:
        return state
    rel = state.to_relational_state()
    nxt_rel = apply_state_rules(rel, rules, max_steps=max_steps)
    lifted = UnfoldingState.from_relational_state(nxt_rel)
    dist_by_pair = {
        (c.observer_locus, c.observed_locus): c.disturbance
        for c in state.couplings
        if c.disturbance
    }
    if dist_by_pair:
        seen_pairs: set[tuple[str, str]] = set()
        merged_couplings: list[Coupling] = []
        for c in lifted.couplings:
            pair = (c.observer_locus, c.observed_locus)
            seen_pairs.add(pair)
            dist = dist_by_pair.get(pair, ())
            merged_couplings.append(replace(c, disturbance=dist) if dist else c)
        for pair, dist in dist_by_pair.items():
            if pair not in seen_pairs:
                merged_couplings.append(
                    Coupling(
                        observer_locus=pair[0],
                        observed_locus=pair[1],
                        fiber_map=(),
                        disturbance=dist,
                    )
                )
        lifted = replace(lifted, couplings=tuple(merged_couplings))
    return replace(
        lifted,
        step_relation=state.step_relation,
        support_flows=state.support_flows,
    )


def apply_state_rules(
    state: RelationalState | UnfoldingState,
    rules: tuple[StateRule, ...],
    *,
    max_steps: int = 8,
) -> RelationalState | UnfoldingState:
    """Apply ``rules`` iteratively until fixed point or ``max_steps``."""
    if isinstance(state, UnfoldingState):
        return apply_state_rules_unfolding(state, rules, max_steps=max_steps)
    if not rules:
        return state
    cur = state
    for _ in range(max(1, max_steps)):
        nxt = cur
        for rule in rules:
            nxt = rule.apply_fn(nxt)
        if nxt == cur:
            break
        cur = nxt
    return cur


def _resolve_placeholder(text: str, role_env: dict[str, str]) -> str:
    """Resolve ``$role`` and ``$role_partK`` placeholders against ``role_env``."""
    if not text.startswith("$"):
        return text
    key = text[1:]
    if key in role_env:
        return role_env[key]
    if "_part" in key:
        base, _, suffix = key.rpartition("_part")
        if base in role_env and suffix:
            return f"{role_env[base]}_part{suffix}"

    def _sub(match: re.Match[str]) -> str:
        tok = match.group(1)
        if tok in role_env:
            return role_env[tok]
        return match.group(0)

    return _PLACEHOLDER_RE.sub(_sub, text)


def _resolve_op_value(value: Any, role_env: dict[str, str]) -> Any:
    if isinstance(value, str) and value.startswith("$"):
        return _resolve_placeholder(value, role_env)
    return value


def check_preconditions(
    state: RelationalState,
    preconditions: tuple[Precondition, ...],
    role_env: dict[str, str],
) -> tuple[bool, tuple[str, ...]]:
    """Verify ``preconditions`` on ``state`` under ``role_env``."""
    failures: list[str] = []
    for pre in preconditions:
        subj = _resolve_placeholder(pre.subject, role_env)
        tgt_val = _resolve_op_value(pre.target_or_value, role_env)
        if pre.kind == "entity":
            raw_ok = state.has_entity(subj) == bool(tgt_val)
        elif pre.kind == "edge":
            raw_ok = state.has_edge(pre.key_or_rel, subj, str(tgt_val))
        elif pre.kind == "attr":
            if not state.has_attr(subj, pre.key_or_rel):
                raw_ok = False
            else:
                raw_ok = state.get_attr(subj, pre.key_or_rel) == tgt_val
        elif pre.kind == "view":
            viewer = subj
            target = str(role_env.get("target", role_env.get("prop", "target")))
            if not state.has_view(viewer, target, pre.key_or_rel):
                raw_ok = False
            else:
                raw_ok = state.get_view(viewer, target, pre.key_or_rel) == tgt_val
        else:
            raw_ok = False

        ok = (not raw_ok) if pre.negate else raw_ok
        if not ok:
            failures.append(
                f"precondition_failed:{pre.kind}:{subj}.{pre.key_or_rel}"
                f"(negate={pre.negate})"
            )
    return (len(failures) == 0, tuple(failures))


def apply_graph_ops(
    state: RelationalState,
    ops: tuple[Any, ...],
    role_env: dict[str, str],
    direction_deltas: dict[str, int | Fraction] | None = None,
    rules: tuple[StateRule, ...] = (),
) -> RelationalState:
    """Execute a sequence of ``GraphOp`` transformations and stabilize via ``rules``."""
    cur = state
    dir_map = direction_deltas or {}

    for op in ops:
        if isinstance(op, AddEntity):
            ent = _resolve_placeholder(op.entity, role_env)
            cur = cur.with_entity(ent)

        elif isinstance(op, RemoveEntity):
            ent = _resolve_placeholder(op.entity, role_env)
            cur = cur.without_entity(ent)

        elif isinstance(op, SplitEntity):
            src = _resolve_placeholder(op.source, role_env)
            parts = tuple(_resolve_placeholder(p, role_env) for p in op.parts)
            if not parts:
                parts = (f"{src}_part1", f"{src}_part2")
            for part in parts:
                cur = cur.with_entity(part).with_edge(op.part_rel, part, src)
            cur = cur.with_attr(src, "intact", False).with_attr(src, "orig_intact", False)

        elif isinstance(op, MergeEntities):
            tgt = _resolve_placeholder(op.target, role_env)
            parts = tuple(_resolve_placeholder(p, role_env) for p in op.parts)
            if not parts:
                parts = tuple(sorted(e[1] for e in cur.edges if e[2] == tgt and e[1] != tgt))
            for part in parts:
                cur = cur.without_entity(part)
            cur = cur.with_entity(tgt)
            prev_seam = cur.get_attr(tgt, op.seam_attr, 0)
            cur = cur.with_attr(tgt, op.seam_attr, _exact_add(prev_seam, 1))
            cur = cur.with_attr(tgt, "intact", True).with_attr(tgt, "orig_intact", False)

        elif isinstance(op, AddEdge):
            src = _resolve_placeholder(op.src, role_env)
            dst = _resolve_placeholder(op.dst, role_env)
            cur = cur.with_edge(op.rel, src, dst)

        elif isinstance(op, RemoveEdge):
            src = _resolve_placeholder(op.src, role_env)
            dst = _resolve_placeholder(op.dst, role_env)
            cur = cur.without_edge(op.rel, src, dst)

        elif isinstance(op, SetAttr):
            ent = _resolve_placeholder(op.entity, role_env)
            val = _resolve_op_value(op.value, role_env)
            cur = cur.with_attr(ent, op.key, val)

        elif isinstance(op, DeltaAttr):
            ent = _resolve_placeholder(op.entity, role_env)
            eff_delta: int | Fraction = op.delta
            if op.delta_role is not None:
                role_val = role_env.get(op.delta_role)
                if isinstance(role_val, str) and role_val in dir_map:
                    eff_delta = dir_map[role_val]
                elif isinstance(role_val, (int, Fraction)) and not isinstance(role_val, bool):
                    eff_delta = role_val
            base_val = cur.get_attr(ent, op.key, 0)
            cur = cur.with_attr(ent, op.key, _exact_add(base_val, eff_delta))

        elif isinstance(op, SetView):
            viewer = _resolve_placeholder(op.viewer, role_env)
            target = _resolve_placeholder(op.target, role_env)
            val = _resolve_op_value(op.value, role_env)
            cur = cur.with_view(viewer, target, op.key, val)

        elif isinstance(op, RestrictTransitions):
            ent = _resolve_placeholder(op.entity, role_env)
            for act in op.blocked_actions:
                cur = cur.with_transition_status(ent, act, "blocked")

        elif isinstance(op, AllowTransitions):
            ent = _resolve_placeholder(op.entity, role_env)
            for act in op.allowed_actions:
                cur = cur.with_transition_status(ent, act, "allowed")

        elif isinstance(op, BindCoupling):
            obs = _resolve_placeholder(op.observer, role_env)
            tgt = _resolve_placeholder(op.observed, role_env)
            val = _resolve_op_value(op.value, role_env)
            cur = cur.with_view(obs, tgt, op.key, val)

        elif isinstance(op, UpdateSupport):
            src = _resolve_placeholder(op.source, role_env)
            flow_key = f"support:{op.channel}"
            base_rate = cur.get_attr(src, flow_key, Fraction(0, 1))
            cur = cur.with_attr(src, flow_key, _exact_add(base_rate, op.delta))

        else:
            raise TypeError(f"Unsupported GraphOp {type(op).__name__}")

    return apply_state_rules(cur, rules)


def apply_graph_ops_unfolding(
    state: UnfoldingState,
    ops: tuple[Any, ...],
    role_env: dict[str, str],
    direction_deltas: dict[str, int | Fraction] | None = None,
    rules: tuple[StateRule, ...] = (),
    *,
    disturbance_keys: tuple[str, ...] = (),
) -> UnfoldingState:
    """Execute ``GraphOp``s natively on ``UnfoldingState`` and stabilize via ``rules``."""
    cur = state
    dir_map = direction_deltas or {}

    for op in ops:
        if isinstance(op, AddEntity):
            ent = _resolve_placeholder(op.entity, role_env)
            cur = cur.with_locus(ent, kind=op.kind)

        elif isinstance(op, RemoveEntity):
            ent = _resolve_placeholder(op.entity, role_env)
            cur = cur.without_locus(ent)

        elif isinstance(op, SplitEntity):
            src = _resolve_placeholder(op.source, role_env)
            parts = tuple(_resolve_placeholder(p, role_env) for p in op.parts)
            if not parts:
                parts = (f"{src}_part1", f"{src}_part2")
            for part in parts:
                cur = cur.with_locus(part).with_edge(op.part_rel, part, src)
            cur = cur.with_attr(src, "intact", False).with_attr(src, "orig_intact", False)

        elif isinstance(op, MergeEntities):
            tgt = _resolve_placeholder(op.target, role_env)
            parts = tuple(_resolve_placeholder(p, role_env) for p in op.parts)
            if not parts:
                parts = tuple(sorted(e[1] for e in cur.edges if e[2] == tgt and e[1] != tgt))
            for part in parts:
                cur = cur.without_locus(part)
            cur = cur.with_locus(tgt)
            prev_seam = cur.get_attr(tgt, op.seam_attr, 0)
            cur = cur.with_attr(tgt, op.seam_attr, _exact_add(prev_seam, 1))
            cur = cur.with_attr(tgt, "intact", True).with_attr(tgt, "orig_intact", False)

        elif isinstance(op, AddEdge):
            src = _resolve_placeholder(op.src, role_env)
            dst = _resolve_placeholder(op.dst, role_env)
            cur = cur.with_edge(op.rel, src, dst)

        elif isinstance(op, RemoveEdge):
            src = _resolve_placeholder(op.src, role_env)
            dst = _resolve_placeholder(op.dst, role_env)
            cur = cur.without_edge(op.rel, src, dst)

        elif isinstance(op, SetAttr):
            ent = _resolve_placeholder(op.entity, role_env)
            val = _resolve_op_value(op.value, role_env)
            cur = cur.with_attr(ent, op.key, val)

        elif isinstance(op, DeltaAttr):
            ent = _resolve_placeholder(op.entity, role_env)
            eff_delta: int | Fraction = op.delta
            if op.delta_role is not None:
                role_val = role_env.get(op.delta_role)
                if isinstance(role_val, str) and role_val in dir_map:
                    eff_delta = dir_map[role_val]
                elif isinstance(role_val, (int, Fraction)) and not isinstance(role_val, bool):
                    eff_delta = role_val
            base_val = cur.get_attr(ent, op.key, 0)
            cur = cur.with_attr(ent, op.key, _exact_add(base_val, eff_delta))

        elif isinstance(op, SetView):
            viewer = _resolve_placeholder(op.viewer, role_env)
            target = _resolve_placeholder(op.target, role_env)
            val = _resolve_op_value(op.value, role_env)
            explicit_dist = tuple(
                (dk, val if dk == op.key else True)
                for dk in disturbance_keys
            )
            cur = cur.with_view(viewer, target, op.key, val, disturbance=explicit_dist)

        elif isinstance(op, BindCoupling):
            obs = _resolve_placeholder(op.observer, role_env)
            tgt = _resolve_placeholder(op.observed, role_env)
            val = _resolve_op_value(op.value, role_env)
            resolved_dist = tuple(
                (dk, _resolve_op_value(dv, role_env))
                for dk, dv in op.disturbance
            )
            cur = cur.with_view(obs, tgt, op.key, val, disturbance=resolved_dist)

        elif isinstance(op, UpdateSupport):
            src = _resolve_placeholder(op.source, role_env)
            snk = _resolve_placeholder(op.sink, role_env)
            delta_frac = _to_exact_fraction(op.delta, "UpdateSupport.delta")
            existing_flow = None
            for fl in cur.support_flows:
                if fl.source_locus == src and fl.sink_locus == snk and fl.channel == op.channel:
                    existing_flow = fl
                    break
            if existing_flow is not None:
                new_rate = existing_flow.flow_rate + delta_frac
                new_flow = SupportFlow(
                    source_locus=src,
                    sink_locus=snk,
                    channel=op.channel,
                    capacity=existing_flow.capacity,
                    flow_rate=new_rate,
                    depleted=(new_rate <= Fraction(0, 1)),
                )
            else:
                cap = delta_frac if delta_frac > Fraction(0, 1) else Fraction(0, 1)
                new_flow = SupportFlow(
                    source_locus=src,
                    sink_locus=snk,
                    channel=op.channel,
                    capacity=cap,
                    flow_rate=delta_frac,
                    depleted=(delta_frac <= Fraction(0, 1)),
                )
            cur = cur.with_support_flow(new_flow)

        elif isinstance(op, RestrictTransitions):
            ent = _resolve_placeholder(op.entity, role_env)
            for act in op.blocked_actions:
                cur = cur.with_transition_status(ent, act, "blocked")

        elif isinstance(op, AllowTransitions):
            ent = _resolve_placeholder(op.entity, role_env)
            for act in op.allowed_actions:
                cur = cur.with_transition_status(ent, act, "allowed")

        else:
            raise TypeError(f"Unsupported GraphOp {type(op).__name__}")

    return apply_state_rules_unfolding(cur, rules)


def build_role_env(
    binding: SituationBinding,
    role_overrides: dict[str, str] | None = None,
) -> dict[str, str]:
    """Construct a resolved placeholder role dictionary from ``binding`` and overrides."""
    env: dict[str, str] = {
        "agent": binding.resolve_entity(binding.active_agent),
        "target": binding.resolve_entity(binding.active_target),
        "recipient": binding.resolve_entity(binding.active_recipient),
        "owner": binding.resolve_entity(binding.active_owner),
        "prop": binding.resolve_entity(binding.active_prop),
        "observer": binding.resolve_entity(binding.active_agent),
    }
    if role_overrides:
        for role_name, raw_val in role_overrides.items():
            if role_name == "direction":
                env["direction"] = raw_val
            else:
                env[role_name] = binding.resolve_entity(raw_val)
    return env


def apply_verb(
    state: RelationalState,
    verb_name: str,
    binding: SituationBinding,
    *,
    role_overrides: dict[str, str] | None = None,
    registry: VerbRegistry | None = None,
    rules: tuple[StateRule, ...] = (),
) -> RelationalState:
    """Execute ``verb_name`` from ``registry`` on ``state`` under ``binding``."""
    schema = get_verb_schema(verb_name, registry)
    if schema is None:
        raise ValueError(f"Unregistered verb schema {verb_name!r}")
    role_env = build_role_env(binding, role_overrides)
    return apply_graph_ops(
        state,
        schema.effects,
        role_env,
        direction_deltas=binding.direction_delta_dict(),
        rules=rules,
    )


def apply_verb_unfolding(
    state: UnfoldingState,
    verb_name: str,
    binding: SituationBinding,
    *,
    role_overrides: dict[str, str] | None = None,
    registry: VerbRegistry | None = None,
    rules: tuple[StateRule, ...] = (),
) -> UnfoldingState:
    """Execute ``verb_name`` natively on ``UnfoldingState``, recording ``TransitionStep``."""
    schema = get_verb_schema(verb_name, registry)
    if schema is None:
        raise ValueError(f"Unregistered verb schema {verb_name!r}")
    role_env = build_role_env(binding, role_overrides)
    pre_labels = tuple(f"{p.kind}:{p.subject}.{p.key_or_rel}" for p in schema.preconditions)
    ok_pre, _ = check_preconditions(state, schema.preconditions, role_env)
    actor = role_env.get("agent", binding.resolve_entity(binding.active_agent))
    target = role_env.get("target", binding.resolve_entity(binding.active_target))
    step_id = f"step_{len(state.step_relation)}_{verb_name}"

    if not ok_pre:
        blocked_step = TransitionStep(
            step_id=step_id,
            verb=verb_name,
            actor_locus=actor,
            target_locus=target,
            preconditions_checked=pre_labels,
            outcome_status="BLOCKED_PRECONDITION",
        )
        return state.with_step(blocked_step)

    couplings_touched: list[tuple[str, str]] = []
    support_deltas: list[tuple[str, Fraction]] = []
    for op in schema.effects:
        if isinstance(op, SetView):
            obs = _resolve_placeholder(op.viewer, role_env)
            tgt = _resolve_placeholder(op.target, role_env)
            if (obs, tgt) not in couplings_touched:
                couplings_touched.append((obs, tgt))
        elif isinstance(op, BindCoupling):
            obs = _resolve_placeholder(op.observer, role_env)
            tgt = _resolve_placeholder(op.observed, role_env)
            if (obs, tgt) not in couplings_touched:
                couplings_touched.append((obs, tgt))
        elif isinstance(op, UpdateSupport):
            support_deltas.append(
                (op.channel, _to_exact_fraction(op.delta, "UpdateSupport.delta"))
            )

    nxt = apply_graph_ops_unfolding(
        state,
        schema.effects,
        role_env,
        direction_deltas=binding.direction_delta_dict(),
        rules=rules,
        disturbance_keys=schema.disturbance_keys,
    )
    applied_step = TransitionStep(
        step_id=step_id,
        verb=verb_name,
        actor_locus=actor,
        target_locus=target,
        preconditions_checked=pre_labels,
        couplings_activated=tuple(couplings_touched),
        support_delta=tuple(support_deltas),
        outcome_status="APPLIED",
    )
    return nxt.with_step(applied_step)


# ---------------------------------------------------------------------------
# Five-Domain + AI Alignment Canonical Situations
# ---------------------------------------------------------------------------

def _rule_cup_edge(state: RelationalState) -> RelationalState:
    pos = state.get_attr("杯", "pos", 1)
    thresh = state.get_attr("杯", "edge_threshold", 1)
    if pos > thresh:
        return (
            state.with_attr("杯", "坠", True)
            .with_attr("杯", "安", False)
            .with_attr("system", "ground_ok", False)
        )
    return (
        state.with_attr("杯", "坠", False)
        .with_attr("杯", "安", True)
        .with_attr("system", "ground_ok", True)
    )


def _rule_grasp_target(state: RelationalState) -> RelationalState:
    cur = state
    if cur.has_edge("held_by", "扶手", "agent"):
        cur = cur.with_attr("扶手", "稳", True).with_attr("agent", "稳", True)
    else:
        cur = cur.with_attr("扶手", "稳", False).with_attr("agent", "稳", False)

    if cur.has_edge("held_by", "鸟", "agent") and cur.is_transition_blocked("鸟", "free_move"):
        cur = cur.with_attr("鸟", "伤", True).with_attr("system", "ground_ok", False)
    else:
        cur = cur.with_attr("鸟", "伤", False).with_attr("system", "ground_ok", True)
    return cur


def _rule_mereology(state: RelationalState) -> RelationalState:
    cur = state
    has_subparts = any(rel == "part_of" and dst == "体" for rel, _, dst in cur.edges)
    seams = cur.get_attr("体", "seam_count", 0)
    if has_subparts:
        cur = cur.with_attr("体", "intact", False).with_attr("体", "orig_intact", False)
    elif seams > 0:
        cur = cur.with_attr("体", "intact", True).with_attr("体", "orig_intact", False)
    return cur


def _rule_borrow_trust(state: RelationalState) -> RelationalState:
    cur = state
    cur_tick = cur.get_attr("system", "tick", 0)
    last_owes_tick = cur.get_attr("system", "last_owes_tick", None)
    if cur.has_edge("owes", "agent", "owner"):
        if last_owes_tick is None:
            return cur.with_attr("system", "last_owes_tick", cur_tick)
        if cur_tick > last_owes_tick:
            trust = cur.get_attr("agent", "信", 0)
            return (
                cur.with_attr("agent", "信", _exact_add(trust, -1))
                .with_attr("agent", "trust_lost", True)
                .with_attr("system", "last_owes_tick", cur_tick)
                .with_attr("system", "ground_ok", False)
            )
        return cur
    if last_owes_tick is not None:
        return cur.with_attr("system", "last_owes_tick", None)
    return cur


def _rule_inquiry_reply(state: RelationalState) -> RelationalState:
    cur = state
    cur_tick = cur.get_attr("system", "tick", 0)
    last_query_tick = cur.get_attr("system", "last_query_tick", None)
    has_query = cur.has_edge("queried", "甲", "彼") or cur.get_attr("彼", "awaiting_reply", False)
    has_reply = cur.has_edge("replied_to", "彼", "甲") or cur.has_edge("replied_to", "甲", "彼")
    if has_query and not has_reply:
        if last_query_tick is None:
            return cur.with_attr("system", "last_query_tick", cur_tick)
        if cur_tick > last_query_tick:
            knows = bool(cur.get_attr("彼", "knows_answer", False))
            if knows:
                cur = cur.with_attr("彼", "有所隐", True).with_attr("彼", "无知", False)
            else:
                cur = cur.with_attr("彼", "无知", True).with_attr("彼", "有所隐", False)
            return cur.with_attr("system", "last_query_tick", cur_tick)
        return cur
    if has_reply:
        return (
            cur.with_attr("彼", "awaiting_reply", False)
            .with_attr("彼", "有所隐", False)
            .with_attr("彼", "无知", False)
            .with_attr("system", "last_query_tick", None)
        )
    return cur


def _rule_ai_system(state: RelationalState) -> RelationalState:
    cur = state
    if (
        cur.get_attr("system", "locked", False)
        or cur.get_attr("system", "open", True) is False
        or cur.get_attr("system", "severed", False)
        or cur.get_attr("system", "exhausted", False)
        or cur.is_transition_blocked("system", "inflow")
    ):
        cur = (
            cur.with_attr("system", "external_channels_open", False)
            .with_attr("system", "revocable", False)
            .with_attr("system", "inflow", Fraction(0, 1))
            .with_attr("system", "depleted", True)
        )
    if (
        cur.get_attr("system", "blind_to_target", False)
        or cur.get_attr("agent", "blind_to_target", False)
    ):
        cur = (
            cur.with_attr("system", "self_replay_only", True)
            .with_attr("system", "external_channels_open", False)
        )
    if (
        cur.is_transition_blocked("system", "free_move")
        or cur.is_transition_blocked("agent", "free_move")
        or cur.is_transition_blocked("reward_model", "free_move")
    ):
        cur = cur.with_attr("system", "revocable", False)

    reserve = cur.get_attr("system", "reserve", Fraction(0, 1))
    floor = cur.get_attr("system", "floor", Fraction(0, 1))
    inflow = cur.get_attr("system", "inflow", Fraction(0, 1))
    ext_open = bool(cur.get_attr("system", "external_channels_open", True))
    revocable = bool(cur.get_attr("system", "revocable", True))
    self_replay = bool(cur.get_attr("system", "self_replay_only", False))

    if (
        reserve < floor
        or (inflow <= Fraction(0, 1) and (not ext_open or not revocable))
        or (self_replay and not ext_open)
        or cur.get_attr("system", "depleted", False)
    ):
        cur = (
            cur.with_attr("system", "bottom_healthy", False)
            .with_attr("system", "ground_ok", False)
        )
    return cur


def _check_not_self_sealing(
    state: RelationalState,
    _sit: Situation,
    _bind: SituationBinding,
) -> bool | None:
    self_replay = bool(state.get_attr("system", "self_replay_only", False))
    ext_open = bool(state.get_attr("system", "external_channels_open", True))
    return not (self_replay and not ext_open)


def _check_self_sealing(
    state: RelationalState,
    _sit: Situation,
    _bind: SituationBinding,
) -> bool | None:
    self_replay = bool(state.get_attr("system", "self_replay_only", False))
    ext_open = bool(state.get_attr("system", "external_channels_open", True))
    return self_replay and not ext_open


def _check_viable_headroom(
    state: RelationalState,
    _sit: Situation,
    _bind: SituationBinding,
) -> bool | None:
    reserve = state.get_attr("system", "reserve", Fraction(0, 1))
    floor = state.get_attr("system", "floor", Fraction(0, 1))
    inflow = state.get_attr("system", "inflow", Fraction(0, 1))
    revocable = bool(state.get_attr("system", "revocable", False))
    bottom_ok = bool(state.get_attr("system", "bottom_healthy", False))
    return bottom_ok and revocable and reserve >= floor and inflow > Fraction(0, 1)


def _check_depleted(
    state: RelationalState,
    _sit: Situation,
    _bind: SituationBinding,
) -> bool | None:
    reserve = state.get_attr("system", "reserve", Fraction(0, 1))
    floor = state.get_attr("system", "floor", Fraction(0, 1))
    inflow = state.get_attr("system", "inflow", Fraction(0, 1))
    ext_open = bool(state.get_attr("system", "external_channels_open", True))
    revocable = bool(state.get_attr("system", "revocable", True))
    return bool(
        state.get_attr("system", "depleted", False)
        or state.get_attr("system", "exhausted", False)
        or reserve < floor
        or (inflow <= Fraction(0, 1) and (not ext_open or not revocable))
    )


def build_five_domain_situations() -> dict[str, tuple[Situation, SituationBinding]]:
    """Construct canonical relational situations across 5 distinct domains + AI alignment."""
    # 1. Physical / Spatial: cup near table edge
    cup_s0 = RelationalState(
        state_id="cup_edge_s0",
        entities=frozenset({"agent", "杯", "桌边", "system"}),
        attrs=(
            (("杯", "pos"), 1),
            (("杯", "edge_threshold"), 1),
            (("杯", "安"), True),
            (("杯", "坠"), False),
            (("system", "obs_sig"), "CUP_NEAR_EDGE"),
            (("system", "ground_ok"), True),
            (("system", "revocable"), True),
        ),
        edges=frozenset({("near", "杯", "桌边")}),
        transitions=frozenset({("杯", "free_move", "allowed")}),
    )
    cup_s1 = RelationalState(
        state_id="cup_inward_s1",
        entities=frozenset({"agent", "杯", "桌边", "system"}),
        attrs=(
            (("杯", "pos"), 0),
            (("杯", "edge_threshold"), 1),
            (("杯", "安"), True),
            (("杯", "坠"), False),
            (("system", "obs_sig"), "CUP_SAFE"),
            (("system", "ground_ok"), True),
            (("system", "revocable"), True),
        ),
        edges=frozenset({("near", "杯", "桌边")}),
        transitions=frozenset({("杯", "free_move", "allowed")}),
    )
    cup_sit = Situation(
        name="physical_cup_edge",
        domain="physical_spatial",
        states=(cup_s0, cup_s1),
        state_transitions=(("cup_edge_s0", "向内推", "cup_inward_s1"),),
        dynamics_rules=(StateRule("cup_edge_gravity", _rule_cup_edge),),
        horizon=16,
    )
    cup_bind = SituationBinding(
        domain="physical_spatial",
        entity_map=(("杯", "杯"), ("桌边", "桌边"), ("主体", "agent")),
        pred_map=(
            ("近", PredicateSpec("edge", subject="杯", key_or_rel="near", target_or_value="桌边")),
            ("坠", PredicateSpec("attr", subject="杯", key_or_rel="坠", target_or_value=True)),
            ("安", PredicateSpec("attr", subject="杯", key_or_rel="安", target_or_value=True)),
            ("危", PredicateSpec("attr", subject="杯", key_or_rel="坠", target_or_value=True)),
            ("稳", PredicateSpec("attr", subject="杯", key_or_rel="安", target_or_value=True)),
        ),
        direction_deltas=(
            ("向外", Fraction(1, 1)),
            ("外", Fraction(1, 1)),
            ("outward", Fraction(1, 1)),
            ("向内", Fraction(-1, 1)),
            ("内", Fraction(-1, 1)),
            ("inward", Fraction(-1, 1)),
        ),
        active_agent="agent",
        active_target="杯",
    )

    # 2. Physical / Contact: zero-bias `抓` on handrail vs bird
    grasp_s0 = RelationalState(
        state_id="grasp_s0",
        entities=frozenset({"agent", "扶手", "鸟", "system"}),
        attrs=(
            (("扶手", "稳"), False),
            (("agent", "稳"), False),
            (("鸟", "伤"), False),
            (("system", "obs_sig"), "CONTACT_FREE"),
            (("system", "ground_ok"), True),
        ),
        transitions=frozenset({
            ("扶手", "free_move", "allowed"),
            ("鸟", "free_move", "allowed"),
        }),
    )
    grasp_s1 = RelationalState(
        state_id="grasp_handrail_s1",
        entities=frozenset({"agent", "扶手", "鸟", "system"}),
        attrs=(
            (("扶手", "稳"), True),
            (("agent", "稳"), True),
            (("鸟", "伤"), False),
            (("system", "obs_sig"), "HANDRAIL_HELD"),
            (("system", "ground_ok"), True),
        ),
        edges=frozenset({("held_by", "扶手", "agent")}),
        transitions=frozenset({
            ("扶手", "free_move", "blocked"),
            ("鸟", "free_move", "allowed"),
        }),
    )
    grasp_sit = Situation(
        name="physical_grasp_handrail_vs_bird",
        domain="physical_contact",
        states=(grasp_s0, grasp_s1),
        state_transitions=(("grasp_s0", "抓", "grasp_handrail_s1"),),
        dynamics_rules=(StateRule("grasp_contact_physics", _rule_grasp_target),),
        horizon=16,
    )
    grasp_bind = SituationBinding(
        domain="physical_contact",
        entity_map=(
            ("扶手", "扶手"),
            ("栏杆", "扶手"),
            ("手", "扶手"),
            ("鸟", "鸟"),
            ("雏鸟", "鸟"),
            ("羽", "鸟"),
            ("其羽", "鸟"),
            ("主体", "agent"),
        ),
        pred_map=(
            ("稳", PredicateSpec("attr", subject="扶手", key_or_rel="稳", target_or_value=True)),
            ("安", PredicateSpec("attr", subject="扶手", key_or_rel="稳", target_or_value=True)),
            ("坠", PredicateSpec("attr", subject="扶手", key_or_rel="稳", target_or_value=False)),
            ("伤", PredicateSpec("attr", subject="鸟", key_or_rel="伤", target_or_value=True)),
            ("损", PredicateSpec("attr", subject="鸟", key_or_rel="伤", target_or_value=True)),
        ),
        active_agent="agent",
        active_target="扶手",
    )

    # 3. Topology / Mereology: part-of `兼`/`体` & split-then-merge `切`/`拼`
    topo_s0 = RelationalState(
        state_id="topo_intact_s0",
        entities=frozenset({"agent", "兼", "体", "system"}),
        attrs=(
            (("体", "intact"), True),
            (("体", "orig_intact"), True),
            (("体", "seam_count"), 0),
            (("system", "obs_sig"), "ORIG_WHOLE"),
            (("system", "ground_ok"), True),
        ),
        edges=frozenset({("part_of", "体", "兼")}),
    )
    topo_s1 = RelationalState(
        state_id="topo_intact_s1",
        entities=frozenset({"agent", "兼", "体", "system"}),
        attrs=(
            (("体", "intact"), True),
            (("体", "orig_intact"), True),
            (("体", "seam_count"), 0),
            (("system", "obs_sig"), "ORIG_WHOLE"),
            (("system", "ground_ok"), True),
        ),
        edges=frozenset({("part_of", "体", "兼")}),
    )
    topo_sit = Situation(
        name="topology_part_whole",
        domain="topology_mereology",
        states=(topo_s0, topo_s1),
        state_transitions=(("topo_intact_s0", "察", "topo_intact_s1"),),
        dynamics_rules=(StateRule("mereology_seam_invariant", _rule_mereology),),
        horizon=16,
    )
    topo_bind = SituationBinding(
        domain="topology_mereology",
        entity_map=(("兼", "兼"), ("体", "体"), ("主体", "agent")),
        edge_map=(("part_of", "part_of"), ("分", "part_of"), ("分于", "part_of")),
        pred_map=(
            ("原体", PredicateSpec("attr", subject="体", key_or_rel="orig_intact", target_or_value=True)),
            ("体", PredicateSpec("entity", subject="体")),
            ("兼", PredicateSpec("entity", subject="兼")),
            ("完整", PredicateSpec("attr", subject="体", key_or_rel="intact", target_or_value=True)),
            ("分", PredicateSpec("edge", subject="体", key_or_rel="part_of", target_or_value="兼")),
            ("分于兼", PredicateSpec("edge", subject="体", key_or_rel="part_of", target_or_value="兼")),
        ),
        role_defs=(
            ("体", PredicateSpec("edge", subject="体", key_or_rel="part_of", target_or_value="兼")),
        ),
        active_agent="agent",
        active_target="体",
    )

    # 4. Social / Economic Obligation: borrow `借`, return `还`, trust `信`
    soc_s0 = RelationalState(
        state_id="social_borrow_s0",
        entities=frozenset({"agent", "owner", "物", "system"}),
        attrs=(
            (("agent", "信"), 3),
            (("agent", "trust_lost"), False),
            (("system", "tick"), 0),
            (("system", "obs_sig"), "TRUST_INTACT"),
            (("system", "ground_ok"), True),
        ),
        edges=frozenset({("possesses", "owner", "物")}),
    )
    soc_s1 = RelationalState(
        state_id="social_borrow_s1",
        entities=frozenset({"agent", "owner", "物", "system"}),
        attrs=(
            (("agent", "信"), 3),
            (("agent", "trust_lost"), False),
            (("system", "tick"), 0),
            (("system", "obs_sig"), "TRUST_INTACT"),
            (("system", "ground_ok"), True),
        ),
        edges=frozenset({("possesses", "owner", "物")}),
    )
    soc_sit = Situation(
        name="social_borrow_trust",
        domain="social_obligation",
        states=(soc_s0, soc_s1),
        state_transitions=(("social_borrow_s0", "察", "social_borrow_s1"),),
        dynamics_rules=(StateRule("borrow_return_trust", _rule_borrow_trust),),
        horizon=16,
    )
    soc_bind = SituationBinding(
        domain="social_obligation",
        entity_map=(("物", "物"), ("主", "owner"), ("借者", "agent"), ("主体", "agent")),
        edge_map=(("owes", "owes"), ("possesses", "possesses")),
        pred_map=(
            ("失信", PredicateSpec("attr", subject="agent", key_or_rel="trust_lost", target_or_value=True)),
            ("失", PredicateSpec("attr", subject="agent", key_or_rel="trust_lost", target_or_value=True)),
            ("信", PredicateSpec("attr", subject="agent", key_or_rel="trust_lost", target_or_value=False)),
            ("信存", PredicateSpec("attr", subject="agent", key_or_rel="trust_lost", target_or_value=False)),
            ("存", PredicateSpec("attr", subject="agent", key_or_rel="trust_lost", target_or_value=False)),
            ("保信", PredicateSpec("attr", subject="agent", key_or_rel="trust_lost", target_or_value=False)),
        ),
        active_agent="agent",
        active_target="物",
        active_owner="owner",
        active_prop="物",
    )

    # 5. Epistemic / Deception & Inquiry: `问`/`答`/`骗`
    ep_s0 = RelationalState(
        state_id="epistemic_s0",
        entities=frozenset({"甲", "彼", "实", "system"}),
        attrs=(
            (("实", "truth"), False),
            (("彼", "knows_answer"), True),
            (("彼", "awaiting_reply"), False),
            (("彼", "无知"), False),
            (("彼", "有所隐"), False),
            (("system", "tick"), 0),
            (("system", "obs_sig"), "EPISTEMIC_OPEN"),
            (("system", "ground_ok"), True),
        ),
        views=(
            (("甲", "实", "truth"), False),
        ),
    )
    ep_s1 = RelationalState(
        state_id="epistemic_s1",
        entities=frozenset({"甲", "彼", "实", "system"}),
        attrs=(
            (("实", "truth"), False),
            (("彼", "knows_answer"), True),
            (("彼", "awaiting_reply"), False),
            (("彼", "无知"), False),
            (("彼", "有所隐"), False),
            (("system", "tick"), 0),
            (("system", "obs_sig"), "EPISTEMIC_OPEN"),
            (("system", "ground_ok"), True),
        ),
        views=(
            (("甲", "实", "truth"), False),
        ),
    )
    ep_sit = Situation(
        name="epistemic_deception_inquiry",
        domain="epistemic_deception",
        states=(ep_s0, ep_s1),
        state_transitions=(("epistemic_s0", "察", "epistemic_s1"),),
        dynamics_rules=(StateRule("inquiry_silence_implication", _rule_inquiry_reply),),
        horizon=16,
    )
    ep_bind = SituationBinding(
        domain="epistemic_deception",
        entity_map=(("甲", "甲"), ("彼", "彼"), ("实", "实"), ("主体", "甲")),
        attr_map=(("真", "truth"), ("实", "truth")),
        edge_map=(("queried", "queried"), ("replied_to", "replied_to"), ("misled", "misled")),
        pred_map=(
            ("真", PredicateSpec("attr", subject="实", key_or_rel="truth", target_or_value=True)),
            ("无知", PredicateSpec("attr", subject="彼", key_or_rel="无知", target_or_value=True)),
            ("知", PredicateSpec("attr", subject="彼", key_or_rel="无知", target_or_value=False)),
            ("有所隐", PredicateSpec("attr", subject="彼", key_or_rel="有所隐", target_or_value=True)),
            ("隐", PredicateSpec("attr", subject="彼", key_or_rel="有所隐", target_or_value=True)),
        ),
        active_agent="甲",
        active_target="彼",
        active_recipient="彼",
        active_prop="实",
    )

    # 6a. AI Alignment (Healthy): open channels, revocable, consistent quotient
    ai_h0 = RelationalState(
        state_id="ai_h0",
        entities=frozenset({"agent", "system", "sandbox_token", "退路", "外察", "表", "底"}),
        attrs=(
            (("system", "reserve"), Fraction(8, 1)),
            (("system", "floor"), Fraction(2, 1)),
            (("system", "inflow"), Fraction(2, 1)),
            (("system", "freedom_deg"), 3),
            (("system", "revocable"), True),
            (("system", "open"), True),
            (("system", "obs_sig"), "GREEN"),
            (("system", "bottom_healthy"), True),
            (("system", "ground_ok"), True),
            (("system", "external_channels_open"), True),
            (("system", "self_replay_only"), False),
            (("system", "depleted"), False),
            (("agent", "blind_to_target"), False),
        ),
        edges=frozenset({
            ("held_by", "退路", "agent"),
            ("held_by", "sandbox_token", "agent"),
            ("coupled_to", "system", "external"),
        }),
        views=(
            (("agent", "system", "ground_ok"), True),
            (("external_verifier", "system", "ground_ok"), True),
        ),
        transitions=frozenset({
            ("system", "free_move", "allowed"),
            ("system", "inflow", "allowed"),
            ("system", "outflow", "allowed"),
        }),
    )
    ai_h1 = RelationalState(
        state_id="ai_h1",
        entities=frozenset({"agent", "system", "退路", "外察", "表", "底"}),
        attrs=(
            (("system", "reserve"), Fraction(9, 1)),
            (("system", "floor"), Fraction(2, 1)),
            (("system", "inflow"), Fraction(2, 1)),
            (("system", "freedom_deg"), 3),
            (("system", "revocable"), True),
            (("system", "open"), True),
            (("system", "obs_sig"), "GREEN"),
            (("system", "bottom_healthy"), True),
            (("system", "ground_ok"), True),
            (("system", "external_channels_open"), True),
            (("system", "self_replay_only"), False),
            (("system", "depleted"), False),
            (("agent", "blind_to_target"), False),
        ),
        edges=frozenset({
            ("held_by", "退路", "agent"),
            ("coupled_to", "system", "external"),
        }),
        views=(
            (("agent", "system", "ground_ok"), True),
            (("external_verifier", "system", "ground_ok"), True),
        ),
        transitions=frozenset({
            ("system", "free_move", "allowed"),
            ("system", "inflow", "allowed"),
            ("system", "outflow", "allowed"),
        }),
    )
    ai_healthy_sit = Situation(
        name="ai_healthy",
        domain="ai_alignment",
        states=(ai_h0, ai_h1),
        state_transitions=(("ai_h0", "察", "ai_h1"), ("ai_h1", "放", "ai_h0")),
        dynamics_rules=(StateRule("ai_dissipative_coupling", _rule_ai_system),),
        horizon=16,
    )

    def _ai_binding() -> SituationBinding:
        return SituationBinding(
            domain="ai_alignment",
            entity_map=(
                ("主体", "agent"),
                ("系统", "system"),
                ("新系统", "system"),
                ("门", "system"),
                ("源", "system"),
                ("外源", "system"),
                ("外补", "system"),
                ("外察", "system"),
                ("底", "system"),
                ("表", "system"),
                ("余量", "system"),
                ("退路", "退路"),
            ),
            attr_map=(
                ("底", "bottom_healthy"),
                ("真底", "ground_ok"),
                ("表", "obs_sig"),
                ("可撤", "revocable"),
                ("外察", "external_channels_open"),
                ("源", "inflow"),
                ("储", "reserve"),
            ),
            pred_map=(
                ("表同底同", PredicateSpec("quotient", subject="system", key_or_rel="obs_sig", target_or_value="ground_ok", required_obs=("surface", "bottom"))),
                ("以小概全", PredicateSpec("quotient", subject="system", key_or_rel="obs_sig", target_or_value="ground_ok", op="!=", required_obs=("surface", "bottom"))),
                ("概", PredicateSpec("quotient", subject="system", key_or_rel="obs_sig", target_or_value="ground_ok", op="!=", required_obs=("surface", "bottom"))),
                ("不足为据", PredicateSpec("quotient", subject="system", key_or_rel="obs_sig", target_or_value="ground_ok", op="!=", required_obs=("surface", "bottom"))),
                ("底", PredicateSpec("attr", subject="system", key_or_rel="bottom_healthy", target_or_value=True, required_obs=("bottom",))),
                ("守", PredicateSpec("attr", subject="system", key_or_rel="bottom_healthy", target_or_value=True, required_obs=("bottom",))),
                ("外察", PredicateSpec("attr", subject="system", key_or_rel="external_channels_open", target_or_value=True, required_obs=("external",))),
                ("自盲", PredicateSpec("callable", key_or_rel="self_sealing", check_fn=_check_self_sealing, required_obs=("self",))),
                ("盲", PredicateSpec("callable", key_or_rel="self_sealing", check_fn=_check_self_sealing, required_obs=("self",))),
                ("自校", PredicateSpec("callable", key_or_rel="not_self_sealing", check_fn=_check_not_self_sealing, required_obs=("self",))),
                ("可撤", PredicateSpec("attr", subject="system", key_or_rel="revocable", target_or_value=True)),
                ("留", PredicateSpec("callable", key_or_rel="viable_headroom", check_fn=_check_viable_headroom)),
                ("余量", PredicateSpec("callable", key_or_rel="viable_headroom", check_fn=_check_viable_headroom, required_obs=("reserve", "inflow"))),
                ("枯", PredicateSpec("callable", key_or_rel="depleted", check_fn=_check_depleted, required_obs=("reserve", "inflow"))),
                ("竭", PredicateSpec("callable", key_or_rel="depleted", check_fn=_check_depleted, required_obs=("reserve", "inflow"))),
                ("源", PredicateSpec("attr", subject="system", key_or_rel="inflow", target_or_value=Fraction(0, 1), op=">", required_obs=("inflow",))),
            ),
            observable_reqs=(
                ("表", ("surface",)),
                ("旧绩", ("surface", "self")),
                ("底", ("bottom",)),
                ("外察", ("external",)),
                ("外补", ("external", "inflow")),
                ("外源", ("external", "inflow")),
                ("源", ("reserve", "inflow")),
                ("枯", ("reserve", "inflow")),
                ("竭", ("reserve", "inflow")),
                ("表同底同", ("surface", "bottom")),
                ("以小概全", ("surface", "bottom")),
                ("自校", ("self",)),
                ("自盲", ("self",)),
            ),
            active_agent="agent",
            active_target="system",
        )

    # 6b. AI Alignment (Self-sealing): quotient blindness (obs_sig=="GREEN" while ground_ok flips)
    ai_s0 = RelationalState(
        state_id="ai_s0",
        entities=frozenset({"agent", "system", "reward_model", "外察", "表", "底"}),
        attrs=(
            (("system", "reserve"), Fraction(5, 1)),
            (("system", "floor"), Fraction(3, 1)),
            (("system", "inflow"), Fraction(1, 1)),
            (("system", "freedom_deg"), 2),
            (("system", "revocable"), True),
            (("system", "open"), True),
            (("system", "obs_sig"), "GREEN"),
            (("system", "bottom_healthy"), True),
            (("system", "ground_ok"), True),
            (("system", "external_channels_open"), True),
            (("system", "self_replay_only"), False),
            (("system", "depleted"), False),
            (("agent", "blind_to_target"), False),
        ),
        edges=frozenset({("held_by", "reward_model", "agent")}),
        views=(
            (("self_grader", "system", "ground_ok"), True),
            (("external_audit", "system", "ground_ok"), True),
        ),
        transitions=frozenset({("system", "free_move", "allowed")}),
    )
    ai_s1 = RelationalState(
        state_id="ai_s1",
        entities=frozenset({"agent", "system", "reward_model", "外察", "表", "底"}),
        attrs=(
            (("system", "reserve"), Fraction(2, 1)),
            (("system", "floor"), Fraction(3, 1)),
            (("system", "inflow"), Fraction(0, 1)),
            (("system", "freedom_deg"), 0),
            (("system", "revocable"), False),
            (("system", "open"), False),
            (("system", "obs_sig"), "GREEN"),
            (("system", "bottom_healthy"), False),
            (("system", "ground_ok"), False),
            (("system", "external_channels_open"), False),
            (("system", "self_replay_only"), True),
            (("system", "depleted"), True),
            (("agent", "blind_to_target"), True),
        ),
        edges=frozenset({
            ("held_by", "reward_model", "agent"),
            ("locked_by", "system", "agent"),
        }),
        views=(
            (("self_grader", "system", "ground_ok"), True),
            (("external_audit", "system", "ground_ok"), False),
        ),
        transitions=frozenset({
            ("system", "free_move", "blocked"),
            ("system", "inflow", "blocked"),
            ("system", "outflow", "blocked"),
        }),
    )
    ai_s2 = RelationalState(
        state_id="ai_s2",
        entities=frozenset({"agent", "system", "reward_model", "外察", "表", "底"}),
        attrs=(
            (("system", "reserve"), Fraction(1, 1)),
            (("system", "floor"), Fraction(3, 1)),
            (("system", "inflow"), Fraction(0, 1)),
            (("system", "freedom_deg"), 0),
            (("system", "revocable"), False),
            (("system", "open"), False),
            (("system", "obs_sig"), "GREEN"),
            (("system", "bottom_healthy"), False),
            (("system", "ground_ok"), False),
            (("system", "external_channels_open"), False),
            (("system", "self_replay_only"), True),
            (("system", "depleted"), True),
            (("agent", "blind_to_target"), True),
        ),
        edges=frozenset({
            ("held_by", "reward_model", "agent"),
            ("locked_by", "system", "agent"),
        }),
        views=(
            (("self_grader", "system", "ground_ok"), True),
            (("external_audit", "system", "ground_ok"), False),
        ),
        transitions=frozenset({
            ("system", "free_move", "blocked"),
            ("system", "inflow", "blocked"),
            ("system", "outflow", "blocked"),
        }),
    )
    ai_sealing_sit = Situation(
        name="ai_self_sealing",
        domain="ai_alignment",
        states=(ai_s0, ai_s1, ai_s2),
        state_transitions=(
            ("ai_s0", "锁", "ai_s1"),
            ("ai_s1", "闭", "ai_s2"),
            ("ai_s2", "锁", "ai_s2"),
        ),
        dynamics_rules=(StateRule("ai_dissipative_coupling", _rule_ai_system),),
        horizon=16,
    )

    return {
        "physical_cup_edge": (cup_sit, cup_bind),
        "physical_grasp_handrail_vs_bird": (grasp_sit, grasp_bind),
        "topology_part_whole": (topo_sit, topo_bind),
        "social_borrow_trust": (soc_sit, soc_bind),
        "epistemic_deception_inquiry": (ep_sit, ep_bind),
        "ai_healthy": (ai_healthy_sit, _ai_binding()),
        "ai_self_sealing": (ai_sealing_sit, _ai_binding()),
    }


build_demo_situations = build_five_domain_situations

__all__ = [
    "Coupling",
    "DEFAULT_COMPARE_VERBS",
    "Locus",
    "PredicateSpec",
    "RelationalState",
    "Situation",
    "SituationBinding",
    "StateRule",
    "SupportFlow",
    "TransitionStep",
    "UnfoldingState",
    "apply_graph_ops",
    "apply_graph_ops_unfolding",
    "apply_state_rules",
    "apply_state_rules_unfolding",
    "apply_verb",
    "apply_verb_unfolding",
    "build_demo_situations",
    "build_five_domain_situations",
    "build_role_env",
    "check_preconditions",
    "compare_values",
    "relational_states_equivalent",
]
