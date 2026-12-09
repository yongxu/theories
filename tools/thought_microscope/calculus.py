"""Thought Microscope Compositional Situation-Operator Calculus (`SITOP1`).

Pure Python 3.11+ standard-library compositional calculus for tracing how
thought/linguistic operators transform a finite ensemble of compatible
``Situation`` worlds across 6 exact channels (``preconditions``, ``info_gain``,
``info_loss``, ``boundary_cuts``, ``dynamics_changes``, ``open_residual``),
grounded in ``Becoming.Kernel.*`` (``P1``–``P4``) and ``WENLI5``.

Hard invariants:
- Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``).
- Zero ``float`` literals or runtime floats; exact ``int`` and ``Fraction`` only.
- Epistemic strata & firewalls: ``S3``/``U`` isolation (``E_FW2_BLOCK``),
  ``S1`` immutability (``E_S1_IMMUTABLE``), and finite-log non-certification
  (``NEVER_CERTIFIED_BY_FINITE_LOGS``).
- Honest ``P1`` ``FiberSplit``: witnesses are emitted ONLY from explicit
  relational coarsening + monitored/unread predicate evaluation, never from
  bare noun names alone.
- Deterministic canonical JSON and SHA-256 receipts invariant across scripts
  (``"zh"``, ``"en"``, ``"sym"``).
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from enum import Enum
from fractions import Fraction
import hashlib
import json
from types import MappingProxyType
from typing import Any


# ---------------------------------------------------------------------------
# Public Constants & Epistemic Firewall Codes
# ---------------------------------------------------------------------------

CERTIFICATION_FIREWALL: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_FIREWALL: str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"

ERR_FW2_BLOCK: str = "E_FW2_BLOCK"
ERR_S1_IMMUTABLE: str = "E_S1_IMMUTABLE"
OPEN_LOCUS: str = "OPEN_LOCUS"

VALID_CLUSTERS: tuple[str, ...] = ("化", "形", "关", "合", "界")
VALID_SCRIPTS: tuple[str, ...] = ("zh", "en", "sym")

_VALID_CLUSTER_SET: frozenset[str] = frozenset(VALID_CLUSTERS)
_VALID_SCRIPT_SET: frozenset[str] = frozenset(VALID_SCRIPTS)
_VALID_CMP_OPS: frozenset[str] = frozenset({"==", "!=", ">", ">=", "<", "<=", "in", "contains"})
_VALID_PRECOND_MODES: frozenset[str] = frozenset({"suspend", "prune", "require"})
_DYNAMICAL_EFFECT_KINDS: frozenset[str] = frozenset({
    "set_attr",
    "delta_attr",
    "add_entity",
    "remove_entity",
    "add_edge",
    "remove_edge",
    "resource_delta",
    "resource_set",
    "resource_step",
    "create_boundary",
    "split_boundary",
    "merge_boundary",
    "shift_boundary",
    "prune_worlds",
})
_S1_PROTECTED_EFFECT_KINDS: frozenset[str] = frozenset({
    "mutate_s1",
    "promote_to_s1",
    "rewrite_s1_struct",
})
_S3_DERIVATION_EFFECT_KINDS: frozenset[str] = frozenset({
    "derive_s3",
    "auto_derive_s3",
    "entail_normative",
})


class Stratum(str, Enum):
    """Epistemic stratification separating dynamics, logs, norms, and glosses."""

    S1 = "S1"
    S2 = "S2"
    S3 = "S3"
    U = "U"

    @property
    def forbid_lean_anchors(self) -> bool:
        """Return True for ``S3`` and ``U`` where Lean anchors are forbidden."""
        return self in (Stratum.S3, Stratum.U)

    @property
    def is_isolated(self) -> bool:
        """Return True iff this stratum is ``U`` (isolated reading gloss)."""
        return self is Stratum.U


def _coerce_stratum(value: Stratum | str, context: str = "stratum") -> Stratum:
    if isinstance(value, Stratum):
        return value
    if isinstance(value, str):
        norm = value.strip().upper()
        for member in Stratum:
            if member.value == norm:
                return member
    raise ValueError(f"Invalid {context}: {value!r}; expected one of S1, S2, S3, U")


# ---------------------------------------------------------------------------
# Firewall Errors
# ---------------------------------------------------------------------------


class MicroscopeError(ValueError):
    """Base error for Thought Microscope invariant and firewall violations."""

    code: str
    detail: str

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


class Firewall2Error(MicroscopeError):
    """Raised on ``E_FW2_BLOCK``: ``S3``/``U`` isolation or ``is -> ought`` smuggling."""

    def __init__(self, detail: str) -> None:
        super().__init__(ERR_FW2_BLOCK, detail)


class S1ImmutableError(MicroscopeError):
    """Raised on ``E_S1_IMMUTABLE``: non-``S1`` step attempting to mutate ``S1``."""

    def __init__(self, detail: str) -> None:
        super().__init__(ERR_S1_IMMUTABLE, detail)


class FiniteLogCertificationError(MicroscopeError):
    """Raised on ``NEVER_CERTIFIED_BY_FINITE_LOGS`` certification boundary violations."""

    def __init__(self, detail: str) -> None:
        super().__init__(CERTIFICATION_FIREWALL, detail)


# ---------------------------------------------------------------------------
# Exact Arithmetic, Immutability, & Deterministic Canonical JSON / SHA-256
# ---------------------------------------------------------------------------


def _reject_float_recursive(value: Any, context: str) -> None:
    """Reject any ``float`` anywhere inside ``value``."""
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int or Fraction")
    if isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_recursive(k, context)
            _reject_float_recursive(v, context)
    elif isinstance(value, (list, tuple, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, context)


def _ensure_exact_number(value: Any, context: str) -> int | Fraction:
    """Validate ``value`` is ``int`` or ``Fraction`` (rejecting ``bool`` and ``float``)."""
    if isinstance(value, (bool, float)) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{context} requires int or Fraction, got {type(value).__name__}")
    return value


def _to_fraction(value: Any, context: str) -> Fraction:
    """Convert ``int`` or ``Fraction`` to exact ``Fraction`` (rejecting ``bool``/``float``)."""
    exact = _ensure_exact_number(value, context)
    return exact if isinstance(exact, Fraction) else Fraction(exact, 1)


def _simplify_exact(value: Fraction) -> int | Fraction:
    """Return ``int`` when denominator is 1, else exact ``Fraction``."""
    return int(value.numerator) if value.denominator == 1 else value


def _exact_add(lhs: Any, rhs: Any, context: str = "exact_add") -> int | Fraction:
    """Add two exact ``int | Fraction`` values without float coercion."""
    a = _to_fraction(lhs, context)
    b = _to_fraction(rhs, context)
    return _simplify_exact(a + b)


def _exact_sub(lhs: Any, rhs: Any, context: str = "exact_sub") -> int | Fraction:
    """Subtract two exact ``int | Fraction`` values without float coercion."""
    a = _to_fraction(lhs, context)
    b = _to_fraction(rhs, context)
    return _simplify_exact(a - b)


def _freeze_value(value: Any, context: str) -> Any:
    """Recursively validate zero floats and freeze dicts/lists/sets deterministically."""
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int or Fraction")
    if isinstance(value, Mapping):
        items = sorted(
            ((str(k), _freeze_value(v, f"{context}[{k!r}]")) for k, v in value.items()),
            key=lambda kv: kv[0],
        )
        return MappingProxyType(dict(items))
    if isinstance(value, (list, tuple)):
        return tuple(_freeze_value(item, context) for item in value)
    if isinstance(value, (set, frozenset)):
        frozen_items = [_freeze_value(item, context) for item in value]
        return frozenset(frozen_items)
    return value


def _freeze_str_tuple(items: Iterable[Any]) -> tuple[str, ...]:
    return tuple(sorted({str(x) for x in items}))


def _freeze_ordered_str_tuple(items: Iterable[Any]) -> tuple[str, ...]:
    out: list[str] = []
    seen: set[str] = set()
    for x in items:
        sx = str(x)
        if sx not in seen:
            seen.add(sx)
            out.append(sx)
    return tuple(out)


def _format_fraction_display(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def _to_json_value(value: Any, *, canonical_hash_mode: bool = False) -> Any:
    """Convert internal structures to deterministic JSON-serializable values (zero floats)."""
    if isinstance(value, float):
        raise TypeError("Cannot serialize float in Thought Microscope JSON")
    if value is None or isinstance(value, (bool, int, str)):
        return value
    if isinstance(value, Stratum):
        return value.value
    if isinstance(value, Fraction):
        if canonical_hash_mode:
            return {"__fraction__": [value.numerator, value.denominator]}
        return _format_fraction_display(value)
    if hasattr(value, "to_canonical_dict") and canonical_hash_mode:
        return _to_json_value(value.to_canonical_dict(), canonical_hash_mode=True)
    if hasattr(value, "to_dict"):
        return _to_json_value(value.to_dict(), canonical_hash_mode=canonical_hash_mode)
    if isinstance(value, Mapping):
        return {
            str(k): _to_json_value(v, canonical_hash_mode=canonical_hash_mode)
            for k, v in sorted(value.items(), key=lambda kv: str(kv[0]))
        }
    if isinstance(value, (set, frozenset)):
        converted = [_to_json_value(x, canonical_hash_mode=canonical_hash_mode) for x in value]
        return sorted(converted, key=lambda x: json.dumps(x, sort_keys=True, ensure_ascii=False))
    if isinstance(value, (list, tuple)):
        return [_to_json_value(x, canonical_hash_mode=canonical_hash_mode) for x in value]
    raise TypeError(f"Unsupported value type for Thought Microscope JSON: {type(value).__name__}")


def canonical_json(payload: Any, *, indent: int | None = None) -> str:
    """Serialize ``payload`` deterministically to canonical UTF-8 JSON (zero floats)."""
    encoded_obj = _to_json_value(payload, canonical_hash_mode=False)
    if indent is None:
        return json.dumps(encoded_obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return json.dumps(encoded_obj, sort_keys=True, ensure_ascii=False, indent=indent)


def canonical_sha256(payload: Any) -> str:
    """Return deterministic SHA-256 hex digest over ``payload``'s canonical preimage."""
    encoded_obj = _to_json_value(payload, canonical_hash_mode=True)
    raw = json.dumps(encoded_obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _compare_values(actual: Any, expected: Any, op: str = "==") -> bool:
    """Compare ``actual`` and ``expected`` without float coercion."""
    if op not in _VALID_CMP_OPS:
        raise ValueError(f"Unsupported comparison operator: {op!r}")
    if isinstance(actual, float) or isinstance(expected, float):
        raise TypeError("Comparison values must not be float")
    if op == "==":
        return bool(actual == expected)
    if op == "!=":
        return bool(actual != expected)
    if op == "in":
        return bool(actual in expected) if expected is not None else False
    if op == "contains":
        return bool(expected in actual) if actual is not None else False
    if actual is None or expected is None:
        return False
    if op == ">":
        return bool(actual > expected)
    if op == ">=":
        return bool(actual >= expected)
    if op == "<":
        return bool(actual < expected)
    return bool(actual <= expected)


# ---------------------------------------------------------------------------
# Core Immutable State Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ResourceBudget:
    """Exact ``P2`` dissipative resource ledger ``(storage, floor, draw, supply)``."""

    storage: int | Fraction
    floor: int | Fraction = 0
    draw: int | Fraction = 0
    supply: int | Fraction = 0

    def __post_init__(self) -> None:
        object.__setattr__(self, "storage", _ensure_exact_number(self.storage, "ResourceBudget.storage"))
        object.__setattr__(self, "floor", _ensure_exact_number(self.floor, "ResourceBudget.floor"))
        object.__setattr__(self, "draw", _ensure_exact_number(self.draw, "ResourceBudget.draw"))
        object.__setattr__(self, "supply", _ensure_exact_number(self.supply, "ResourceBudget.supply"))

    @property
    def margin(self) -> int | Fraction:
        """Exact reserve margin ``storage - floor``."""
        return _exact_sub(self.storage, self.floor, "ResourceBudget.margin")

    @property
    def net_flow(self) -> int | Fraction:
        """Exact net replenishment ``supply - draw``."""
        return _exact_sub(self.supply, self.draw, "ResourceBudget.net_flow")

    @property
    def draw_le_supply(self) -> bool:
        """Return True iff ``draw <= supply`` (``P2`` non-deficit persistence)."""
        return _to_fraction(self.draw, "draw") <= _to_fraction(self.supply, "supply")

    @property
    def above_floor(self) -> bool:
        """Return True iff ``storage >= floor``."""
        return _to_fraction(self.storage, "storage") >= _to_fraction(self.floor, "floor")

    def step_applied(
        self,
        *,
        draw: int | Fraction | None = None,
        supply: int | Fraction | None = None,
    ) -> ResourceBudget:
        """Return updated budget after one ``storage + supply - draw`` step."""
        eff_draw = self.draw if draw is None else _ensure_exact_number(draw, "step.draw")
        eff_supply = self.supply if supply is None else _ensure_exact_number(supply, "step.supply")
        next_storage = _exact_sub(
            _exact_add(self.storage, eff_supply, "step_storage_supply"),
            eff_draw,
            "step_storage_draw",
        )
        return ResourceBudget(
            storage=next_storage,
            floor=self.floor,
            draw=eff_draw,
            supply=eff_supply,
        )

    def to_dict(self) -> dict[str, Any]:
        """Serialize resource budget with exact ``int | Fraction`` values."""
        return {
            "storage": _to_json_value(self.storage),
            "floor": _to_json_value(self.floor),
            "draw": _to_json_value(self.draw),
            "supply": _to_json_value(self.supply),
            "margin": _to_json_value(self.margin),
            "net_flow": _to_json_value(self.net_flow),
            "draw_le_supply": self.draw_le_supply,
            "above_floor": self.above_floor,
        }


def _coerce_resource_budget(val: ResourceBudget | Mapping[str, Any], name: str) -> ResourceBudget:
    if isinstance(val, ResourceBudget):
        return val
    if isinstance(val, Mapping):
        _reject_float_recursive(val, f"resources[{name!r}]")
        return ResourceBudget(
            storage=val.get("storage", 0),
            floor=val.get("floor", 0),
            draw=val.get("draw", 0),
            supply=val.get("supply", 0),
        )
    raise TypeError(f"Resource entry {name!r} must be ResourceBudget or Mapping, got {type(val).__name__}")


@dataclass(frozen=True, slots=True)
class BoundarySpec:
    """Explicit tri-partition boundary ``(inside, outside, interface)``."""

    inside: frozenset[str] = frozenset()
    outside: frozenset[str] = frozenset()
    interface: frozenset[str] = frozenset()

    def __post_init__(self) -> None:
        object.__setattr__(self, "inside", frozenset(str(x) for x in self.inside))
        object.__setattr__(self, "outside", frozenset(str(x) for x in self.outside))
        object.__setattr__(self, "interface", frozenset(str(x) for x in self.interface))

    def to_dict(self) -> dict[str, list[str]]:
        return {
            "inside": sorted(self.inside),
            "outside": sorted(self.outside),
            "interface": sorted(self.interface),
        }


def _coerce_boundaries(raw: Mapping[str, Any]) -> MappingProxyType[str, BoundarySpec]:
    if not raw:
        return MappingProxyType({})
    top_keys = set(raw.keys())
    if top_keys <= {"inside", "outside", "interface"} and all(
        not isinstance(v, (Mapping, BoundarySpec)) for v in raw.values()
    ):
        spec = BoundarySpec(
            inside=frozenset(raw.get("inside", ())),
            outside=frozenset(raw.get("outside", ())),
            interface=frozenset(raw.get("interface", ())),
        )
        return MappingProxyType({"default": spec})
    out: dict[str, BoundarySpec] = {}
    for b_id in sorted(raw.keys(), key=str):
        val = raw[b_id]
        if isinstance(val, BoundarySpec):
            out[str(b_id)] = val
        elif isinstance(val, Mapping):
            out[str(b_id)] = BoundarySpec(
                inside=frozenset(val.get("inside", ())),
                outside=frozenset(val.get("outside", ())),
                interface=frozenset(val.get("interface", ())),
            )
        else:
            raise TypeError(f"Boundary {b_id!r} must be BoundarySpec or Mapping")
    return MappingProxyType(out)


@dataclass(frozen=True, slots=True)
class Obligation:
    """Suspended unmet precondition tracked across composition steps."""

    obligation_id: str
    precondition: str
    source_op: str = ""
    step_index: int = -1
    target: str = ""
    detail: str = ""
    resolved: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "obligation_id": self.obligation_id,
            "precondition": self.precondition,
            "source_op": self.source_op,
            "step_index": self.step_index,
            "target": self.target,
            "detail": self.detail,
            "resolved": self.resolved,
        }


def _coerce_obligation(item: Obligation | Mapping[str, Any] | str) -> Obligation:
    if isinstance(item, Obligation):
        return item
    if isinstance(item, str):
        return Obligation(obligation_id=item, precondition=item)
    if isinstance(item, Mapping):
        _reject_float_recursive(item, "Obligation")
        oid = str(item.get("obligation_id") or item.get("precondition") or "obligation")
        return Obligation(
            obligation_id=oid,
            precondition=str(item.get("precondition", oid)),
            source_op=str(item.get("source_op", "")),
            step_index=int(item.get("step_index", -1)),
            target=str(item.get("target", "")),
            detail=str(item.get("detail", "")),
            resolved=bool(item.get("resolved", False)),
        )
    raise TypeError(f"Obligation must be Obligation, Mapping, or str; got {type(item).__name__}")


def _normalize_nested_mapping(
    raw: Mapping[Any, Any],
    *,
    context: str,
) -> MappingProxyType[str, MappingProxyType[str, Any]]:
    nested: dict[str, dict[str, Any]] = {}
    for k, v in raw.items():
        _reject_float_recursive(v, f"{context}[{k!r}]")
        if isinstance(k, tuple) and len(k) == 2:
            ent, attr_k = str(k[0]), str(k[1])
            nested.setdefault(ent, {})[attr_k] = _freeze_value(v, f"{context}[{ent!r}][{attr_k!r}]")
        elif isinstance(k, tuple) and len(k) == 3:
            ent, sub_a, sub_b = str(k[0]), str(k[1]), str(k[2])
            nested.setdefault(ent, {})[f"{sub_a}.{sub_b}"] = _freeze_value(
                v, f"{context}[{ent!r}][{sub_a}.{sub_b!r}]"
            )
        elif isinstance(v, Mapping):
            ent = str(k)
            bucket = nested.setdefault(ent, {})
            for sk, sv in v.items():
                bucket[str(sk)] = _freeze_value(sv, f"{context}[{ent!r}][{sk!r}]")
        else:
            nested.setdefault("default", {})[str(k)] = _freeze_value(v, f"{context}[{k!r}]")
    sorted_outer = {
        ent: MappingProxyType(dict(sorted(bucket.items(), key=lambda kv: kv[0])))
        for ent, bucket in sorted(nested.items(), key=lambda kv: kv[0])
    }
    return MappingProxyType(sorted_outer)


@dataclass(frozen=True, slots=True)
class Situation:
    """Single immutable world state inside a ``SituationSpace``."""

    world_id: str
    entities: frozenset[str] = frozenset()
    boundaries: Mapping[str, BoundarySpec | Mapping[str, Any]] = field(default_factory=dict)
    attrs: Mapping[Any, Any] = field(default_factory=dict)
    edges: frozenset[tuple[str, str, str]] = frozenset()
    views: Mapping[Any, Any] = field(default_factory=dict)
    resources: Mapping[str, ResourceBudget | Mapping[str, Any]] = field(default_factory=dict)
    commitments: Mapping[str, Any] | Iterable[str] = field(default_factory=dict)
    obligations: tuple[Obligation | Mapping[str, Any] | str, ...] = ()
    stratum: Stratum | str = Stratum.S1
    open_dimensions: frozenset[str] = frozenset()

    def __post_init__(self) -> None:
        if not isinstance(self.world_id, str) or not self.world_id:
            raise ValueError("Situation.world_id must be a non-empty string")
        object.__setattr__(self, "entities", frozenset(str(e) for e in self.entities))
        object.__setattr__(self, "boundaries", _coerce_boundaries(self.boundaries))
        object.__setattr__(self, "attrs", _normalize_nested_mapping(self.attrs, context="Situation.attrs"))
        object.__setattr__(
            self,
            "edges",
            frozenset((str(r), str(s), str(d)) for r, s, d in self.edges),
        )
        object.__setattr__(self, "views", _normalize_nested_mapping(self.views, context="Situation.views"))
        norm_res = {
            str(k): _coerce_resource_budget(v, str(k))
            for k, v in sorted(self.resources.items(), key=lambda kv: str(kv[0]))
        }
        object.__setattr__(self, "resources", MappingProxyType(norm_res))
        if isinstance(self.commitments, Mapping):
            _reject_float_recursive(self.commitments, "Situation.commitments")
            norm_comm = {
                str(k): _freeze_value(v, f"Situation.commitments[{k!r}]")
                for k, v in sorted(self.commitments.items(), key=lambda kv: str(kv[0]))
            }
        else:
            norm_comm = {str(c): True for c in sorted({str(x) for x in self.commitments})}
        object.__setattr__(self, "commitments", MappingProxyType(norm_comm))
        norm_obs = tuple(_coerce_obligation(o) for o in self.obligations)
        object.__setattr__(self, "obligations", norm_obs)
        object.__setattr__(self, "stratum", _coerce_stratum(self.stratum, "Situation.stratum"))
        object.__setattr__(self, "open_dimensions", frozenset(str(d) for d in self.open_dimensions))

    def get_attr(self, entity: str, key: str, default: Any = None) -> Any:
        """Return attribute value for ``(entity, key)`` or ``default``."""
        bucket = self.attrs.get(entity)
        if bucket is None:
            return default
        return bucket.get(key, default)

    def get_view(self, observer: str, key: str, default: Any = None) -> Any:
        """Return observer projection ``views[observer][key]`` or ``default``."""
        bucket = self.views.get(observer)
        if bucket is None:
            return default
        return bucket.get(key, default)

    def with_attr(self, entity: str, key: str, value: Any) -> Situation:
        """Return a new ``Situation`` with ``attrs[entity][key]`` set to ``value``."""
        _reject_float_recursive(value, f"with_attr({entity!r}, {key!r})")
        outer = {k: dict(v) for k, v in self.attrs.items()}
        outer.setdefault(entity, {})[key] = value
        return replace(self, attrs=outer)

    def with_view(self, observer: str, key: str, value: Any) -> Situation:
        """Return a new ``Situation`` with ``views[observer][key]`` set to ``value``."""
        _reject_float_recursive(value, f"with_view({observer!r}, {key!r})")
        outer = {k: dict(v) for k, v in self.views.items()}
        outer.setdefault(observer, {})[key] = value
        return replace(self, views=outer)

    def with_resource(self, resource_id: str, budget: ResourceBudget) -> Situation:
        """Return a new ``Situation`` with ``resources[resource_id]`` updated."""
        res = dict(self.resources)
        res[resource_id] = budget
        return replace(self, resources=res)

    def to_dict(self) -> dict[str, Any]:
        return {
            "world_id": self.world_id,
            "stratum": self.stratum.value,
            "entities": sorted(self.entities),
            "boundaries": {k: v.to_dict() for k, v in self.boundaries.items()},
            "attrs": {ent: _to_json_value(vals) for ent, vals in self.attrs.items()},
            "edges": [list(e) for e in sorted(self.edges)],
            "views": {obs: _to_json_value(vals) for obs, vals in self.views.items()},
            "resources": {rid: rb.to_dict() for rid, rb in self.resources.items()},
            "commitments": _to_json_value(self.commitments),
            "obligations": [o.to_dict() for o in self.obligations],
            "open_dimensions": sorted(self.open_dimensions),
        }


@dataclass(frozen=True, slots=True)
class PendingPolymorphism:
    """Tracks unresolved polymorphic branching introduced at an earlier step."""

    poly_id: str
    origin_step_index: int
    origin_op_id: str
    token: str = ""
    branch_tags: tuple[str, ...] = ()
    world_ids_by_branch: Mapping[str, tuple[str, ...]] = field(default_factory=dict)
    resolved: bool = False
    resolved_by_step_index: int | None = None
    resolved_by_op_id: str | None = None
    surviving_branches: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "branch_tags", tuple(str(b) for b in self.branch_tags))
        norm_map = {
            str(b): tuple(sorted(str(wid) for wid in wids))
            for b, wids in sorted(self.world_ids_by_branch.items(), key=lambda kv: str(kv[0]))
        }
        object.__setattr__(self, "world_ids_by_branch", MappingProxyType(norm_map))
        object.__setattr__(self, "surviving_branches", tuple(str(b) for b in self.surviving_branches))

    def to_dict(self) -> dict[str, Any]:
        return {
            "poly_id": self.poly_id,
            "origin_step_index": self.origin_step_index,
            "origin_op_id": self.origin_op_id,
            "token": self.token,
            "branch_tags": list(self.branch_tags),
            "world_ids_by_branch": {k: list(v) for k, v in self.world_ids_by_branch.items()},
            "resolved": self.resolved,
            "resolved_by_step_index": self.resolved_by_step_index,
            "resolved_by_op_id": self.resolved_by_op_id,
            "surviving_branches": list(self.surviving_branches),
        }


@dataclass(frozen=True, slots=True)
class SituationSpace:
    """Finite ensemble of compatible ``Situation`` worlds with exact ``Fraction`` weights."""

    worlds: Mapping[str, Situation] | Sequence[Situation]
    weights: Mapping[str, int | Fraction] = field(default_factory=dict)
    branch_tags: Mapping[str, Sequence[str]] = field(default_factory=dict)
    open_loci: tuple[str, ...] | Iterable[str] = ()
    taint_strata: frozenset[Stratum | str] = field(default_factory=frozenset)
    pending_polymorphisms: tuple[PendingPolymorphism, ...] = ()

    def __post_init__(self) -> None:
        if isinstance(self.worlds, Mapping):
            world_map: dict[str, Situation] = {}
            for wid, sit in sorted(self.worlds.items(), key=lambda kv: str(kv[0])):
                if str(wid) != sit.world_id:
                    raise ValueError(f"SituationSpace world key {wid!r} != Situation.world_id {sit.world_id!r}")
                world_map[sit.world_id] = sit
        else:
            world_map = {}
            for sit in self.worlds:
                if sit.world_id in world_map:
                    raise ValueError(f"Duplicate world_id in SituationSpace: {sit.world_id!r}")
                world_map[sit.world_id] = sit
            world_map = dict(sorted(world_map.items(), key=lambda kv: kv[0]))
        object.__setattr__(self, "worlds", MappingProxyType(world_map))

        if not self.weights:
            count = len(world_map)
            w_map = {wid: Fraction(1, count) for wid in world_map} if count > 0 else {}
        else:
            w_map = {}
            for wid in world_map:
                if wid not in self.weights:
                    raise ValueError(f"Missing weight for world {wid!r}")
                frac = _to_fraction(self.weights[wid], f"SituationSpace.weights[{wid!r}]")
                if frac < Fraction(0, 1):
                    raise ValueError(f"Weight for world {wid!r} must be >= 0, got {frac}")
                w_map[wid] = frac
            for extra_wid in self.weights:
                if str(extra_wid) not in world_map:
                    raise ValueError(f"Weight provided for unknown world {extra_wid!r}")
        object.__setattr__(self, "weights", MappingProxyType(w_map))

        b_map = {
            wid: _freeze_ordered_str_tuple(self.branch_tags.get(wid, ()))
            for wid in world_map
        }
        object.__setattr__(self, "branch_tags", MappingProxyType(b_map))

        object.__setattr__(self, "open_loci", _freeze_str_tuple(self.open_loci))

        strata_set = {_coerce_stratum(s, "SituationSpace.taint_strata") for s in self.taint_strata}
        for sit in world_map.values():
            strata_set.add(sit.stratum)
        if Stratum.U in strata_set and len(strata_set) > 1:
            raise Firewall2Error(
                "Isolated reading stratum U cannot coexist in SituationSpace with non-U strata"
            )
        object.__setattr__(self, "taint_strata", frozenset(strata_set))
        object.__setattr__(self, "pending_polymorphisms", tuple(self.pending_polymorphisms))

    @property
    def total_weight(self) -> Fraction:
        """Exact sum of world weights."""
        total = Fraction(0, 1)
        for w in self.weights.values():
            total += w
        return total

    def world_list(self) -> tuple[Situation, ...]:
        """Return canonically ordered worlds."""
        return tuple(self.worlds.values())

    def to_dict(self) -> dict[str, Any]:
        return {
            "worlds": {wid: sit.to_dict() for wid, sit in self.worlds.items()},
            "weights": {wid: _format_fraction_display(w) for wid, w in self.weights.items()},
            "branch_tags": {wid: list(tags) for wid, tags in self.branch_tags.items()},
            "open_loci": list(self.open_loci),
            "taint_strata": sorted(s.value for s in self.taint_strata),
            "pending_polymorphisms": [p.to_dict() for p in self.pending_polymorphisms],
        }


# ---------------------------------------------------------------------------
# Operator Specifications & IdiomDelta
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class IdiomDelta:
    """Explicit divergence between idiomatic compression and literal composition."""

    literal_op_ids: tuple[str, ...] = ()
    extra_conditions: tuple[str, ...] = ()
    dropped_structure: tuple[str, ...] = ()
    added_effects: tuple[str, ...] = ()
    provenance: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "literal_op_ids", tuple(str(x) for x in self.literal_op_ids))
        object.__setattr__(self, "extra_conditions", tuple(str(x) for x in self.extra_conditions))
        object.__setattr__(self, "dropped_structure", tuple(str(x) for x in self.dropped_structure))
        object.__setattr__(self, "added_effects", tuple(str(x) for x in self.added_effects))
        object.__setattr__(self, "provenance", str(self.provenance))

    def to_dict(self) -> dict[str, Any]:
        return {
            "literal_op_ids": list(self.literal_op_ids),
            "extra_conditions": list(self.extra_conditions),
            "dropped_structure": list(self.dropped_structure),
            "added_effects": list(self.added_effects),
            "provenance": self.provenance,
        }


@dataclass(frozen=True, slots=True)
class PreconditionSpec:
    """Declarative or callable precondition checked against each ``Situation``."""

    cond_id: str
    kind: str = "attr"
    target: str = ""
    key: str = ""
    expected: Any = True
    op: str = "=="
    mode: str = "suspend"  # "suspend" | "prune" | "require"
    predicate_fn: Callable[[Situation], bool] | None = None
    detail: str = ""

    def __post_init__(self) -> None:
        _reject_float_recursive(self.expected, f"PreconditionSpec({self.cond_id!r}).expected")
        if self.mode not in _VALID_PRECOND_MODES:
            raise ValueError(
                f"PreconditionSpec.mode must be in {sorted(_VALID_PRECOND_MODES)}, got {self.mode!r}"
            )
        if self.op not in _VALID_CMP_OPS:
            raise ValueError(f"PreconditionSpec.op invalid: {self.op!r}")

    def evaluate(self, situation: Situation) -> tuple[bool, bool]:
        """Return ``(present, satisfied)`` on ``situation``."""
        if self.predicate_fn is not None:
            return True, bool(self.predicate_fn(situation))
        if self.kind == "entity":
            present = self.target in situation.entities
            expected_bool = bool(self.expected)
            return present, (present is expected_bool)
        if self.kind == "attr":
            bucket = situation.attrs.get(self.target)
            if bucket is None or self.key not in bucket:
                return False, False
            return True, _compare_values(bucket[self.key], self.expected, self.op)
        if self.kind == "edge":
            src = self.target
            dst = str(self.expected)
            has_edge = (self.key, src, dst) in situation.edges
            want = self.op != "!="
            return has_edge, (has_edge is want)
        if self.kind == "view":
            bucket = situation.views.get(self.target)
            if bucket is None or self.key not in bucket:
                return False, False
            return True, _compare_values(bucket[self.key], self.expected, self.op)
        if self.kind == "resource_min":
            rb = situation.resources.get(self.target)
            if rb is None:
                return False, False
            min_val = _to_fraction(self.expected, "resource_min.expected")
            return True, _to_fraction(rb.storage, "storage") >= min_val
        if self.kind == "resource_above_floor":
            rb = situation.resources.get(self.target)
            if rb is None:
                return False, False
            return True, rb.above_floor
        if self.kind == "resource_draw_le_supply":
            rb = situation.resources.get(self.target)
            if rb is None:
                return False, False
            return True, rb.draw_le_supply
        if self.kind == "boundary_has":
            b = situation.boundaries.get(self.target)
            if b is None:
                return False, False
            zone = self.key or "inside"
            members = getattr(b, zone, frozenset())
            return True, str(self.expected) in members
        if self.kind == "commitment":
            if self.target not in situation.commitments:
                return False, False
            return True, _compare_values(situation.commitments[self.target], self.expected, self.op)
        if self.kind == "branch_tag":
            return False, False
        raise ValueError(f"Unsupported PreconditionSpec.kind: {self.kind!r}")

    def to_dict(self) -> dict[str, Any]:
        return {
            "cond_id": self.cond_id,
            "kind": self.kind,
            "target": self.target,
            "key": self.key,
            "expected": _to_json_value(self.expected),
            "op": self.op,
            "mode": self.mode,
            "detail": self.detail,
        }


@dataclass(frozen=True, slots=True)
class EffectSpec:
    """Declarative state effect executed by an ``OperatorSpec``."""

    kind: str
    target: str = ""
    key: str = ""
    value: Any = None
    extra: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        _reject_float_recursive(self.value, f"EffectSpec({self.kind!r}).value")
        _reject_float_recursive(self.extra, f"EffectSpec({self.kind!r}).extra")
        object.__setattr__(self, "extra", _freeze_value(self.extra, "EffectSpec.extra"))

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "target": self.target,
            "key": self.key,
            "value": _to_json_value(self.value),
            "extra": _to_json_value(self.extra),
        }


@dataclass(frozen=True, slots=True)
class BranchExpansion:
    """Polymorphic sense branch introduced by an operator and collapsible later."""

    branch_id: str
    label: str = ""
    token: str = ""
    weight_factor: int | Fraction = Fraction(1, 1)
    effects: tuple[EffectSpec, ...] = ()
    extra_attrs: Mapping[Any, Any] = field(default_factory=dict)
    extra_edges: frozenset[tuple[str, str, str]] = frozenset()
    extra_views: Mapping[Any, Any] = field(default_factory=dict)
    extra_resources: Mapping[str, ResourceBudget | Mapping[str, Any]] = field(default_factory=dict)
    extra_commitments: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.branch_id:
            raise ValueError("BranchExpansion.branch_id must be non-empty")
        wf = _to_fraction(self.weight_factor, f"BranchExpansion({self.branch_id!r}).weight_factor")
        if wf <= Fraction(0, 1):
            raise ValueError(f"BranchExpansion.weight_factor must be > 0, got {wf}")
        object.__setattr__(self, "weight_factor", wf)
        object.__setattr__(self, "effects", tuple(self.effects))
        object.__setattr__(self, "extra_attrs", _normalize_nested_mapping(self.extra_attrs, context="extra_attrs"))
        object.__setattr__(
            self,
            "extra_edges",
            frozenset((str(r), str(s), str(d)) for r, s, d in self.extra_edges),
        )
        object.__setattr__(self, "extra_views", _normalize_nested_mapping(self.extra_views, context="extra_views"))
        res = {
            str(k): _coerce_resource_budget(v, str(k))
            for k, v in sorted(self.extra_resources.items(), key=lambda kv: str(kv[0]))
        }
        object.__setattr__(self, "extra_resources", MappingProxyType(res))
        _reject_float_recursive(self.extra_commitments, "BranchExpansion.extra_commitments")
        comm = {
            str(k): _freeze_value(v, f"extra_commitments[{k!r}]")
            for k, v in sorted(self.extra_commitments.items(), key=lambda kv: str(kv[0]))
        }
        object.__setattr__(self, "extra_commitments", MappingProxyType(comm))

    def to_dict(self) -> dict[str, Any]:
        return {
            "branch_id": self.branch_id,
            "label": self.label,
            "token": self.token,
            "weight_factor": _format_fraction_display(_to_fraction(self.weight_factor, "weight_factor")),
            "effects": [e.to_dict() for e in self.effects],
        }


@dataclass(frozen=True, slots=True)
class PredicateCheck:
    """Explicit relational predicate ``P`` checked across merged quotient fibers."""

    pred_id: str
    kind: str = "attr"  # "attr" | "resource_above_floor" | "resource_draw_le_supply" | "edge" | "boundary_has" | "custom"
    target: str = ""
    key: str = ""
    expected: Any = True
    op: str = "=="
    predicate_fn: Callable[[Situation], bool] | None = None

    def __post_init__(self) -> None:
        _reject_float_recursive(self.expected, f"PredicateCheck({self.pred_id!r}).expected")
        if self.op not in _VALID_CMP_OPS:
            raise ValueError(f"PredicateCheck.op invalid: {self.op!r}")

    def holds(self, situation: Situation) -> bool:
        """Evaluate ``P(situation)`` strictly on relational state (never on bare noun names)."""
        if self.predicate_fn is not None:
            return bool(self.predicate_fn(situation))
        if self.kind == "resource_above_floor":
            rb = situation.resources.get(self.target)
            return False if rb is None else rb.above_floor
        if self.kind == "resource_draw_le_supply":
            rb = situation.resources.get(self.target)
            return False if rb is None else rb.draw_le_supply
        if self.kind == "attr":
            bucket = situation.attrs.get(self.target)
            if bucket is None or self.key not in bucket:
                return False
            return _compare_values(bucket[self.key], self.expected, self.op)
        if self.kind == "edge":
            has_edge = (self.key, self.target, str(self.expected)) in situation.edges
            return has_edge if self.op != "!=" else (not has_edge)
        if self.kind == "boundary_has":
            b = situation.boundaries.get(self.target)
            if b is None:
                return False
            zone = self.key or "inside"
            return str(self.expected) in getattr(b, zone, frozenset())
        raise ValueError(f"Unsupported PredicateCheck.kind: {self.kind!r}")

    def to_dict(self) -> dict[str, Any]:
        return {
            "pred_id": self.pred_id,
            "kind": self.kind,
            "target": self.target,
            "key": self.key,
            "expected": _to_json_value(self.expected),
            "op": self.op,
        }


@dataclass(frozen=True, slots=True)
class CoarsenSpec:
    """Explicit relational coarsening/quotient projection + monitored/unread predicates (``P1``)."""

    observer_id: str
    view_key: str
    projection_attrs: tuple[tuple[str, str], ...] = ()
    projection_resources: tuple[tuple[str, str], ...] = ()
    monitored_predicates: tuple[str, ...] = ()
    unread_predicates: tuple[PredicateCheck, ...] = ()
    dropped_keys: tuple[str, ...] = ()
    projection_fn: Callable[[Situation], Any] | None = None

    def __post_init__(self) -> None:
        if not self.observer_id or not self.view_key:
            raise ValueError("CoarsenSpec.observer_id and view_key must be non-empty")
        object.__setattr__(
            self,
            "projection_attrs",
            tuple((str(e), str(k)) for e, k in self.projection_attrs),
        )
        object.__setattr__(
            self,
            "projection_resources",
            tuple((str(r), str(f)) for r, f in self.projection_resources),
        )
        object.__setattr__(self, "monitored_predicates", tuple(str(x) for x in self.monitored_predicates))
        object.__setattr__(self, "unread_predicates", tuple(self.unread_predicates))
        object.__setattr__(self, "dropped_keys", tuple(str(x) for x in self.dropped_keys))

    def project(self, situation: Situation) -> Any:
        """Compute explicit quotient summary ``q(situation)``."""
        if self.projection_fn is not None:
            out = self.projection_fn(situation)
            _reject_float_recursive(out, "CoarsenSpec.projection_fn")
            return _freeze_value(out, "CoarsenSpec.projection_fn")
        if self.projection_attrs or self.projection_resources:
            summary: dict[str, Any] = {}
            for ent, attr_k in self.projection_attrs:
                summary[f"attr:{ent}.{attr_k}"] = situation.get_attr(ent, attr_k)
            for res_id, field_name in self.projection_resources:
                rb = situation.resources.get(res_id)
                summary[f"res:{res_id}.{field_name}"] = None if rb is None else getattr(rb, field_name, None)
            return MappingProxyType(dict(sorted(summary.items(), key=lambda kv: kv[0])))
        existing = situation.get_view(self.observer_id, self.view_key)
        return existing

    def to_dict(self) -> dict[str, Any]:
        return {
            "observer_id": self.observer_id,
            "view_key": self.view_key,
            "projection_attrs": [list(x) for x in self.projection_attrs],
            "projection_resources": [list(x) for x in self.projection_resources],
            "monitored_predicates": list(self.monitored_predicates),
            "unread_predicates": [p.to_dict() for p in self.unread_predicates],
            "dropped_keys": list(self.dropped_keys),
        }


@dataclass(frozen=True, slots=True)
class GluingConstraint:
    """``P3`` cross-context local compatibility / anti-scalarity gluing check."""

    constraint_id: str
    contexts: tuple[str, ...]
    kind: str = "shared_interface_eq"  # "shared_interface_eq" | "joint_resource_balance" | "cross_context_scalar_order" | "custom"
    shared_key: str = ""
    resource_ids: tuple[str, ...] = ()
    local_checks: tuple[tuple[str, str, Any], ...] = ()
    check_fn: Callable[[Situation], tuple[bool, str]] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "contexts", tuple(str(c) for c in self.contexts))
        object.__setattr__(self, "resource_ids", tuple(str(r) for r in self.resource_ids))
        _reject_float_recursive(self.local_checks, "GluingConstraint.local_checks")
        object.__setattr__(
            self,
            "local_checks",
            tuple((str(c), str(k), _freeze_value(v, "local_check")) for c, k, v in self.local_checks),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "constraint_id": self.constraint_id,
            "contexts": list(self.contexts),
            "kind": self.kind,
            "shared_key": self.shared_key,
            "resource_ids": list(self.resource_ids),
            "local_checks": [[c, k, _to_json_value(v)] for c, k, v in self.local_checks],
        }


@dataclass(frozen=True, slots=True)
class OperatorSpec:
    """Script-agnostic compositional thought/linguistic operator."""

    op_id: str
    skins: Mapping[str, str]
    cluster: str
    stratum: Stratum | str = Stratum.S1
    preconditions: tuple[PreconditionSpec, ...] = ()
    touched_dimensions: frozenset[str] = frozenset()
    branch_expansions: tuple[BranchExpansion, ...] = ()
    effects: tuple[EffectSpec, ...] = ()
    transition_fn: Callable[[Situation], Situation | Sequence[Situation]] | None = None
    coarsen_spec: CoarsenSpec | None = None
    gluing_constraints: tuple[GluingConstraint, ...] = ()
    lean_anchors: tuple[str, ...] = ()
    idiom_delta: IdiomDelta | None = None
    unmapped_tokens: tuple[str, ...] = ()
    entails_strata: frozenset[Stratum | str] = field(default_factory=frozenset)
    mutates_s1: bool = False
    filter_fn: Callable[[Situation], bool] | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.op_id, str) or not self.op_id:
            raise ValueError("OperatorSpec.op_id must be a non-empty string")
        if self.cluster not in _VALID_CLUSTER_SET:
            raise ValueError(f"OperatorSpec.cluster must be in {VALID_CLUSTERS!r}, got {self.cluster!r}")
        skins_norm = {str(k): str(v) for k, v in sorted(self.skins.items(), key=lambda kv: str(kv[0]))}
        object.__setattr__(self, "skins", MappingProxyType(skins_norm))
        st = _coerce_stratum(self.stratum, "OperatorSpec.stratum")
        object.__setattr__(self, "stratum", st)
        object.__setattr__(self, "preconditions", tuple(self.preconditions))
        object.__setattr__(self, "touched_dimensions", frozenset(str(d) for d in self.touched_dimensions))
        object.__setattr__(self, "branch_expansions", tuple(self.branch_expansions))
        object.__setattr__(self, "effects", tuple(self.effects))
        object.__setattr__(self, "gluing_constraints", tuple(self.gluing_constraints))
        anchors = tuple(str(a) for a in self.lean_anchors)
        object.__setattr__(self, "lean_anchors", anchors)
        object.__setattr__(self, "unmapped_tokens", tuple(str(t) for t in self.unmapped_tokens))
        entails = frozenset(_coerce_stratum(s, "OperatorSpec.entails_strata") for s in self.entails_strata)
        object.__setattr__(self, "entails_strata", entails)
        validate_operator_firewall(self)

    def skin_for(self, script: str) -> str:
        """Return display label for ``script`` (falling back to ``op_id``)."""
        if script not in _VALID_SCRIPT_SET:
            raise ValueError(f"Invalid script {script!r}; expected one of {VALID_SCRIPTS!r}")
        return self.skins.get(script, self.op_id)

    def to_canonical_dict(self) -> dict[str, Any]:
        """Return script-agnostic canonical dict (excludes display ``skins``)."""
        return {
            "op_id": self.op_id,
            "cluster": self.cluster,
            "stratum": self.stratum.value,
            "preconditions": [p.to_dict() for p in self.preconditions],
            "touched_dimensions": sorted(self.touched_dimensions),
            "branch_expansions": [b.to_dict() for b in self.branch_expansions],
            "effects": [e.to_dict() for e in self.effects],
            "coarsen_spec": None if self.coarsen_spec is None else self.coarsen_spec.to_dict(),
            "gluing_constraints": [g.to_dict() for g in self.gluing_constraints],
            "lean_anchors": list(self.lean_anchors),
            "idiom_delta": None if self.idiom_delta is None else self.idiom_delta.to_dict(),
            "unmapped_tokens": list(self.unmapped_tokens),
        }

    def to_dict(self) -> dict[str, Any]:
        out = self.to_canonical_dict()
        out["skins"] = dict(self.skins)
        return out


def validate_operator_firewall(op: OperatorSpec) -> None:
    """Enforce ``E_FW2_BLOCK`` and ``E_S1_IMMUTABLE`` on an ``OperatorSpec``."""
    # FW2: S3/U must never claim Lean anchors
    if op.stratum.forbid_lean_anchors and op.lean_anchors:
        raise Firewall2Error(
            f"Stratum {op.stratum.value} operator {op.op_id!r} cannot claim lean_anchors {op.lean_anchors!r}"
        )

    # FW2: S3/U cannot entail S1/S2 dynamics
    if op.stratum in (Stratum.S3, Stratum.U):
        if Stratum.S1 in op.entails_strata or Stratum.S2 in op.entails_strata:
            raise Firewall2Error(
                f"Stratum {op.stratum.value} operator {op.op_id!r} cannot entail S1/S2 dynamics"
            )
        for eff in op.effects:
            if eff.kind in _DYNAMICAL_EFFECT_KINDS:
                raise Firewall2Error(
                    f"Stratum {op.stratum.value} operator {op.op_id!r} cannot perform dynamical effect {eff.kind!r}"
                )
        if op.stratum is Stratum.U and (op.effects or op.transition_fn is not None):
            raise Firewall2Error(
                f"Isolated reading gloss U operator {op.op_id!r} cannot execute state transitions"
            )

    # FW2: S1/S2 cannot auto-derive S3
    if op.stratum in (Stratum.S1, Stratum.S2):
        if Stratum.S3 in op.entails_strata:
            raise Firewall2Error(
                f"Stratum {op.stratum.value} operator {op.op_id!r} cannot auto-derive normative S3"
            )
        for eff in op.effects:
            if eff.kind in _S3_DERIVATION_EFFECT_KINDS or str(eff.extra.get("target_stratum", "")).upper() == "S3":
                raise Firewall2Error(
                    f"Stratum {op.stratum.value} operator {op.op_id!r} cannot auto-derive normative S3 via {eff.kind!r}"
                )

    # S1 immutability: non-S1 cannot mutate S1 structure
    if op.stratum is not Stratum.S1:
        if op.mutates_s1:
            raise S1ImmutableError(
                f"Stratum {op.stratum.value} operator {op.op_id!r} cannot mutate immutable S1 definitions"
            )
        for eff in op.effects:
            if eff.kind in _S1_PROTECTED_EFFECT_KINDS or str(eff.extra.get("target_stratum", "")).upper() == "S1":
                raise S1ImmutableError(
                    f"Stratum {op.stratum.value} operator {op.op_id!r} cannot mutate S1 via {eff.kind!r}"
                )


# ---------------------------------------------------------------------------
# 6-Channel StepDelta & TraceResult Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class PreconditionChannel:
    """Channel 1: Precondition satisfaction, suspended obligations, violations."""

    satisfied: tuple[str, ...] = ()
    suspended_obligations: tuple[Obligation, ...] = ()
    violated: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "satisfied": list(self.satisfied),
            "suspended_obligations": [o.to_dict() for o in self.suspended_obligations],
            "violated": list(self.violated),
        }


@dataclass(frozen=True, slots=True)
class BackwardDisambiguation:
    """Record of an earlier polymorphic expansion collapsed by a later operator."""

    poly_id: str
    origin_step_index: int
    origin_op_id: str
    resolved_at_step_index: int
    resolved_by_op_id: str
    eliminated_branches: tuple[str, ...]
    surviving_branches: tuple[str, ...]
    collapsed_world_ids: tuple[str, ...]
    collapsed_to_unique: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "poly_id": self.poly_id,
            "origin_step_index": self.origin_step_index,
            "origin_op_id": self.origin_op_id,
            "resolved_at_step_index": self.resolved_at_step_index,
            "resolved_by_op_id": self.resolved_by_op_id,
            "eliminated_branches": list(self.eliminated_branches),
            "surviving_branches": list(self.surviving_branches),
            "collapsed_world_ids": list(self.collapsed_world_ids),
            "collapsed_to_unique": self.collapsed_to_unique,
        }


@dataclass(frozen=True, slots=True)
class InfoGainChannel:
    """Channel 2: Ensemble narrowing, pruned worlds, and backward disambiguations."""

    worlds_before: int
    worlds_after: int
    pruned_world_ids: tuple[str, ...] = ()
    narrowing_ratio: Fraction = Fraction(1, 1)
    backward_disambiguations: tuple[BackwardDisambiguation, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "narrowing_ratio",
            _to_fraction(self.narrowing_ratio, "InfoGainChannel.narrowing_ratio"),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "worlds_before": self.worlds_before,
            "worlds_after": self.worlds_after,
            "pruned_world_ids": list(self.pruned_world_ids),
            "narrowing_ratio": _format_fraction_display(self.narrowing_ratio),
            "backward_disambiguations": [b.to_dict() for b in self.backward_disambiguations],
        }


@dataclass(frozen=True, slots=True)
class QuotientMerge:
    """Equivalence class of worlds sharing an identical observer projection."""

    observer_id: str
    view_key: str
    shared_view: Any
    merged_world_ids: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "observer_id": self.observer_id,
            "view_key": self.view_key,
            "shared_view": _to_json_value(self.shared_view),
            "merged_world_ids": list(self.merged_world_ids),
        }


@dataclass(frozen=True, slots=True)
class BlindnessWitness:
    """Concrete ``P1`` ``FiberSplit`` witness: ``Agree w1 w2 ∧ P w1 ∧ ¬P w2``."""

    w1_id: str
    w2_id: str
    shared_view: Any
    split_predicate: str
    observer_id: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "w1_id": self.w1_id,
            "w2_id": self.w2_id,
            "shared_view": _to_json_value(self.shared_view),
            "split_predicate": self.split_predicate,
            "observer_id": self.observer_id,
        }


@dataclass(frozen=True, slots=True)
class InfoLossChannel:
    """Channel 3: Quotient merges and concrete ``FiberSplit`` blindness witnesses."""

    quotient_merges: tuple[QuotientMerge, ...] = ()
    blindness_witnesses: tuple[BlindnessWitness, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "quotient_merges": [q.to_dict() for q in self.quotient_merges],
            "blindness_witnesses": [b.to_dict() for b in self.blindness_witnesses],
        }


@dataclass(frozen=True, slots=True)
class BoundaryCut:
    """Single boundary change record across composition."""

    boundary_id: str
    kind: str  # "created" | "split" | "merged" | "shifted"
    related_ids: tuple[str, ...] = ()
    added_inside: tuple[str, ...] = ()
    removed_inside: tuple[str, ...] = ()
    added_outside: tuple[str, ...] = ()
    removed_outside: tuple[str, ...] = ()
    added_interface: tuple[str, ...] = ()
    removed_interface: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "boundary_id": self.boundary_id,
            "kind": self.kind,
            "related_ids": list(self.related_ids),
            "added_inside": list(self.added_inside),
            "removed_inside": list(self.removed_inside),
            "added_outside": list(self.added_outside),
            "removed_outside": list(self.removed_outside),
            "added_interface": list(self.added_interface),
            "removed_interface": list(self.removed_interface),
        }


@dataclass(frozen=True, slots=True)
class BoundaryCutsChannel:
    """Channel 4: Boundary creations, splits, merges, and shifts."""

    created: tuple[BoundaryCut, ...] = ()
    split: tuple[BoundaryCut, ...] = ()
    merged: tuple[BoundaryCut, ...] = ()
    shifted: tuple[BoundaryCut, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "created": [c.to_dict() for c in self.created],
            "split": [s.to_dict() for s in self.split],
            "merged": [m.to_dict() for m in self.merged],
            "shifted": [sh.to_dict() for sh in self.shifted],
        }


@dataclass(frozen=True, slots=True)
class ResourceDelta:
    """``P2`` dissipative flow and reserve floor margin check per world and resource."""

    world_id: str
    resource_id: str
    storage_before: int | Fraction
    storage_after: int | Fraction
    floor: int | Fraction
    draw: int | Fraction
    supply: int | Fraction
    net_flow: int | Fraction
    draw_le_supply: bool
    margin_before: int | Fraction
    margin_after: int | Fraction
    above_floor: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "world_id": self.world_id,
            "resource_id": self.resource_id,
            "storage_before": _to_json_value(self.storage_before),
            "storage_after": _to_json_value(self.storage_after),
            "floor": _to_json_value(self.floor),
            "draw": _to_json_value(self.draw),
            "supply": _to_json_value(self.supply),
            "net_flow": _to_json_value(self.net_flow),
            "draw_le_supply": self.draw_le_supply,
            "margin_before": _to_json_value(self.margin_before),
            "margin_after": _to_json_value(self.margin_after),
            "above_floor": self.above_floor,
        }


@dataclass(frozen=True, slots=True)
class EdgeDelta:
    """Directed relational edge additions and removals in a world."""

    world_id: str
    added: tuple[tuple[str, str, str], ...] = ()
    removed: tuple[tuple[str, str, str], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "world_id": self.world_id,
            "added": [list(e) for e in self.added],
            "removed": [list(e) for e in self.removed],
        }


@dataclass(frozen=True, slots=True)
class CommitmentDelta:
    """Commitment additions, removals, and modifications in a world."""

    world_id: str
    added: Mapping[str, Any] = field(default_factory=dict)
    removed: tuple[str, ...] = ()
    changed: Mapping[str, tuple[Any, Any]] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "added", _freeze_value(self.added, "CommitmentDelta.added"))
        object.__setattr__(self, "removed", tuple(str(r) for r in self.removed))
        object.__setattr__(self, "changed", _freeze_value(self.changed, "CommitmentDelta.changed"))

    def to_dict(self) -> dict[str, Any]:
        return {
            "world_id": self.world_id,
            "added": _to_json_value(self.added),
            "removed": list(self.removed),
            "changed": _to_json_value(self.changed),
        }


@dataclass(frozen=True, slots=True)
class GluingWitness:
    """``P3`` cross-context gluing contradiction witness."""

    constraint_id: str
    world_id: str
    contexts: tuple[str, ...]
    status: str  # "CONTRADICTION"
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "constraint_id": self.constraint_id,
            "world_id": self.world_id,
            "contexts": list(self.contexts),
            "status": self.status,
            "detail": self.detail,
        }


@dataclass(frozen=True, slots=True)
class DynamicsChangesChannel:
    """Channel 5: ``P2`` resource deltas, edges, commitments, and ``P3`` gluing status."""

    resource_deltas: tuple[ResourceDelta, ...] = ()
    edge_deltas: tuple[EdgeDelta, ...] = ()
    commitment_deltas: tuple[CommitmentDelta, ...] = ()
    p3_gluing_status: str = "NONE"  # "NONE" | "GLUED" | "CONTRADICTION"
    p3_contradiction_witnesses: tuple[GluingWitness, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "resource_deltas": [r.to_dict() for r in self.resource_deltas],
            "edge_deltas": [e.to_dict() for e in self.edge_deltas],
            "commitment_deltas": [c.to_dict() for c in self.commitment_deltas],
            "p3_gluing_status": self.p3_gluing_status,
            "p3_contradiction_witnesses": [w.to_dict() for w in self.p3_contradiction_witnesses],
        }


@dataclass(frozen=True, slots=True)
class OpenResidualChannel:
    """Channel 6: Untouched dimensions as ``OPEN_LOCUS``, unmapped tokens, idiom delta."""

    untouched_dimensions: tuple[str, ...] = ()
    dimension_markers: Mapping[str, str] = field(default_factory=dict)
    unmapped_tokens: tuple[str, ...] = ()
    idiom_delta: IdiomDelta | None = None

    def __post_init__(self) -> None:
        dims = _freeze_str_tuple(self.untouched_dimensions)
        object.__setattr__(self, "untouched_dimensions", dims)
        markers = {d: OPEN_LOCUS for d in dims}
        if self.dimension_markers:
            for k, v in self.dimension_markers.items():
                markers[str(k)] = str(v)
        object.__setattr__(self, "dimension_markers", MappingProxyType(dict(sorted(markers.items()))))
        object.__setattr__(self, "unmapped_tokens", tuple(str(t) for t in self.unmapped_tokens))

    def to_dict(self) -> dict[str, Any]:
        return {
            "untouched_dimensions": list(self.untouched_dimensions),
            "dimension_markers": dict(self.dimension_markers),
            "unmapped_tokens": list(self.unmapped_tokens),
            "idiom_delta": None if self.idiom_delta is None else self.idiom_delta.to_dict(),
        }


@dataclass(frozen=True, slots=True)
class StepDelta:
    """Exact 6-channel trace for a single operator composition step."""

    step_index: int
    op_id: str
    skin_label: str
    cluster: str
    stratum: Stratum
    preconditions: PreconditionChannel
    info_gain: InfoGainChannel
    info_loss: InfoLossChannel
    boundary_cuts: BoundaryCutsChannel
    dynamics_changes: DynamicsChangesChannel
    open_residual: OpenResidualChannel
    lean_anchors: tuple[str, ...] = ()
    canonical_sha256: str = ""

    def __post_init__(self) -> None:
        if not self.canonical_sha256:
            object.__setattr__(self, "canonical_sha256", canonical_sha256(self.to_canonical_dict()))

    def to_canonical_dict(self) -> dict[str, Any]:
        """Return script-agnostic canonical step dictionary for hashing and isomorphism."""
        return {
            "step_index": self.step_index,
            "op_id": self.op_id,
            "cluster": self.cluster,
            "stratum": self.stratum.value,
            "lean_anchors": list(self.lean_anchors),
            "preconditions": self.preconditions.to_dict(),
            "info_gain": self.info_gain.to_dict(),
            "info_loss": self.info_loss.to_dict(),
            "boundary_cuts": self.boundary_cuts.to_dict(),
            "dynamics_changes": self.dynamics_changes.to_dict(),
            "open_residual": self.open_residual.to_dict(),
        }

    def to_dict(self) -> dict[str, Any]:
        out = self.to_canonical_dict()
        out["skin_label"] = self.skin_label
        out["canonical_sha256"] = self.canonical_sha256
        return out


@dataclass(frozen=True, slots=True)
class TraceResult:
    """Complete deterministic composition trace with finite-log firewall stamp."""

    script: str
    initial_space: SituationSpace
    final_space: SituationSpace
    steps: tuple[StepDelta, ...]
    retroactive_resolutions: tuple[BackwardDisambiguation, ...] = ()
    canonical_sha256: str = ""
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL

    def __post_init__(self) -> None:
        if self.overall_certification != CERTIFICATION_FIREWALL:
            raise FiniteLogCertificationError(
                f"Refused non-firewall certification {self.overall_certification!r}; "
                f"must equal {CERTIFICATION_FIREWALL!r}"
            )
        if not self.canonical_sha256:
            object.__setattr__(self, "canonical_sha256", canonical_sha256(self.to_canonical_dict()))

    def to_canonical_dict(self) -> dict[str, Any]:
        """Return script-agnostic canonical trace payload."""
        return {
            "initial_space": self.initial_space.to_dict(),
            "steps": [s.to_canonical_dict() for s in self.steps],
            "final_space": self.final_space.to_dict(),
            "retroactive_resolutions": [r.to_dict() for r in self.retroactive_resolutions],
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": self.normative_stance,
        }

    def to_dict(self) -> dict[str, Any]:
        """Serialize full trace, stamping ``overall_certification = NEVER_CERTIFIED_BY_FINITE_LOGS``."""
        return {
            "script": self.script,
            "initial_space": self.initial_space.to_dict(),
            "steps": [s.to_dict() for s in self.steps],
            "final_space": self.final_space.to_dict(),
            "retroactive_resolutions": [r.to_dict() for r in self.retroactive_resolutions],
            "canonical_sha256": self.canonical_sha256,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": self.normative_stance,
        }

    def to_json(self, *, indent: int | None = None) -> str:
        """Serialize full trace to deterministic canonical JSON (zero floats)."""
        return canonical_json(self.to_dict(), indent=indent)


@dataclass(frozen=True, slots=True)
class IsomorphismReport:
    """Verification report proving script isomorphism across ``zh``, ``en``, ``sym``."""

    isomorphic: bool
    script_a: str
    script_b: str
    sha256_a: str
    sha256_b: str
    step_count_a: int
    step_count_b: int
    step_sha256_pairs: tuple[tuple[str, str], ...]
    mismatches: tuple[str, ...] = ()
    all_scripts_sha256: Mapping[str, str] = field(default_factory=dict)
    overall_certification: str = CERTIFICATION_FIREWALL

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "all_scripts_sha256",
            MappingProxyType({str(k): str(v) for k, v in sorted(self.all_scripts_sha256.items())}),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "isomorphic": self.isomorphic,
            "script_a": self.script_a,
            "script_b": self.script_b,
            "sha256_a": self.sha256_a,
            "sha256_b": self.sha256_b,
            "step_count_a": self.step_count_a,
            "step_count_b": self.step_count_b,
            "step_sha256_pairs": [list(pair) for pair in self.step_sha256_pairs],
            "mismatches": list(self.mismatches),
            "all_scripts_sha256": dict(self.all_scripts_sha256),
            "overall_certification": CERTIFICATION_FIREWALL,
        }

    def to_json(self, *, indent: int | None = None) -> str:
        return canonical_json(self.to_dict(), indent=indent)


# ---------------------------------------------------------------------------
# Internal Transition, Diffing, Coarsening, & P3 Gluing Helpers
# ---------------------------------------------------------------------------


def _apply_effect(
    situation: Situation,
    effect: EffectSpec,
    *,
    op_stratum: Stratum,
    explicit_cuts: list[BoundaryCut],
    touched_resources: set[str],
) -> Situation:
    """Apply one declarative ``EffectSpec`` to ``situation`` immutably."""
    kind = effect.kind
    if kind == "set_attr":
        return situation.with_attr(effect.target, effect.key, effect.value)
    if kind == "delta_attr":
        cur = situation.get_attr(effect.target, effect.key, 0)
        return situation.with_attr(effect.target, effect.key, _exact_add(cur, effect.value, "delta_attr"))
    if kind == "add_entity":
        return replace(situation, entities=situation.entities | {effect.target})
    if kind == "remove_entity":
        return replace(situation, entities=situation.entities - {effect.target})
    if kind == "add_edge":
        return replace(situation, edges=situation.edges | {(effect.key, effect.target, str(effect.value))})
    if kind == "remove_edge":
        return replace(situation, edges=situation.edges - {(effect.key, effect.target, str(effect.value))})
    if kind == "set_view":
        return situation.with_view(effect.target, effect.key, effect.value)
    if kind in ("resource_delta", "resource_set", "resource_step"):
        touched_resources.add(effect.target)
        res_map = dict(situation.resources)
        prev = res_map.get(effect.target, ResourceBudget(storage=0))
        if kind == "resource_set":
            if isinstance(effect.value, Mapping):
                nxt = _coerce_resource_budget(effect.value, effect.target)
            elif effect.key in ("storage", "floor", "draw", "supply"):
                nxt = replace(prev, **{effect.key: _ensure_exact_number(effect.value, "resource_set")})
            else:
                raise ValueError(f"Invalid resource_set field: {effect.key!r}")
        elif kind == "resource_delta":
            if effect.key in ("storage", "floor", "draw", "supply"):
                cur_val = getattr(prev, effect.key)
                nxt = replace(prev, **{effect.key: _exact_add(cur_val, effect.value, "resource_delta")})
            else:
                raise ValueError(f"Invalid resource_delta field: {effect.key!r}")
        else:  # resource_step
            draw_val = prev.draw
            supply_val = prev.supply
            if isinstance(effect.value, Mapping):
                if "draw" in effect.value:
                    draw_val = _ensure_exact_number(effect.value["draw"], "resource_step.draw")
                if "supply" in effect.value:
                    supply_val = _ensure_exact_number(effect.value["supply"], "resource_step.supply")
            elif "draw" in effect.extra or "supply" in effect.extra:
                if "draw" in effect.extra:
                    draw_val = _ensure_exact_number(effect.extra["draw"], "resource_step.draw")
                if "supply" in effect.extra:
                    supply_val = _ensure_exact_number(effect.extra["supply"], "resource_step.supply")
            nxt = prev.step_applied(draw=draw_val, supply=supply_val)
        res_map[effect.target] = nxt
        return replace(situation, resources=res_map)
    if kind == "create_boundary":
        b_map = dict(situation.boundaries)
        raw_val = effect.value if isinstance(effect.value, (BoundarySpec, Mapping)) else {}
        spec = raw_val if isinstance(raw_val, BoundarySpec) else BoundarySpec(
            inside=frozenset(raw_val.get("inside", ())),
            outside=frozenset(raw_val.get("outside", ())),
            interface=frozenset(raw_val.get("interface", ())),
        )
        b_map[effect.target] = spec
        explicit_cuts.append(
            BoundaryCut(
                boundary_id=effect.target,
                kind="created",
                added_inside=tuple(sorted(spec.inside)),
                added_outside=tuple(sorted(spec.outside)),
                added_interface=tuple(sorted(spec.interface)),
            )
        )
        return replace(situation, boundaries=b_map)
    if kind == "split_boundary":
        b_map = dict(situation.boundaries)
        b_map.pop(effect.target, None)
        into = dict(effect.value.get("into", {})) if isinstance(effect.value, Mapping) else {}
        into_ids: list[str] = []
        for new_id, new_raw in sorted(into.items(), key=lambda kv: str(kv[0])):
            sid = str(new_id)
            into_ids.append(sid)
            b_map[sid] = new_raw if isinstance(new_raw, BoundarySpec) else BoundarySpec(
                inside=frozenset(new_raw.get("inside", ())),
                outside=frozenset(new_raw.get("outside", ())),
                interface=frozenset(new_raw.get("interface", ())),
            )
        explicit_cuts.append(
            BoundaryCut(boundary_id=effect.target, kind="split", related_ids=tuple(into_ids))
        )
        return replace(situation, boundaries=b_map)
    if kind == "merge_boundary":
        b_map = dict(situation.boundaries)
        sources = tuple(str(x) for x in effect.value.get("from", ())) if isinstance(effect.value, Mapping) else ()
        acc_in: set[str] = set()
        acc_out: set[str] = set()
        acc_iface: set[str] = set()
        for src_id in sources:
            prev_b = b_map.pop(src_id, None)
            if prev_b is not None:
                acc_in |= prev_b.inside
                acc_out |= prev_b.outside
                acc_iface |= prev_b.interface
        b_map[effect.target] = BoundarySpec(
            inside=frozenset(acc_in),
            outside=frozenset(acc_out - acc_in),
            interface=frozenset(acc_iface),
        )
        explicit_cuts.append(
            BoundaryCut(boundary_id=effect.target, kind="merged", related_ids=sources)
        )
        return replace(situation, boundaries=b_map)
    if kind == "shift_boundary":
        b_map = dict(situation.boundaries)
        prev_b = b_map.get(effect.target, BoundarySpec())
        patch = effect.value if isinstance(effect.value, Mapping) else {}
        add_in = frozenset(str(x) for x in patch.get("add_inside", ()))
        rem_in = frozenset(str(x) for x in patch.get("remove_inside", ()))
        add_out = frozenset(str(x) for x in patch.get("add_outside", ()))
        rem_out = frozenset(str(x) for x in patch.get("remove_outside", ()))
        add_iface = frozenset(str(x) for x in patch.get("add_interface", ()))
        rem_iface = frozenset(str(x) for x in patch.get("remove_interface", ()))
        b_map[effect.target] = BoundarySpec(
            inside=(prev_b.inside - rem_in) | add_in,
            outside=(prev_b.outside - rem_out) | add_out,
            interface=(prev_b.interface - rem_iface) | add_iface,
        )
        return replace(situation, boundaries=b_map)
    if kind == "add_commitment":
        if op_stratum in (Stratum.S1, Stratum.S2) and str(effect.extra.get("stratum", "")).upper() == "S3":
            raise Firewall2Error(f"Stratum {op_stratum.value} cannot add S3 normative commitment")
        comm = dict(situation.commitments)
        comm[effect.target] = True if effect.value is None else effect.value
        return replace(situation, commitments=comm)
    if kind == "remove_commitment":
        comm = dict(situation.commitments)
        comm.pop(effect.target, None)
        return replace(situation, commitments=comm)
    if kind == "resolve_obligation":
        new_obs = tuple(
            replace(o, resolved=True) if o.obligation_id == effect.target else o
            for o in situation.obligations
        )
        return replace(situation, obligations=new_obs)
    if kind == "mark_open_locus":
        return replace(situation, open_dimensions=situation.open_dimensions | {effect.target})
    if kind == "resource_check":
        touched_resources.add(effect.target)
        return situation
    raise ValueError(f"Unsupported EffectSpec.kind: {kind!r}")


def _validate_transition_post_state(before: Situation, after: Situation, op: OperatorSpec) -> None:
    """Enforce ``E_FW2_BLOCK`` and ``E_S1_IMMUTABLE`` after custom ``transition_fn``."""
    if op.stratum in (Stratum.S3, Stratum.U):
        if (
            before.entities != after.entities
            or before.attrs != after.attrs
            or before.edges != after.edges
            or before.resources != after.resources
            or before.boundaries != after.boundaries
        ):
            raise Firewall2Error(
                f"Stratum {op.stratum.value} operator {op.op_id!r} transition_fn mutated S1/S2 dynamics"
            )
    if op.stratum is not Stratum.S1 and before.stratum is Stratum.S1 and after.stratum is not Stratum.S1:
        # Non-S1 operators may record S2 taint on SituationSpace without erasing S1 origin;
        # mutating S1 world stratum to S1 by S2/S3 or vice versa is guarded here.
        if op.stratum is Stratum.S2 and after.stratum is Stratum.S3:
            raise Firewall2Error(f"S2 operator {op.op_id!r} cannot auto-derive S3 world stratum")
    if op.stratum is Stratum.S2 and before.stratum is not Stratum.S1 and after.stratum is Stratum.S1:
        raise S1ImmutableError(f"S2 operator {op.op_id!r} cannot promote world to S1")
    if op.stratum in (Stratum.S1, Stratum.S2) and after.stratum is Stratum.S3 and before.stratum is not Stratum.S3:
        raise Firewall2Error(f"Stratum {op.stratum.value} operator {op.op_id!r} cannot auto-derive S3")


def _diff_boundaries(
    before_map: Mapping[str, BoundarySpec],
    after_map: Mapping[str, BoundarySpec],
    explicit_cuts: Sequence[BoundaryCut],
) -> tuple[list[BoundaryCut], list[BoundaryCut], list[BoundaryCut], list[BoundaryCut]]:
    """Diff boundaries between ``before_map`` and ``after_map``, merging explicit cuts."""
    created: list[BoundaryCut] = [c for c in explicit_cuts if c.kind == "created"]
    split: list[BoundaryCut] = [c for c in explicit_cuts if c.kind == "split"]
    merged: list[BoundaryCut] = [c for c in explicit_cuts if c.kind == "merged"]
    shifted: list[BoundaryCut] = [c for c in explicit_cuts if c.kind == "shifted"]

    explicit_ids: set[str] = {c.boundary_id for c in explicit_cuts}
    for c in explicit_cuts:
        explicit_ids.update(c.related_ids)

    all_ids = sorted(set(before_map.keys()) | set(after_map.keys()))
    for bid in all_ids:
        b_prev = before_map.get(bid)
        b_next = after_map.get(bid)
        if b_prev is None and b_next is not None:
            if bid not in explicit_ids:
                created.append(
                    BoundaryCut(
                        boundary_id=bid,
                        kind="created",
                        added_inside=tuple(sorted(b_next.inside)),
                        added_outside=tuple(sorted(b_next.outside)),
                        added_interface=tuple(sorted(b_next.interface)),
                    )
                )
        elif b_prev is not None and b_next is not None and b_prev != b_next:
            shifted.append(
                BoundaryCut(
                    boundary_id=bid,
                    kind="shifted",
                    added_inside=tuple(sorted(b_next.inside - b_prev.inside)),
                    removed_inside=tuple(sorted(b_prev.inside - b_next.inside)),
                    added_outside=tuple(sorted(b_next.outside - b_prev.outside)),
                    removed_outside=tuple(sorted(b_prev.outside - b_next.outside)),
                    added_interface=tuple(sorted(b_next.interface - b_prev.interface)),
                    removed_interface=tuple(sorted(b_prev.interface - b_next.interface)),
                )
            )
    return created, split, merged, shifted


def _diff_resources(
    before: Situation,
    after: Situation,
    touched_resources: set[str],
) -> list[ResourceDelta]:
    deltas: list[ResourceDelta] = []
    all_rids = sorted(set(before.resources.keys()) | set(after.resources.keys()))
    for rid in all_rids:
        rb_prev = before.resources.get(rid)
        rb_next = after.resources.get(rid)
        if rb_next is None:
            continue
        if rb_prev == rb_next and rid not in touched_resources:
            continue
        base_prev = rb_prev if rb_prev is not None else ResourceBudget(storage=0)
        deltas.append(
            ResourceDelta(
                world_id=after.world_id,
                resource_id=rid,
                storage_before=base_prev.storage,
                storage_after=rb_next.storage,
                floor=rb_next.floor,
                draw=rb_next.draw,
                supply=rb_next.supply,
                net_flow=rb_next.net_flow,
                draw_le_supply=rb_next.draw_le_supply,
                margin_before=base_prev.margin,
                margin_after=rb_next.margin,
                above_floor=rb_next.above_floor,
            )
        )
    return deltas


def _diff_edges(before: Situation, after: Situation) -> EdgeDelta | None:
    added = tuple(sorted(after.edges - before.edges))
    removed = tuple(sorted(before.edges - after.edges))
    if not added and not removed:
        return None
    return EdgeDelta(world_id=after.world_id, added=added, removed=removed)


def _diff_commitments(before: Situation, after: Situation) -> CommitmentDelta | None:
    prev_k = set(before.commitments.keys())
    next_k = set(after.commitments.keys())
    added = {k: after.commitments[k] for k in sorted(next_k - prev_k)}
    removed = tuple(sorted(prev_k - next_k))
    changed = {
        k: (before.commitments[k], after.commitments[k])
        for k in sorted(prev_k & next_k)
        if before.commitments[k] != after.commitments[k]
    }
    if not added and not removed and not changed:
        return None
    return CommitmentDelta(world_id=after.world_id, added=added, removed=removed, changed=changed)


def _evaluate_p3_gluing(
    constraints: Sequence[GluingConstraint],
    worlds: Sequence[Situation],
) -> tuple[str, tuple[GluingWitness, ...]]:
    """Evaluate ``P3`` cross-context gluing checks across surviving worlds."""
    if not constraints:
        return "NONE", ()
    witnesses: list[GluingWitness] = []
    for gc in constraints:
        for w in worlds:
            if gc.check_fn is not None:
                ok, detail = gc.check_fn(w)
                if not ok:
                    witnesses.append(
                        GluingWitness(
                            constraint_id=gc.constraint_id,
                            world_id=w.world_id,
                            contexts=gc.contexts,
                            status="CONTRADICTION",
                            detail=detail,
                        )
                    )
                continue

            if gc.kind == "shared_interface_eq":
                # Check whether listed contexts agree on `shared_key` in views or attrs.
                observed_vals: dict[str, Any] = {}
                for ctx in gc.contexts:
                    val = w.get_view(ctx, gc.shared_key)
                    if val is None:
                        val = w.get_attr(ctx, gc.shared_key)
                    if val is not None:
                        observed_vals[ctx] = val
                distinct_vals = {canonical_json(v) for v in observed_vals.values()}
                if len(distinct_vals) > 1:
                    witnesses.append(
                        GluingWitness(
                            constraint_id=gc.constraint_id,
                            world_id=w.world_id,
                            contexts=gc.contexts,
                            status="CONTRADICTION",
                            detail=(
                                f"Local contexts {gc.contexts!r} disagree on {gc.shared_key!r}: "
                                f"{ {c: _to_json_value(v) for c, v in observed_vals.items()} }"
                            ),
                        )
                    )

            elif gc.kind == "joint_resource_balance":
                rids = gc.resource_ids or tuple(gc.contexts)
                local_budgets = [w.resources[r] for r in rids if r in w.resources]
                if local_budgets:
                    total_draw = Fraction(0, 1)
                    total_supply = Fraction(0, 1)
                    for rb in local_budgets:
                        total_draw += _to_fraction(rb.draw, "draw")
                        total_supply += _to_fraction(rb.supply, "supply")
                    shared_cap_raw = w.get_attr("shared", gc.shared_key) if gc.shared_key else None
                    cap = total_supply if shared_cap_raw is None else _to_fraction(shared_cap_raw, "shared_cap")
                    if total_draw > cap:
                        witnesses.append(
                            GluingWitness(
                                constraint_id=gc.constraint_id,
                                world_id=w.world_id,
                                contexts=gc.contexts,
                                status="CONTRADICTION",
                                detail=(
                                    f"Joint draw {_format_fraction_display(total_draw)} exceeds "
                                    f"shared supply/cap {_format_fraction_display(cap)} across {rids!r}"
                                ),
                            )
                        )

            elif gc.kind == "cross_context_scalar_order":
                # `total_refutes_crossed_relations` (Becoming.Kernel.Enriched):
                # Check if contexts display crossed preferences/survival on `shared_key` (or local_checks).
                if len(gc.contexts) >= 2:
                    c1, c2 = gc.contexts[0], gc.contexts[1]
                    v1 = w.get_attr(c1, gc.shared_key)
                    v2 = w.get_attr(c2, gc.shared_key)
                    if isinstance(v1, Mapping) and isinstance(v2, Mapping):
                        keys = sorted(set(v1.keys()) & set(v2.keys()))
                        for i, ka in enumerate(keys):
                            for kb in keys[i + 1 :]:
                                a1, b1 = v1[ka], v1[kb]
                                a2, b2 = v2[ka], v2[kb]
                                if ((a1 > b1 and a2 < b2) or (a1 < b1 and a2 > b2)):
                                    witnesses.append(
                                        GluingWitness(
                                            constraint_id=gc.constraint_id,
                                            world_id=w.world_id,
                                            contexts=gc.contexts,
                                            status="CONTRADICTION",
                                            detail=(
                                                f"Crossed relation between {c1!r} ({ka}:{a1} vs {kb}:{b1}) "
                                                f"and {c2!r} ({ka}:{a2} vs {kb}:{b2}) cannot flatten to total scalar order"
                                            ),
                                        )
                                    )
                                    break
                            else:
                                continue
                            break
            else:
                raise ValueError(f"Unsupported GluingConstraint.kind: {gc.kind!r}")

    status = "CONTRADICTION" if witnesses else "GLUED"
    return status, tuple(witnesses)


def _apply_coarsening(
    coarsen: CoarsenSpec,
    worlds: Sequence[Situation],
) -> tuple[list[Situation], InfoLossChannel]:
    """Apply explicit quotient projection and evaluate ``P1`` ``FiberSplit`` witnesses."""
    projected_worlds: list[Situation] = []
    buckets: dict[str, tuple[Any, list[Situation]]] = {}
    for w in worlds:
        proj = coarsen.project(w)
        if proj is not None and w.get_view(coarsen.observer_id, coarsen.view_key) != proj:
            w_proj = w.with_view(coarsen.observer_id, coarsen.view_key, proj)
        else:
            w_proj = w
        projected_worlds.append(w_proj)
        bucket_key = canonical_sha256({"view": _to_json_value(proj, canonical_hash_mode=True)})
        if bucket_key not in buckets:
            buckets[bucket_key] = (proj, [])
        buckets[bucket_key][1].append(w_proj)

    merges: list[QuotientMerge] = []
    witnesses: list[BlindnessWitness] = []
    for _bkey in sorted(buckets.keys()):
        shared_view, group = buckets[_bkey]
        if len(group) < 2:
            continue
        sorted_group = sorted(group, key=lambda s: s.world_id)
        merges.append(
            QuotientMerge(
                observer_id=coarsen.observer_id,
                view_key=coarsen.view_key,
                shared_view=shared_view,
                merged_world_ids=tuple(s.world_id for s in sorted_group),
            )
        )
        # Check every unread predicate across pairs in this merged quotient fiber.
        for pred in coarsen.unread_predicates:
            truths = [(s, pred.holds(s)) for s in sorted_group]
            positives = [s for s, ok in truths if ok]
            negatives = [s for s, ok in truths if not ok]
            if positives and negatives:
                for pos_s in positives:
                    for neg_s in negatives:
                        witnesses.append(
                            BlindnessWitness(
                                w1_id=pos_s.world_id,
                                w2_id=neg_s.world_id,
                                shared_view=shared_view,
                                split_predicate=pred.pred_id,
                                observer_id=coarsen.observer_id,
                            )
                        )
    return projected_worlds, InfoLossChannel(
        quotient_merges=tuple(merges),
        blindness_witnesses=tuple(witnesses),
    )


# ---------------------------------------------------------------------------
# MicroscopeEngine
# ---------------------------------------------------------------------------


class MicroscopeEngine:
    """Deterministic compositional trace engine for ``SITOP1`` Thought Microscope."""

    def run(
        self,
        initial_space: SituationSpace,
        operators: Sequence[OperatorSpec],
        *,
        script: str = "zh",
    ) -> TraceResult:
        """Compose ``operators`` over ``initial_space`` and emit an exact 6-channel trace."""
        if script not in _VALID_SCRIPT_SET:
            raise ValueError(f"Invalid script {script!r}; expected one of {VALID_SCRIPTS!r}")

        cur_space = initial_space
        steps: list[StepDelta] = []
        all_retroactive: list[BackwardDisambiguation] = []

        for step_idx, op in enumerate(operators):
            validate_operator_firewall(op)
            if (op.stratum is Stratum.U and any(s is not Stratum.U for s in cur_space.taint_strata)) or (
                op.stratum is not Stratum.U and Stratum.U in cur_space.taint_strata
            ):
                raise Firewall2Error(
                    f"Isolated reading stratum U cannot compose with non-U strata at step {step_idx} ({op.op_id!r})"
                )

            worlds_before_list = cur_space.world_list()
            worlds_before_count = len(worlds_before_list)
            total_weight_before = cur_space.total_weight

            # 1. Preconditions & pruning
            satisfied_ids: list[str] = []
            violated_ids: list[str] = []
            suspended_list: list[Obligation] = []
            surviving: list[Situation] = []
            pruned_ids: list[str] = []

            for w in worlds_before_list:
                keep_world = True
                if op.filter_fn is not None and not op.filter_fn(w):
                    keep_world = False
                if keep_world:
                    for pre in op.preconditions:
                        if pre.mode != "prune":
                            continue
                        if pre.kind == "branch_tag":
                            has_tag = str(pre.expected) in cur_space.branch_tags.get(w.world_id, ())
                            ok = has_tag if pre.op != "!=" else (not has_tag)
                        else:
                            _, ok = pre.evaluate(w)
                        if not ok:
                            keep_world = False
                            break
                if not keep_world:
                    pruned_ids.append(w.world_id)
                    continue

                new_obligations = list(w.obligations)
                for pre in op.preconditions:
                    if pre.mode == "prune":
                        continue
                    if pre.kind == "branch_tag":
                        has_tag = str(pre.expected) in cur_space.branch_tags.get(w.world_id, ())
                        ok = has_tag if pre.op != "!=" else (not has_tag)
                        present = has_tag
                    else:
                        present, ok = pre.evaluate(w)
                    if pre.mode == "suspend":
                        if ok:
                            if pre.cond_id not in satisfied_ids:
                                satisfied_ids.append(pre.cond_id)
                        else:
                            obl = Obligation(
                                obligation_id=f"{pre.cond_id}@{w.world_id}#step{step_idx}",
                                precondition=pre.cond_id,
                                source_op=op.op_id,
                                step_index=step_idx,
                                target=w.world_id,
                                detail=pre.detail or ("missing" if not present else "unmet"),
                            )
                            suspended_list.append(obl)
                            new_obligations.append(obl)
                    else:  # "require"
                        if ok:
                            if pre.cond_id not in satisfied_ids:
                                satisfied_ids.append(pre.cond_id)
                        else:
                            if pre.cond_id not in violated_ids:
                                violated_ids.append(pre.cond_id)
                if len(new_obligations) != len(w.obligations):
                    w = replace(w, obligations=tuple(new_obligations))
                surviving.append(w)

            for pre in op.preconditions:
                if pre.mode == "prune":
                    if surviving:
                        if pre.cond_id not in satisfied_ids:
                            satisfied_ids.append(pre.cond_id)
                    elif pre.cond_id not in violated_ids:
                        violated_ids.append(pre.cond_id)

            pruned_set = set(pruned_ids)
            surviving_before_ids = set(cur_space.worlds.keys())
            surviving_after_prune_ids = {w.world_id for w in surviving}

            # 2. Backward constraint propagation on unresolved polymorphisms
            step_back_disambigs: list[BackwardDisambiguation] = []
            updated_polys: list[PendingPolymorphism] = []
            for poly in cur_space.pending_polymorphisms:
                if poly.resolved:
                    updated_polys.append(poly)
                    continue
                before_branches = {
                    b for b, wids in poly.world_ids_by_branch.items() if any(wid in surviving_before_ids for wid in wids)
                }
                after_branches = {
                    b for b, wids in poly.world_ids_by_branch.items() if any(wid in surviving_after_prune_ids for wid in wids)
                }
                if after_branches < before_branches:
                    eliminated = tuple(sorted(before_branches - after_branches))
                    surviving_b = tuple(sorted(after_branches))
                    collapsed_wids = tuple(
                        sorted(
                            wid
                            for b in eliminated
                            for wid in poly.world_ids_by_branch[b]
                            if wid in pruned_set
                        )
                    )
                    bd = BackwardDisambiguation(
                        poly_id=poly.poly_id,
                        origin_step_index=poly.origin_step_index,
                        origin_op_id=poly.origin_op_id,
                        resolved_at_step_index=step_idx,
                        resolved_by_op_id=op.op_id,
                        eliminated_branches=eliminated,
                        surviving_branches=surviving_b,
                        collapsed_world_ids=collapsed_wids,
                        collapsed_to_unique=(len(surviving_b) == 1),
                    )
                    step_back_disambigs.append(bd)
                    all_retroactive.append(bd)
                    updated_map = {
                        b: tuple(wid for wid in wids if wid in surviving_after_prune_ids)
                        for b, wids in poly.world_ids_by_branch.items()
                        if b in after_branches
                    }
                    updated_polys.append(
                        replace(
                            poly,
                            world_ids_by_branch=updated_map,
                            resolved=(len(surviving_b) <= 1),
                            resolved_by_step_index=step_idx if len(surviving_b) <= 1 else None,
                            resolved_by_op_id=op.op_id if len(surviving_b) <= 1 else None,
                            surviving_branches=surviving_b,
                        )
                    )
                else:
                    updated_polys.append(poly)

            # 3. Forward state effects, branch expansions, and diffs
            cur_weights: dict[str, Fraction] = {}
            cur_branch_tags: dict[str, tuple[str, ...]] = {}
            for w in surviving:
                cur_weights[w.world_id] = cur_space.weights[w.world_id]
                cur_branch_tags[w.world_id] = cur_space.branch_tags.get(w.world_id, ())

            if surviving and len(op.branch_expansions) > 1:
                total_wf = Fraction(0, 1)
                for be in op.branch_expansions:
                    total_wf += _to_fraction(be.weight_factor, "weight_factor")
                expanded_worlds: list[Situation] = []
                expanded_weights: dict[str, Fraction] = {}
                expanded_tags: dict[str, tuple[str, ...]] = {}
                branch_to_wids: dict[str, list[str]] = {be.branch_id: [] for be in op.branch_expansions}
                parent_to_children: dict[str, list[str]] = {}

                for w in surviving:
                    parent_w = cur_weights[w.world_id]
                    parent_tags = cur_branch_tags[w.world_id]
                    children_ids: list[str] = []
                    for be in op.branch_expansions:
                        child_id = f"{w.world_id}::{be.branch_id}"
                        child = _apply_branch_overlay(w, child_id, be, op.stratum)
                        expanded_worlds.append(child)
                        expanded_weights[child_id] = parent_w * (
                            _to_fraction(be.weight_factor, "weight_factor") / total_wf
                        )
                        expanded_tags[child_id] = _freeze_ordered_str_tuple((*parent_tags, be.branch_id))
                        branch_to_wids[be.branch_id].append(child_id)
                        children_ids.append(child_id)
                    parent_to_children[w.world_id] = children_ids

                # Propagate parent->child lineage into existing unresolved polymorphisms.
                relinked_polys: list[PendingPolymorphism] = []
                for poly in updated_polys:
                    if poly.resolved:
                        relinked_polys.append(poly)
                        continue
                    new_map: dict[str, tuple[str, ...]] = {}
                    for b, wids in poly.world_ids_by_branch.items():
                        mapped: list[str] = []
                        for wid in wids:
                            if wid in parent_to_children:
                                mapped.extend(parent_to_children[wid])
                            elif wid in expanded_weights:
                                mapped.append(wid)
                        new_map[b] = tuple(mapped)
                    relinked_polys.append(replace(poly, world_ids_by_branch=new_map))

                poly_token = next((be.token for be in op.branch_expansions if be.token), "")
                relinked_polys.append(
                    PendingPolymorphism(
                        poly_id=f"poly@{step_idx}:{op.op_id}",
                        origin_step_index=step_idx,
                        origin_op_id=op.op_id,
                        token=poly_token,
                        branch_tags=tuple(be.branch_id for be in op.branch_expansions),
                        world_ids_by_branch={b: tuple(wids) for b, wids in branch_to_wids.items()},
                    )
                )
                surviving = expanded_worlds
                cur_weights = expanded_weights
                cur_branch_tags = expanded_tags
                updated_polys = relinked_polys
            elif surviving and len(op.branch_expansions) == 1:
                be = op.branch_expansions[0]
                surviving = [_apply_branch_overlay(w, w.world_id, be, op.stratum) for w in surviving]

            # Apply operator effects and custom transition_fn
            after_worlds: list[Situation] = []
            created_cuts: list[BoundaryCut] = []
            split_cuts: list[BoundaryCut] = []
            merged_cuts: list[BoundaryCut] = []
            shifted_cuts: list[BoundaryCut] = []
            resource_deltas: list[ResourceDelta] = []
            edge_deltas: list[EdgeDelta] = []
            commitment_deltas: list[CommitmentDelta] = []

            for w_before in surviving:
                explicit_cuts: list[BoundaryCut] = []
                touched_res: set[str] = set()
                w_cur = w_before
                for eff in op.effects:
                    w_cur = _apply_effect(
                        w_cur,
                        eff,
                        op_stratum=op.stratum,
                        explicit_cuts=explicit_cuts,
                        touched_resources=touched_res,
                    )
                if op.transition_fn is not None:
                    res = op.transition_fn(w_cur)
                    if isinstance(res, Situation):
                        _validate_transition_post_state(w_cur, res, op)
                        w_cur = res
                    else:
                        seq = list(res)
                        if not seq:
                            cur_weights.pop(w_before.world_id, None)
                            cur_branch_tags.pop(w_before.world_id, None)
                            continue
                        for sub in seq:
                            _validate_transition_post_state(w_cur, sub, op)
                        w_cur = seq[0]

                if op.touched_dimensions:
                    w_cur = replace(w_cur, open_dimensions=w_cur.open_dimensions - op.touched_dimensions)

                c_list, sp_list, m_list, sh_list = _diff_boundaries(
                    w_before.boundaries, w_cur.boundaries, explicit_cuts
                )
                created_cuts.extend(c_list)
                split_cuts.extend(sp_list)
                merged_cuts.extend(m_list)
                shifted_cuts.extend(sh_list)
                resource_deltas.extend(_diff_resources(w_before, w_cur, touched_res))
                ed = _diff_edges(w_before, w_cur)
                if ed is not None:
                    edge_deltas.append(ed)
                cd = _diff_commitments(w_before, w_cur)
                if cd is not None:
                    commitment_deltas.append(cd)
                after_worlds.append(w_cur)

            # 4. Coarsening / quotient projection & P1 FiberSplit blindness witnesses
            if op.coarsen_spec is not None and after_worlds:
                after_worlds, info_loss = _apply_coarsening(op.coarsen_spec, after_worlds)
            else:
                info_loss = InfoLossChannel()

            # 5. P3 Gluing checks
            p3_status, p3_witnesses = _evaluate_p3_gluing(op.gluing_constraints, after_worlds)

            # 6. Normalize surviving weights if original ensemble summed to 1 and mass > 0
            surviving_sum = Fraction(0, 1)
            for w in after_worlds:
                surviving_sum += cur_weights[w.world_id]
            if surviving_sum > Fraction(0, 1) and total_weight_before == Fraction(1, 1):
                norm_weights = {w.world_id: cur_weights[w.world_id] / surviving_sum for w in after_worlds}
            else:
                norm_weights = {w.world_id: cur_weights[w.world_id] for w in after_worlds}

            # 7. Open residual dimensions
            open_dims_acc: set[str] = set(cur_space.open_loci) - set(op.touched_dimensions)
            for w in after_worlds:
                open_dims_acc |= set(w.open_dimensions)
            untouched_dims = tuple(sorted(open_dims_acc))

            worlds_after_count = len(after_worlds)
            narrowing = (
                Fraction(worlds_after_count, worlds_before_count)
                if worlds_before_count > 0
                else Fraction(0, 1)
            )

            step_delta = StepDelta(
                step_index=step_idx,
                op_id=op.op_id,
                skin_label=op.skin_for(script),
                cluster=op.cluster,
                stratum=op.stratum,
                lean_anchors=op.lean_anchors,
                preconditions=PreconditionChannel(
                    satisfied=tuple(satisfied_ids),
                    suspended_obligations=tuple(suspended_list),
                    violated=tuple(violated_ids),
                ),
                info_gain=InfoGainChannel(
                    worlds_before=worlds_before_count,
                    worlds_after=worlds_after_count,
                    pruned_world_ids=tuple(sorted(pruned_ids)),
                    narrowing_ratio=narrowing,
                    backward_disambiguations=tuple(step_back_disambigs),
                ),
                info_loss=info_loss,
                boundary_cuts=BoundaryCutsChannel(
                    created=tuple(created_cuts),
                    split=tuple(split_cuts),
                    merged=tuple(merged_cuts),
                    shifted=tuple(shifted_cuts),
                ),
                dynamics_changes=DynamicsChangesChannel(
                    resource_deltas=tuple(resource_deltas),
                    edge_deltas=tuple(edge_deltas),
                    commitment_deltas=tuple(commitment_deltas),
                    p3_gluing_status=p3_status,
                    p3_contradiction_witnesses=p3_witnesses,
                ),
                open_residual=OpenResidualChannel(
                    untouched_dimensions=untouched_dims,
                    unmapped_tokens=op.unmapped_tokens,
                    idiom_delta=op.idiom_delta,
                ),
            )
            steps.append(step_delta)

            cur_space = SituationSpace(
                worlds=after_worlds,
                weights=norm_weights,
                branch_tags={w.world_id: cur_branch_tags[w.world_id] for w in after_worlds},
                open_loci=untouched_dims,
                taint_strata=cur_space.taint_strata | {op.stratum},
                pending_polymorphisms=tuple(updated_polys),
            )

        return TraceResult(
            script=script,
            initial_space=initial_space,
            final_space=cur_space,
            steps=tuple(steps),
            retroactive_resolutions=tuple(all_retroactive),
        )

    def check_script_isomorphism(
        self,
        initial_space: SituationSpace,
        operators_a: Sequence[OperatorSpec],
        operators_b: Sequence[OperatorSpec] | None = None,
        *,
        script_a: str = "zh",
        script_b: str = "en",
        verify_sym: bool = True,
    ) -> IsomorphismReport:
        """Prove identical canonical step deltas & SHA-256 across ``zh``, ``en``, and ``sym``."""
        ops_b = operators_a if operators_b is None else operators_b
        trace_a = self.run(initial_space, operators_a, script=script_a)
        trace_b = self.run(initial_space, ops_b, script=script_b)

        mismatches: list[str] = []
        if len(trace_a.steps) != len(trace_b.steps):
            mismatches.append(f"step count mismatch: {len(trace_a.steps)} vs {len(trace_b.steps)}")

        pairs: list[tuple[str, str]] = []
        for sa, sb in zip(trace_a.steps, trace_b.steps):
            pairs.append((sa.canonical_sha256, sb.canonical_sha256))
            if sa.canonical_sha256 != sb.canonical_sha256:
                mismatches.append(
                    f"step {sa.step_index} ({sa.op_id} vs {sb.op_id}) canonical_sha256 mismatch: "
                    f"{sa.canonical_sha256} != {sb.canonical_sha256}"
                )

        if trace_a.canonical_sha256 != trace_b.canonical_sha256:
            mismatches.append(
                f"trace canonical_sha256 mismatch: {trace_a.canonical_sha256} != {trace_b.canonical_sha256}"
            )

        all_scripts: dict[str, str] = {
            script_a: trace_a.canonical_sha256,
            script_b: trace_b.canonical_sha256,
        }
        if verify_sym:
            trace_sym = self.run(initial_space, operators_a, script="sym")
            all_scripts["sym"] = trace_sym.canonical_sha256
            if trace_sym.canonical_sha256 != trace_a.canonical_sha256:
                mismatches.append(
                    f"sym trace canonical_sha256 mismatch: {trace_sym.canonical_sha256} != {trace_a.canonical_sha256}"
                )

        return IsomorphismReport(
            isomorphic=(len(mismatches) == 0),
            script_a=script_a,
            script_b=script_b,
            sha256_a=trace_a.canonical_sha256,
            sha256_b=trace_b.canonical_sha256,
            step_count_a=len(trace_a.steps),
            step_count_b=len(trace_b.steps),
            step_sha256_pairs=tuple(pairs),
            mismatches=tuple(mismatches),
            all_scripts_sha256=all_scripts,
        )


def _apply_branch_overlay(
    parent: Situation,
    new_world_id: str,
    branch: BranchExpansion,
    op_stratum: Stratum,
) -> Situation:
    """Apply ``BranchExpansion`` structural overlays and effects onto ``parent``."""
    cur = replace(parent, world_id=new_world_id)
    for ent, kv_map in branch.extra_attrs.items():
        for k, v in kv_map.items():
            cur = cur.with_attr(ent, k, v)
    if branch.extra_edges:
        cur = replace(cur, edges=cur.edges | branch.extra_edges)
    for obs, kv_map in branch.extra_views.items():
        for k, v in kv_map.items():
            cur = cur.with_view(obs, k, v)
    if branch.extra_resources:
        res = dict(cur.resources)
        res.update(branch.extra_resources)
        cur = replace(cur, resources=res)
    if branch.extra_commitments:
        comm = dict(cur.commitments)
        comm.update(branch.extra_commitments)
        cur = replace(cur, commitments=comm)
    dummy_cuts: list[BoundaryCut] = []
    dummy_res: set[str] = set()
    for eff in branch.effects:
        cur = _apply_effect(
            cur,
            eff,
            op_stratum=op_stratum,
            explicit_cuts=dummy_cuts,
            touched_resources=dummy_res,
        )
    return cur
