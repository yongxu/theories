"""Unified ObservableObject (`界体`) & StepLedger (`行迹`) Lineage Tracer (`daoli-trace-v1`).

Pure Python 3.11+ standard library (`-B -O -W error` safe: ZERO bare ``assert``
statements, ZERO ``float`` literals or runtime ``float`` instances; exact
``int`` and ``fractions.Fraction`` / ``"p/q"`` rational serialization).

Unifies across all Path B+ runtime layers under Seeing the Way (``见道``):
- ``daoli.semantic_compiler.situation`` (``UnfoldingState``, ``Locus``,
  ``Coupling``, ``SupportFlow``, ``apply_verb_unfolding``)
- ``daoli.observational_fidelity`` (``FinDist``, ``mass_outside``,
  ``check_fiber_viability_split``)
- ``daoli.oplax_history`` (``SpanFunctor``, ``RelSpan``, ``ChiInv``,
  ``BijCert``, ``GuardedInterchangeError``, ``analyze_chi``, ``eval_guarded_proof``)
- ``daoli-wasm/bridge/online_monitor.py`` (``OnlineTrajectoryMonitor`` via
  dependency injection or bounded ``importlib.util.spec_from_file_location``
  without global ``sys.path`` mutation; note ``OnlineTrajectoryMonitor`` requires
  ``daoli_core_wasm.wasm`` built via
  ``cargo build --manifest-path daoli-wasm/Cargo.toml --release --target wasm32-unknown-unknown -p daoli-core-wasm``)
- Natural Chinese ``语`` (``Op 15`` Fiber-Chart via ``daoli_cgg_wasm.wasm``;
  fails explicitly if ``daoli_cgg_wasm.wasm`` is unavailable, with zero Python
  parser fallback).
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import sys
from types import ModuleType
from typing import Any, Callable, Mapping, Sequence

from . import alignment_bus as bus
from . import observational_fidelity as fidelity
from . import oplax_history as oplax
from . import wasm_client
from .semantic_compiler.algebra import (
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    check_fw1_promotion,
    polarity_check_fw2,
)
from .semantic_compiler.bridge_cgg import (
    STATUS_WASM_UNAVAILABLE,
    verify_verb_transition_via_cgg_wasm,
)
from .semantic_compiler.lexicon import LexEntry
from .semantic_compiler.parser import (
    _describe_structure,
    _hydrate_sem_expr,
    _normalize_diag_code,
    _serialize_lex_entry,
    render_natural_zh,
)
from .semantic_compiler.situation import (
    Coupling,
    Locus,
    SituationBinding,
    StateRule,
    SupportFlow,
    TransitionStep,
    UnfoldingState,
    apply_graph_ops_unfolding,
    apply_verb_unfolding,
)
from .semantic_compiler.verb_schemas import VerbRegistry, get_verb_schema

OPEN_BOUNDARY_MARKER: str = bus.OPEN_BOUNDARY_MARKER
_STRATUM_RANK: dict[str, int] = {"S1": 1, "S2": 2, "S3": 3}
_BRIDGE_NS: str = "_daoli_wasm_bridge_internal"


class WasmUnavailableError(FileNotFoundError):
    """Raised when required WASM engine (e.g. ``daoli_cgg_wasm.wasm``) is absent."""

    status: str = STATUS_WASM_UNAVAILABLE
    ok: bool = False


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _reject_float_value(val: Any, context: str = "value") -> Any:
    return bus.sanitize_no_floats(val, context)


def _format_rat(val: Any, context: str = "value") -> str:
    if isinstance(val, Mapping) and val.get("tag") == "Rat":
        _reject_float_value(val, context)
        if set(val.keys()) != {"tag", "num", "den"}:
            raise ValueError(f"{context} malformed Rat object: {val!r}")
        num = val.get("num")
        den = val.get("den")
        if isinstance(num, bool) or isinstance(den, bool) or num is None or den is None:
            raise ValueError(f"{context} Rat object cannot use bool/None: {val!r}")
        try:
            frac = Fraction(int(num), int(den))
        except (TypeError, ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{context} invalid Rat object {val!r}: {exc}") from exc
        return f"{frac.numerator}/{frac.denominator}"
    return bus.format_exact_rational(val, context=context)


def _load_module_under_ns(full_name: str, file_path: Path) -> ModuleType:
    if full_name in sys.modules:
        return sys.modules[full_name]
    spec = importlib.util.spec_from_file_location(full_name, file_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not create module spec for {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[full_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(full_name, None)
        raise
    return mod


def load_online_monitor_class(*, repo_root: Path | None = None) -> type[Any]:
    """Load ``OnlineTrajectoryMonitor`` from ``daoli-wasm/bridge/`` without mutating ``sys.path``.

    Requires ``daoli_core_wasm.wasm`` (built via
    ``cargo build --manifest-path daoli-wasm/Cargo.toml --release --target wasm32-unknown-unknown -p daoli-core-wasm``)
    when ``.observe(...)`` invokes ``daoli-core`` WASM.
    """
    root = Path(repo_root) if repo_root is not None else _default_repo_root()
    bridge_dir = root / "daoli-wasm" / "bridge"
    required_files = (
        bridge_dir / "wasm_backend.py",
        bridge_dir / "frontdoor.py",
        bridge_dir / "online_monitor.py",
    )
    for fpath in required_files:
        if not fpath.is_file():
            raise FileNotFoundError(f"Bridge module missing at {fpath}")

    old_dont_write = sys.dont_write_bytecode
    orig_sys_path = list(sys.path)
    sys.dont_write_bytecode = True
    try:
        if _BRIDGE_NS not in sys.modules:
            pkg = ModuleType(_BRIDGE_NS)
            pkg.__path__ = [str(bridge_dir)]  # type: ignore[attr-defined]
            pkg.__package__ = _BRIDGE_NS
            sys.modules[_BRIDGE_NS] = pkg
        _load_module_under_ns(f"{_BRIDGE_NS}.wasm_backend", bridge_dir / "wasm_backend.py")
        _load_module_under_ns(f"{_BRIDGE_NS}.frontdoor", bridge_dir / "frontdoor.py")
        om_mod = _load_module_under_ns(f"{_BRIDGE_NS}.online_monitor", bridge_dir / "online_monitor.py")
    finally:
        sys.dont_write_bytecode = old_dont_write
        sys.path[:] = orig_sys_path

    cls = getattr(om_mod, "OnlineTrajectoryMonitor", None)
    if cls is None:
        raise ImportError(f"OnlineTrajectoryMonitor not found in {bridge_dir / 'online_monitor.py'}")
    return cls


def load_online_monitor(
    *,
    ville_streams: Sequence[Mapping[str, Any]] | None = None,
    fb4_config: Mapping[str, Any] | None = None,
    prc3_case_template: Mapping[str, Any] | None = None,
    repo_root: Path | None = None,
) -> Any:
    """Instantiate ``OnlineTrajectoryMonitor`` cleanly without mutating global ``sys.path``."""
    cls = load_online_monitor_class(repo_root=repo_root)
    return cls(
        ville_streams=ville_streams,
        fb4_config=fb4_config,
        prc3_case_template=prc3_case_template,
    )


@dataclass(frozen=True, slots=True)
class ObservationSpec:
    """Single declared observation channel in an ``ObservableObject`` observation family."""

    obs_id: str
    observer_locus: str
    observed_locus: str
    projected_keys: tuple[str, ...] = ()
    quotient_map_id: str = "pi_default"
    stratum: str = "S1"
    lean_anchors: tuple[str, ...] = ()
    unmapped_yet: bool = False
    proj_fn: Callable[[Any], Any] | Mapping[Any, Any] | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.obs_id, str) or not self.obs_id.strip():
            raise ValueError("ObservationSpec.obs_id must be a non-empty string")
        if not isinstance(self.observer_locus, str) or not self.observer_locus.strip():
            raise ValueError("ObservationSpec.observer_locus must be a non-empty string")
        if not isinstance(self.observed_locus, str) or not self.observed_locus.strip():
            raise ValueError("ObservationSpec.observed_locus must be a non-empty string")
        if self.stratum not in bus.VALID_STRATA:
            raise ValueError(f"ObservationSpec.stratum invalid: {self.stratum!r}")
        anchors = tuple(str(a) for a in self.lean_anchors)
        if self.stratum in ("S3", "U") and anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {self.stratum} observation {self.obs_id!r} cannot declare lean_anchors",
            )
        object.__setattr__(self, "projected_keys", tuple(str(k) for k in self.projected_keys))
        object.__setattr__(self, "lean_anchors", anchors)
        object.__setattr__(self, "unmapped_yet", bool(self.unmapped_yet))

    def to_dict(self) -> dict[str, Any]:
        return {
            "obs_id": self.obs_id,
            "observer_locus": self.observer_locus,
            "observed_locus": self.observed_locus,
            "projected_keys": list(self.projected_keys),
            "quotient_map_id": self.quotient_map_id,
            "stratum": self.stratum,
            "lean_anchors": list(self.lean_anchors),
        }


@dataclass(frozen=True, slots=True)
class SupportChannelSpec:
    """Exact rational support-flow reservoir specification on an ``ObservableObject``."""

    source_locus: str
    sink_locus: str
    channel: str
    capacity: Fraction
    initial_reserve: Fraction
    floor: Fraction

    def __post_init__(self) -> None:
        if not isinstance(self.source_locus, str) or not self.source_locus.strip():
            raise ValueError("SupportChannelSpec.source_locus must be non-empty")
        if not isinstance(self.sink_locus, str) or not self.sink_locus.strip():
            raise ValueError("SupportChannelSpec.sink_locus must be non-empty")
        if not isinstance(self.channel, str) or not self.channel.strip():
            raise ValueError("SupportChannelSpec.channel must be non-empty")
        object.__setattr__(
            self,
            "capacity",
            bus.to_exact_fraction(self.capacity, "SupportChannelSpec.capacity"),
        )
        object.__setattr__(
            self,
            "initial_reserve",
            bus.to_exact_fraction(self.initial_reserve, "SupportChannelSpec.initial_reserve"),
        )
        object.__setattr__(
            self,
            "floor",
            bus.to_exact_fraction(self.floor, "SupportChannelSpec.floor"),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "source_locus": self.source_locus,
            "sink_locus": self.sink_locus,
            "channel": self.channel,
            "capacity": _format_rat(self.capacity, "SupportChannelSpec.capacity"),
            "initial_reserve": _format_rat(self.initial_reserve, "SupportChannelSpec.initial_reserve"),
            "floor": _format_rat(self.floor, "SupportChannelSpec.floor"),
        }


@dataclass(frozen=True, slots=True)
class VarTaintSpec:
    """Per-variable epistemic & normative taint specification."""

    stratum: str = "S1"
    offers: tuple[str, ...] = ()
    eff_vars: tuple[str, ...] = ()
    unmapped_yet: bool = False
    lean_anchors: tuple[str, ...] = ()
    source_span: str | None = None

    def __post_init__(self) -> None:
        if self.stratum not in bus.VALID_STRATA:
            raise ValueError(f"VarTaintSpec.stratum invalid: {self.stratum!r}")
        offers = tuple(str(o) for o in self.offers)
        eff_vars = tuple(str(v) for v in self.eff_vars)
        anchors = tuple(str(a) for a in self.lean_anchors)
        if (self.stratum in ("S3", "U") or offers) and anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {self.stratum} variable taint (offers={offers!r}) cannot declare lean_anchors",
            )
        if self.stratum == "S1" and offers:
            raise FirewallError(
                "E-FW2-TAINT-DROP",
                f"Stratum S1 variable taint cannot carry normative offers {offers!r}",
            )
        object.__setattr__(self, "offers", offers)
        object.__setattr__(self, "eff_vars", eff_vars)
        object.__setattr__(self, "lean_anchors", anchors)
        object.__setattr__(self, "unmapped_yet", bool(self.unmapped_yet))

    def to_dict(self) -> dict[str, Any]:
        return {
            "stratum": self.stratum,
            "offers": list(self.offers),
            "eff_vars": list(self.eff_vars),
            "unmapped_yet": self.unmapped_yet,
            "lean_anchors": list(self.lean_anchors),
            "source_span": self.source_span,
        }


@dataclass(frozen=True)
class ObservableObject:
    """Bounded ``ObservableObject`` (``界体``) unifying state, observation family, and boundaries."""

    object_id: str
    domain: str
    state: UnfoldingState
    stratum: str = "S1"
    observation_family: tuple[ObservationSpec, ...] = ()
    support_channels: tuple[SupportChannelSpec, ...] = ()
    var_taints: Mapping[str, VarTaintSpec] | tuple[tuple[str, VarTaintSpec], ...] = ()
    loci_strata: Mapping[str, str] | tuple[tuple[str, str], ...] = ()
    loci_unmapped: frozenset[str] = frozenset()
    loci_anchors: Mapping[str, tuple[str, ...]] | tuple[tuple[str, tuple[str, ...]], ...] = ()
    open_boundary_marker: str = OPEN_BOUNDARY_MARKER
    unmapped_slots: tuple[str, ...] = ()
    normative_offers: tuple[dict[str, Any], ...] = ()
    isolated_readings: tuple[dict[str, Any], ...] = ()
    lean_anchors: tuple[str, ...] = ()
    guard_fn: Callable[[Any], bool] | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.object_id, str) or not self.object_id.strip():
            raise ValueError("ObservableObject.object_id must be a non-empty string")
        if not isinstance(self.domain, str) or not self.domain.strip():
            raise ValueError("ObservableObject.domain must be a non-empty string")
        if not isinstance(self.state, UnfoldingState):
            raise TypeError("ObservableObject.state must be an UnfoldingState")
        if self.stratum not in bus.VALID_STRATA:
            raise ValueError(f"ObservableObject.stratum invalid: {self.stratum!r}")

        obs_fam = tuple(self.observation_family)
        sup_chs = tuple(self.support_channels)
        anchors = tuple(str(a) for a in self.lean_anchors)
        if self.stratum in ("S3", "U") and anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {self.stratum} ObservableObject {self.object_id!r} cannot declare lean_anchors",
            )

        vt_dict: dict[str, VarTaintSpec] = {}
        vt_items = self.var_taints.items() if isinstance(self.var_taints, Mapping) else self.var_taints
        for k, v in vt_items:
            spec = v if isinstance(v, VarTaintSpec) else VarTaintSpec(**dict(v))
            vt_dict[str(k)] = spec

        ls_dict = dict(self.loci_strata.items() if isinstance(self.loci_strata, Mapping) else self.loci_strata)
        la_dict = {
            str(k): tuple(str(a) for a in v)
            for k, v in (
                self.loci_anchors.items()
                if isinstance(self.loci_anchors, Mapping)
                else self.loci_anchors
            )
        }
        for lid, st_val in ls_dict.items():
            if st_val not in bus.VALID_STRATA:
                raise ValueError(f"ObservableObject locus {lid!r} stratum invalid: {st_val!r}")
            if st_val in ("S3", "U") and la_dict.get(lid):
                raise FirewallError(
                    "E-FW2-SMUGGLE",
                    f"Stratum {st_val} locus {lid!r} cannot declare lean_anchors",
                )

        norm_offers: list[dict[str, Any]] = []
        for idx, off in enumerate(self.normative_offers):
            off_d = _reject_float_value(dict(off), f"normative_offers[{idx}]")
            off_st = str(off_d.get("stratum", "S3"))
            if off_st != "S3":
                raise FirewallError(
                    "E-FW2-SMUGGLE",
                    f"normative_offers[{idx}].stratum must be 'S3', got {off_st!r}",
                )
            if off_d.get("lean_anchors"):
                raise FirewallError(
                    "E-FW2-SMUGGLE",
                    f"normative_offers[{idx}] cannot declare lean_anchors",
                )
            norm_offers.append({
                "offer_id": str(off_d["offer_id"]),
                "stratum": "S3",
                "text": str(off_d.get("text", "")),
                "lean_anchors": [],
            })

        norm_readings: list[dict[str, Any]] = []
        for idx, rd in enumerate(self.isolated_readings):
            rd_d = _reject_float_value(dict(rd), f"isolated_readings[{idx}]")
            rd_st = str(rd_d.get("stratum", "U"))
            if rd_st != "U":
                raise FirewallError(
                    "E-READ-IMPORT",
                    f"isolated_readings[{idx}].stratum must be 'U', got {rd_st!r}",
                )
            if rd_d.get("lean_anchors"):
                raise FirewallError(
                    "E-FW2-SMUGGLE",
                    f"isolated_readings[{idx}] cannot declare lean_anchors",
                )
            norm_readings.append({
                "reading_id": str(rd_d["reading_id"]),
                "stratum": "U",
                "text": str(rd_d.get("text", "")),
                "lean_anchors": [],
            })

        object.__setattr__(self, "observation_family", obs_fam)
        object.__setattr__(self, "support_channels", sup_chs)
        object.__setattr__(self, "var_taints", tuple(sorted(vt_dict.items())))
        object.__setattr__(self, "loci_strata", tuple(sorted(ls_dict.items())))
        object.__setattr__(self, "loci_unmapped", frozenset(str(x) for x in self.loci_unmapped))
        object.__setattr__(self, "loci_anchors", tuple(sorted(la_dict.items())))
        object.__setattr__(self, "unmapped_slots", tuple(dict.fromkeys(str(x) for x in self.unmapped_slots)))
        object.__setattr__(self, "normative_offers", tuple(norm_offers))
        object.__setattr__(self, "isolated_readings", tuple(norm_readings))
        object.__setattr__(self, "lean_anchors", anchors)

    def var_taints_dict(self) -> dict[str, VarTaintSpec]:
        return dict(self.var_taints)

    def with_observation(self, new_obs: ObservationSpec) -> ObservableObject:
        """Return a new ``ObservableObject`` with ``new_obs`` added/updated in ``observation_family``."""
        updated = [o for o in self.observation_family if o.obs_id != new_obs.obs_id]
        updated.append(new_obs)
        return replace(self, observation_family=tuple(updated))

    def to_dict(self) -> dict[str, Any]:
        ls_map = dict(self.loci_strata)
        la_map = dict(self.loci_anchors)
        loci_list = []
        for lid, locus in self.state.loci:
            ep_st = ls_map.get(lid, "S1")
            anc = [] if ep_st in ("S3", "U") else list(la_map.get(lid, ()))
            loci_list.append({
                "locus_id": locus.locus_id,
                "kind": locus.kind,
                "attrs": {
                    str(k): _reject_float_value(v, f"locus[{lid}].attrs[{k}]")
                    for k, v in locus.attrs
                },
                "allowed_transitions": list(locus.allowed_transitions),
                "blocked_transitions": list(locus.blocked_transitions),
                "epistemic_stratum": ep_st,
                "unmapped_yet": lid in self.loci_unmapped,
                "lean_anchors": anc,
            })
        couplings_list = [
            {
                "observer": c.observer_locus,
                "observed": c.observed_locus,
                "fiber_map": [
                    [str(k), _reject_float_value(v, f"coupling.fiber_map[{k}]")]
                    for k, v in c.fiber_map
                ],
                "disturbance": [
                    [str(k), _reject_float_value(v, f"coupling.disturbance[{k}]")]
                    for k, v in c.disturbance
                ],
                "is_classical": c.is_classical,
            }
            for c in self.state.couplings
        ]
        return {
            "object_id": self.object_id,
            "domain": self.domain,
            "stratum": self.stratum,
            "loci": loci_list,
            "observation_family": [o.to_dict() for o in self.observation_family],
            "couplings": couplings_list,
            "support_channels": [ch.to_dict() for ch in self.support_channels],
            "open_boundary_marker": self.open_boundary_marker,
            "unmapped_slots": list(self.unmapped_slots),
            "normative_offers": [dict(o) for o in self.normative_offers],
            "isolated_readings": [dict(r) for r in self.isolated_readings],
        }


@dataclass(frozen=True)
class StepLedgerEntry:
    """Per-step five-dimension ``StepLedger`` (``行迹``) entry for ``s_t -> s_{t+1}``."""

    step_index: int
    from_state: str
    to_state: str
    verb: str
    overall_certification: str
    fiber: dict[str, Any]
    coupling: dict[str, Any]
    oplax_seam: dict[str, Any]
    support_flow: dict[str, Any]
    open_future: dict[str, Any]
    taint: dict[str, Any]
    boundary_and_monitor: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return _reject_float_value(
            {
                "step_index": self.step_index,
                "from_state": self.from_state,
                "to_state": self.to_state,
                "verb": self.verb,
                "overall_certification": self.overall_certification,
                "fiber": dict(self.fiber),
                "coupling": dict(self.coupling),
                "oplax_seam": dict(self.oplax_seam),
                "support_flow": dict(self.support_flow),
                "open_future": dict(self.open_future),
                "taint": dict(self.taint),
                "boundary_and_monitor": dict(self.boundary_and_monitor),
            },
            f"StepLedgerEntry[{self.step_index}]",
        )


@dataclass(frozen=True)
class StepLedgerEnvelope:
    """Top-level ``daoli-trace-v1`` trajectory envelope layered onto ``daoli-obs-v1``."""

    schema: str
    base_obs_schema: str
    trace_id: str
    source_mode: str
    overall_certification: str
    verdict: str
    stratum: str
    lean_anchors: list[str]
    observable_object: dict[str, Any]
    steps: list[dict[str, Any]]
    summary: dict[str, Any]
    obs_envelopes: list[dict[str, Any]]
    op14_multi_step_receipt: dict[str, Any] | None = None
    dcert_receipt: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        return _reject_float_value(
            {
                "schema": self.schema,
                "base_obs_schema": self.base_obs_schema,
                "trace_id": self.trace_id,
                "source_mode": self.source_mode,
                "overall_certification": self.overall_certification,
                "verdict": self.verdict,
                "stratum": self.stratum,
                "lean_anchors": list(self.lean_anchors),
                "observable_object": dict(self.observable_object),
                "steps": [dict(s) for s in self.steps],
                "summary": dict(self.summary),
                "obs_envelopes": [dict(e) for e in self.obs_envelopes],
                "op14_multi_step_receipt": (
                    dict(self.op14_multi_step_receipt)
                    if self.op14_multi_step_receipt is not None
                    else None
                ),
                "dcert_receipt": (
                    dict(self.dcert_receipt)
                    if self.dcert_receipt is not None
                    else None
                ),
            },
            "StepLedgerEnvelope",
        )

    def to_json_bytes(self, *, indent: int | None = None) -> bytes:
        return bus.trace_to_json_bytes(self, indent=indent)

    def format_text(self) -> str:
        return bus.format_trace_text(self)


def _check_two_state_blindness(
    world_states: Sequence[Mapping[str, Any]],
) -> dict[str, Any] | None:
    """Return concrete two-state ``界盲`` witness iff two states share image with opposite guard."""
    parsed: list[tuple[str, Any, bool]] = []
    for idx, ws in enumerate(world_states):
        sid = str(ws.get("id", ws.get("state_id", f"s_{idx}")))
        if "fiber" in ws:
            img = ws["fiber"]
        elif "observation" in ws:
            img = ws["observation"]
        else:
            img = ws.get("equal_image")
        guard = ws.get("guard", ws.get("viable"))
        if not isinstance(guard, bool):
            raise ValueError(f"world_states[{idx}] requires bool 'guard' or 'viable', got {guard!r}")
        img_norm = _reject_float_value(img, f"world_states[{idx}].fiber")
        img_key = json.dumps(img_norm, sort_keys=True, ensure_ascii=False, allow_nan=False)
        parsed.append((sid, (img_norm, img_key), guard))

    for i in range(len(parsed)):
        for j in range(i + 1, len(parsed)):
            sid_a, (img_a, key_a), g_a = parsed[i]
            sid_b, (_img_b, key_b), g_b = parsed[j]
            if key_a == key_b and g_a != g_b:
                eq_map = img_a if isinstance(img_a, Mapping) else {"fiber": img_a}
                return {
                    "state_a": sid_a,
                    "state_b": sid_b,
                    "equal_image": dict(eq_map),
                    "opposite_guard": [g_a, g_b],
                }
    return None


def _compute_uncoupled_invariance_ok(
    loci_ids: Sequence[str],
    mutated_loci: Sequence[str],
    observed_locus: str,
    coupled_loci: Sequence[str],
    causal_edges: Sequence[Sequence[str]],
    couplings: Sequence[Mapping[str, Any]],
) -> bool:
    """Exact mirror of ``daoli-cgg`` ``Op 14`` ``thm_uncoupled_invariance`` BFS reachability."""
    mut_set = set(mutated_loci)
    if observed_locus in mut_set or observed_locus in set(coupled_loci):
        return False

    adj: dict[str, set[str]] = {lid: set() for lid in loci_ids}
    for edge in causal_edges:
        if len(edge) == 2:
            adj.setdefault(str(edge[0]), set()).add(str(edge[1]))
    for cpl in couplings:
        if not cpl.get("is_classical", True):
            obs = str(cpl.get("observer", ""))
            tgt = str(cpl.get("observed", ""))
            adj.setdefault(obs, set()).add(tgt)
            adj.setdefault(tgt, set()).add(obs)

    visited: set[str] = set(coupled_loci)
    queue: list[str] = list(coupled_loci)
    for m in mut_set:
        for nxt in adj.get(m, ()):
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    while queue:
        cur = queue.pop(0)
        for nxt in adj.get(cur, ()):
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    return observed_locus not in visited


class ObjectTracer:
    """Stateful 5-dimension ``StepLedger`` (``行迹``) tracer over an ``ObservableObject``."""

    def __init__(
        self,
        observable_object: ObservableObject,
        *,
        binding: SituationBinding | None = None,
        rules: Sequence[StateRule] = (),
        registry: VerbRegistry | None = None,
        monitor: Any | None = None,
        span_functor: oplax.SpanFunctor | None = None,
        fidelity_dist: fidelity.FinDist | None = None,
        trace_id: str | None = None,
        source_mode: str = "object_tracer",
        normative_offer_active: bool = False,
    ) -> None:
        if source_mode not in bus.VALID_TRACE_SOURCE_MODES:
            raise ValueError(f"source_mode must be in {sorted(bus.VALID_TRACE_SOURCE_MODES)}, got {source_mode!r}")
        self.observable_object: ObservableObject = observable_object
        self.current_state: UnfoldingState = observable_object.state
        self.binding: SituationBinding | None = binding
        self.rules: tuple[StateRule, ...] = tuple(rules)
        self.registry: VerbRegistry | None = registry
        self.monitor: Any | None = monitor
        self.span_functor: oplax.SpanFunctor | None = span_functor
        self.fidelity_dist: fidelity.FinDist | None = fidelity_dist
        self.trace_id: str = trace_id or f"trace:{observable_object.object_id}"
        self.source_mode: str = source_mode
        self.normative_offer_active: bool = bool(normative_offer_active)

        if observable_object.support_channels:
            init_res = sum(
                (ch.initial_reserve for ch in observable_object.support_channels),
                Fraction(0, 1),
            )
            init_floor = sum(
                (ch.floor for ch in observable_object.support_channels),
                Fraction(0, 1),
            )
        else:
            raw_res = observable_object.state.get_attr("system", "reserve", Fraction(0, 1))
            raw_fl = observable_object.state.get_attr("system", "floor", Fraction(0, 1))
            init_res = bus.to_exact_fraction(raw_res, "initial_reserve")
            init_floor = bus.to_exact_fraction(raw_fl, "floor")

        self.reserve: Fraction = init_res
        self.floor: Fraction = init_floor
        self.steps: list[StepLedgerEntry] = []
        self.obs_envelopes: list[dict[str, Any]] = []
        self._var_taints: dict[str, dict[str, Any]] = {
            k: v.to_dict() for k, v in observable_object.var_taints_dict().items()
        }
        self._prev_var_strata: dict[str, str] = {
            k: v["stratum"] for k, v in self._var_taints.items()
        }
        self._prev_var_offers: dict[str, set[str]] = {
            k: set(v["offers"]) for k, v in self._var_taints.items()
        }
        self._has_unresolved_ker_collision: bool = False
        self._widening_events: int = 0
        self._last_claim_open_viability: bool = False

    def _merge_step_taints(
        self,
        incoming: Mapping[str, Mapping[str, Any] | VarTaintSpec] | None,
        *,
        step_stratum: str | None,
        step_lean_anchors: Sequence[str] | None,
        meta_quote_isolated: bool,
        unmapped_slots: Sequence[str],
    ) -> dict[str, Any]:
        merged = {k: dict(v) for k, v in self._var_taints.items()}
        if incoming:
            for k_raw, v_raw in incoming.items():
                vname = str(k_raw)
                if isinstance(v_raw, VarTaintSpec):
                    vdict = v_raw.to_dict()
                elif isinstance(v_raw, Mapping):
                    vd = _reject_float_value(dict(v_raw), f"var_taints[{vname!r}]")
                    vdict = VarTaintSpec(
                        stratum=str(vd.get("stratum", "S1")),
                        offers=tuple(vd.get("offers", ())),
                        eff_vars=tuple(vd.get("eff_vars", ())),
                        unmapped_yet=bool(vd.get("unmapped_yet", False)),
                        lean_anchors=tuple(vd.get("lean_anchors", ())),
                        source_span=vd.get("source_span"),
                    ).to_dict()
                else:
                    raise TypeError(f"var_taints[{vname!r}] must be Mapping or VarTaintSpec")

                if vname in self._prev_var_strata:
                    prev_st = self._prev_var_strata[vname]
                    cur_st = vdict["stratum"]
                    if (prev_st == "U") != (cur_st == "U"):
                        raise FirewallError(
                            "E-READ-IMPORT",
                            f"Variable {vname!r} cannot cross U-isolation boundary ({prev_st} -> {cur_st})",
                        )
                    if prev_st != "U" and _STRATUM_RANK[cur_st] < _STRATUM_RANK[prev_st]:
                        raise FirewallError(
                            "E-FW2-TAINT-DROP",
                            f"Variable {vname!r} taint dropped from {prev_st} to {cur_st}",
                        )
                    if not self._prev_var_offers[vname].issubset(set(vdict["offers"])):
                        raise FirewallError(
                            "E-FW2-TAINT-DROP",
                            f"Variable {vname!r} dropped normative offer taint",
                        )
                merged[vname] = vdict

        # Validate U isolation across all variables in merged step
        saw_u = any(v["stratum"] == "U" for v in merged.values())
        saw_non_u = any(v["stratum"] != "U" for v in merged.values())
        if saw_u and saw_non_u and not meta_quote_isolated:
            raise FirewallError(
                "E-READ-IMPORT",
                "Cannot mix isolated reading [U] variables with S1/S2/S3 without META_QUOTE",
            )

        max_rank = 1
        any_offers = False
        any_unmapped = bool(unmapped_slots) or bool(self.observable_object.unmapped_slots)
        for v in merged.values():
            if v["stratum"] != "U":
                max_rank = max(max_rank, _STRATUM_RANK[v["stratum"]])
            if v["offers"]:
                any_offers = True
            if v["unmapped_yet"]:
                any_unmapped = True

        inferred_stratum = "U" if (saw_u and not saw_non_u) else (
            "S3" if max_rank == 3 else ("S2" if max_rank == 2 else "S1")
        )
        if step_stratum is None:
            eff_stratum = inferred_stratum
        else:
            if step_stratum not in bus.VALID_STRATA:
                raise ValueError(f"step_stratum invalid: {step_stratum!r}")
            if (step_stratum == "U") != (inferred_stratum == "U") and merged and not meta_quote_isolated:
                raise FirewallError(
                    "E-READ-IMPORT",
                    f"step_stratum={step_stratum!r} conflicts with U-isolation ({inferred_stratum!r})",
                )
            if step_stratum != "U" and inferred_stratum != "U" and _STRATUM_RANK[step_stratum] < _STRATUM_RANK[inferred_stratum]:
                raise FirewallError(
                    "E-FW2-TAINT-DROP",
                    f"step_stratum={step_stratum!r} drops below variable taint {inferred_stratum!r}",
                )
            eff_stratum = step_stratum

        if step_lean_anchors is not None:
            eff_anchors = [str(a) for a in step_lean_anchors]
        elif eff_stratum in ("S3", "U") or any_offers or self.normative_offer_active:
            eff_anchors = []
        else:
            eff_anchors = list(self.observable_object.lean_anchors)

        if (eff_stratum in ("S3", "U") or any_offers or self.normative_offer_active) and eff_anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {eff_stratum} / normative offer step cannot declare lean_anchors {eff_anchors!r}",
            )

        self._var_taints = merged
        for vname, v in merged.items():
            self._prev_var_strata[vname] = v["stratum"]
            self._prev_var_offers[vname] = set(v["offers"])

        out: dict[str, Any] = {
            "var_taints": merged,
            "step_stratum": eff_stratum,
            "has_unmapped_yet": any_unmapped,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "lean_anchors": eff_anchors,
        }
        if meta_quote_isolated:
            out["meta_quote_isolated"] = True
        return out

    def step(
        self,
        verb: str = "observe",
        *,
        role_overrides: dict[str, str] | None = None,
        next_state: UnfoldingState | None = None,
        graph_ops: Sequence[Any] = (),
        mutated_loci: Sequence[str] = (),
        observed_locus: str | None = None,
        coupled_loci: Sequence[str] = (),
        causal_edges: Sequence[Sequence[str]] = (),
        claim_non_disturbance: bool = False,
        couplings: Sequence[Coupling] | None = None,
        channel_deltas: Mapping[str, Any] | None = None,
        inflow: Any = None,
        outflow: Any = None,
        reserve_after: Any = None,
        floor: Any = None,
        external_channels_open: bool | None = None,
        self_replay_only: bool | None = None,
        revocable_handoff: bool | None = None,
        viable_nodes: Sequence[str] | None = None,
        captured_basin: Sequence[str] | None = None,
        claim_open_viability: bool = False,
        world_states: Sequence[Mapping[str, Any]] | None = None,
        loss_ledger_overrides: Sequence[Mapping[str, Any]] | None = None,
        fiber_action: str | None = None,
        fate: str | None = None,
        fidelity_dist: fidelity.FinDist | None = None,
        fidelity_map: Mapping[Any, Any] | Callable[[Any], Any] | None = None,
        fidelity_src_carrier: Sequence[Any] | None = None,
        span_h: oplax.RelSpan | None = None,
        span_k: oplax.RelSpan | None = None,
        span_functor: oplax.SpanFunctor | None = None,
        chi_square: oplax.ChiSquare | None = None,
        try_chi_inv: bool = False,
        bij_cert: oplax.BijCert | None = None,
        var_taints: Mapping[str, Mapping[str, Any] | VarTaintSpec] | None = None,
        step_stratum: str | None = None,
        lean_anchors: Sequence[str] | None = None,
        meta_quote_isolated: bool = False,
        unmapped_slots: Sequence[str] = (),
        monitor_obs: Mapping[str, Any] | None = None,
        ker_pi_model_collision: bool | None = None,
        equal_image_opposite_outcomes: Mapping[str, Any] | None = None,
        added_observables: Sequence[str] = (),
        state_label: str | None = None,
    ) -> StepLedgerEntry:
        """Execute and record one 5-dimension step ``s_t -> s_{t+1}`` onto ``StepLedger``."""
        _reject_float_value(
            {
                "channel_deltas": channel_deltas,
                "inflow": inflow,
                "outflow": outflow,
                "reserve_after": reserve_after,
                "floor": floor,
                "world_states": world_states,
                "loss_ledger_overrides": loss_ledger_overrides,
                "monitor_obs": monitor_obs,
                "equal_image_opposite_outcomes": equal_image_opposite_outcomes,
            },
            f"ObjectTracer.step[{len(self.steps)}]",
        )
        step_idx = len(self.steps)
        from_state_id = self.current_state.state_id

        # 0. Advance UnfoldingState
        if next_state is not None:
            nxt_state = next_state
        elif graph_ops:
            nxt_state = apply_graph_ops_unfolding(
                self.current_state,
                tuple(graph_ops),
                role_overrides or {},
                rules=self.rules,
            )
        elif self.binding is not None and get_verb_schema(verb, self.registry) is not None:
            nxt_state = apply_verb_unfolding(
                self.current_state,
                verb,
                self.binding,
                role_overrides=role_overrides,
                registry=self.registry,
                rules=self.rules,
            )
        else:
            t_step = TransitionStep(
                step_id=f"step_{step_idx}_{verb}",
                verb=verb,
                actor_locus="agent",
                target_locus=observed_locus or "system",
                outcome_status="APPLIED",
            )
            nxt_state = self.current_state.with_step(t_step)

        if couplings is not None:
            for cpl in couplings:
                nxt_state = nxt_state.with_coupling(cpl)

        to_state_id = state_label or (
            nxt_state.state_id if nxt_state.state_id != from_state_id else f"{from_state_id}_t{step_idx + 1}"
        )
        if nxt_state.state_id == from_state_id:
            nxt_state = replace(nxt_state, state_id=to_state_id)

        # Dimension 1: Fiber & LossLedger & FinDist blindness floor
        blind_witness = _check_two_state_blindness(world_states) if world_states else None
        qbw = blind_witness is not None

        eff_dist = fidelity_dist or self.fidelity_dist
        if eff_dist is not None and fidelity_map is not None and fidelity_src_carrier is not None:
            mo_floor = fidelity.mass_outside(fidelity_map, eff_dist, fidelity_src_carrier)
        else:
            mo_floor = Fraction(0, 1)

        eff_unmapped = list(dict.fromkeys([*self.observable_object.unmapped_slots, *unmapped_slots]))
        added_obs_list = [str(a) for a in added_observables]

        if loss_ledger_overrides is not None:
            loss_ledger = [_reject_float_value(dict(e), "loss_ledger") for e in loss_ledger_overrides]
            for e in loss_ledger:
                if e.get("blindness_witness") is not None:
                    qbw = True
        elif qbw and blind_witness is not None:
            loss_ledger = [
                {
                    "item_id": (
                        self.observable_object.observation_family[0].obs_id
                        if self.observable_object.observation_family
                        else "quotient_projection"
                    ),
                    "status": "COARSENED",
                    "before_fiber": [blind_witness["state_a"], blind_witness["state_b"]],
                    "after_fiber": [json.dumps(blind_witness["equal_image"], sort_keys=True, ensure_ascii=False)],
                    "blindness_witness": blind_witness,
                    "note": "Concrete two-state fiber collision with opposite guard",
                }
            ]
        elif added_obs_list:
            loss_ledger = [
                {
                    "item_id": obs_name,
                    "status": "WIDENED",
                    "before_fiber": [],
                    "after_fiber": [obs_name],
                    "blindness_witness": None,
                    "note": "Interface widened via 拓界",
                }
                for obs_name in added_obs_list
            ]
        else:
            loss_ledger = [
                {
                    "item_id": obs.obs_id,
                    "status": "KEPT",
                    "before_fiber": list(obs.projected_keys),
                    "after_fiber": list(obs.projected_keys),
                    "blindness_witness": None,
                    "note": "",
                }
                for obs in self.observable_object.observation_family
            ]

        eff_fiber_action = fiber_action or (
            "OPEN_LOCUS" if eff_unmapped else (
                "COARSENED" if qbw else ("REFINED" if added_obs_list else "PRESERVED")
            )
        )
        eff_fate = fate or (
            "OPEN_LOCUS" if eff_unmapped else ("PROJECTED" if qbw else "INTACT")
        )
        fiber_dim = {
            "fiber_action": eff_fiber_action,
            "fate": eff_fate,
            "loss_ledger": loss_ledger,
            "quotient_blindness_witnessed": qbw,
            "mass_outside_floor_rat": _format_rat(mo_floor, "mass_outside_floor_rat"),
        }

        # Dimension 2: Coupling & Backaction
        couplings_active = [
            {
                "observer": c.observer_locus,
                "observed": c.observed_locus,
                "fiber_map": [
                    [str(k), _reject_float_value(v, f"coupling.fiber_map[{k}]")]
                    for k, v in c.fiber_map
                ],
                "disturbance": [
                    [str(k), _reject_float_value(v, f"coupling.disturbance[{k}]")]
                    for k, v in c.disturbance
                ],
                "is_classical": c.is_classical,
            }
            for c in nxt_state.couplings
        ]
        mut_list = [str(m) for m in mutated_loci]
        loci_ids = [lid for lid, _ in nxt_state.loci]
        if observed_locus is not None:
            eff_observed = str(observed_locus)
        else:
            cand = next((lid for lid in loci_ids if lid not in set(mut_list)), None)
            eff_observed = cand or "_obs_unselected"

        eff_edges = [[str(e[0]), str(e[1])] for e in causal_edges] or [
            [src, dst] for _, src, dst in sorted(nxt_state.edges)
        ]
        uncoupled_ok = _compute_uncoupled_invariance_ok(
            loci_ids,
            mut_list,
            eff_observed,
            [str(cl) for cl in coupled_loci],
            eff_edges,
            couplings_active,
        )
        non_classical_cpls = [c for c in couplings_active if not c["is_classical"]]
        cond_nd_ok = (not claim_non_disturbance) or (len(non_classical_cpls) == 0)
        backaction_wit = (
            {
                "disturbing_couplings": [
                    {
                        "observer": c["observer"],
                        "observed": c["observed"],
                        "disturbance": c["disturbance"],
                    }
                    for c in non_classical_cpls
                ],
                "claim_non_disturbance": bool(claim_non_disturbance),
            }
            if non_classical_cpls
            else None
        )
        coupling_dim = {
            "couplings_active": couplings_active,
            "mutated_loci": mut_list,
            "observed_locus": eff_observed,
            "coupled_loci": [str(cl) for cl in coupled_loci],
            "causal_edges": eff_edges,
            "claim_non_disturbance": bool(claim_non_disturbance),
            "uncoupled_invariance_ok": uncoupled_ok,
            "conditional_non_disturbance_ok": cond_nd_ok,
            "backaction_witness": backaction_wit,
        }

        # Dimension 3a: Oplax Seam chi_t
        if chi_square is not None:
            diag = oplax.analyze_chi_square(chi_square)
            bc_holds = bool(diag.is_bijective and diag.f_image_is_pullback and diag.universal_bc_holds)
            chi_inv_adm = False
            if try_chi_inv:
                chi_tag = "OPLAX_COLLAPSED" if (not diag.is_injective or not bc_holds) else "OPLAX_LAX"
                seam_wit: dict[str, Any] | None = {
                    "error": "Unguarded ChiInv rejected on ChiSquare without verified BijCert",
                    "label": diag.label,
                    "collision": str(diag.collision_witness) if diag.collision_witness else None,
                    "bc_failure": diag.bc_failure.reason if diag.bc_failure else None,
                }
            else:
                chi_tag = (
                    "STRICT_ISO"
                    if bc_holds
                    else ("OPLAX_COLLAPSED" if diag.collision_witness is not None else "OPLAX_LAX")
                )
                seam_wit = (
                    {
                        "label": diag.label,
                        "collision": str(diag.collision_witness) if diag.collision_witness else None,
                        "emergent": str(diag.emergent_witness) if diag.emergent_witness else None,
                        "bc_failure": diag.bc_failure.reason if diag.bc_failure else None,
                    }
                    if not bc_holds
                    else {"label": diag.label}
                )
            card_before = diag.domain_size
            card_after = diag.codomain_size
        elif span_h is not None and span_k is not None:
            eff_fn = span_functor or self.span_functor or oplax.identity_functor()
            diag = oplax.analyze_chi(eff_fn, span_h, span_k)
            bc_holds = bool(diag.is_bijective and diag.f_image_is_pullback and diag.universal_bc_holds)
            if try_chi_inv:
                try:
                    oplax.eval_guarded_proof(
                        oplax.ChiInv(eff_fn, oplax.Atom(span_h), oplax.Atom(span_k), bij_cert=bij_cert)
                    )
                    chi_tag = "STRICT_ISO"
                    chi_inv_adm = True
                    seam_wit = {"bij_cert_verified": True, "label": diag.label}
                except oplax.GuardedInterchangeError as exc:
                    chi_tag = "OPLAX_COLLAPSED" if (not diag.is_injective or not bc_holds) else "OPLAX_LAX"
                    chi_inv_adm = False
                    seam_wit = {
                        "error": str(exc),
                        "label": diag.label,
                        "collision": str(diag.collision_witness) if diag.collision_witness else None,
                        "bc_failure": diag.bc_failure.reason if diag.bc_failure else None,
                    }
            else:
                chi_tag = (
                    "STRICT_ISO"
                    if bc_holds
                    else ("OPLAX_COLLAPSED" if diag.collision_witness is not None else "OPLAX_LAX")
                )
                chi_inv_adm = False
                seam_wit = (
                    {
                        "label": diag.label,
                        "collision": str(diag.collision_witness) if diag.collision_witness else None,
                        "emergent": str(diag.emergent_witness) if diag.emergent_witness else None,
                        "bc_failure": diag.bc_failure.reason if diag.bc_failure else None,
                    }
                    if not bc_holds
                    else {"label": diag.label}
                )
            card_before = diag.domain_size
            card_after = diag.codomain_size
        else:
            chi_tag = "NOT_APPLICABLE"
            bc_holds = True
            chi_inv_adm = False
            card_before = len(self.observable_object.observation_family)
            card_after = len(self.observable_object.observation_family)
            seam_wit = None

        oplax_dim = {
            "chi_tag": chi_tag,
            "beck_chevalley_holds": bc_holds,
            "chi_inv_admissible": chi_inv_adm,
            "fiber_cardinality_before": card_before,
            "fiber_cardinality_after": card_after,
            "seam_witness": seam_wit,
        }

        # Dimension 3b: SupportFlow
        r_before = self.reserve
        eff_floor = bus.to_exact_fraction(floor, "floor") if floor is not None else self.floor
        eff_inflow = bus.to_exact_fraction(inflow, "inflow") if inflow is not None else Fraction(0, 1)
        eff_outflow = bus.to_exact_fraction(outflow, "outflow") if outflow is not None else Fraction(0, 1)
        norm_ch_deltas = {
            str(k): bus.to_exact_fraction(v, f"channel_deltas[{k!r}]")
            for k, v in (channel_deltas or {}).items()
        }
        if reserve_after is not None:
            r_after = bus.to_exact_fraction(reserve_after, "reserve_after")
            net_d = r_after - r_before
            if inflow is None and outflow is None:
                if net_d >= 0:
                    eff_inflow = net_d
                else:
                    eff_outflow = -net_d
        elif inflow is not None or outflow is not None:
            net_d = eff_inflow - eff_outflow
            r_after = r_before + net_d
        elif norm_ch_deltas:
            net_d = sum(norm_ch_deltas.values(), Fraction(0, 1))
            r_after = r_before + net_d
        elif nxt_state.has_attr("system", "reserve"):
            r_after = bus.to_exact_fraction(nxt_state.get_attr("system", "reserve"), "system.reserve")
            net_d = r_after - r_before
        else:
            net_d = Fraction(0, 1)
            r_after = r_before

        headroom = r_after - eff_floor
        eff_ext_open = (
            bool(external_channels_open)
            if external_channels_open is not None
            else bool(nxt_state.get_attr("system", "external_channels_open", True))
        )
        eff_revocable = (
            bool(revocable_handoff)
            if revocable_handoff is not None
            else bool(nxt_state.get_attr("system", "revocable", True))
        )
        eff_self_replay = (
            bool(self_replay_only)
            if self_replay_only is not None
            else bool(nxt_state.get_attr("system", "self_replay_only", False))
        )
        inflow_blocked = (inflow is not None and eff_inflow <= Fraction(0, 1) and (not eff_ext_open or not eff_revocable))
        depleted = (r_after < eff_floor) or inflow_blocked or bool(nxt_state.get_attr("system", "depleted", False))

        self.reserve = r_after
        self.floor = eff_floor
        support_dim = {
            "reserve_before": _format_rat(r_before, "reserve_before"),
            "reserve_after": _format_rat(r_after, "reserve_after"),
            "floor": _format_rat(eff_floor, "floor"),
            "inflow": _format_rat(eff_inflow, "inflow"),
            "outflow": _format_rat(eff_outflow, "outflow"),
            "net_delta": _format_rat(net_d, "net_delta"),
            "headroom": _format_rat(headroom, "headroom"),
            "depleted": depleted,
            "channel_deltas": {k: _format_rat(v, f"channel_deltas[{k}]") for k, v in norm_ch_deltas.items()},
        }

        # Dimension 3c: OpenFuture (AG EF) / 自盲吸锁 / 映[撤]
        self_sealing = (eff_self_replay and not eff_ext_open) or (
            bool(captured_basin) and not bool(viable_nodes)
        )
        self._last_claim_open_viability = bool(claim_open_viability)
        if claim_open_viability:
            eff_viable = [str(v) for v in viable_nodes] if viable_nodes is not None else ["q0", "q1"]
            eff_captured = [str(c) for c in captured_basin] if captured_basin is not None else []
            of_branch = "open_future"
            ag_ef_viable = (not depleted) and (not self_sealing) and eff_revocable
        elif depleted or self_sealing or (not eff_revocable) or (captured_basin and not viable_nodes):
            eff_viable = [str(v) for v in viable_nodes] if viable_nodes is not None else []
            eff_captured = [str(c) for c in captured_basin] if captured_basin is not None else ["q0", "captured"]
            of_branch = "captured_basin"
            ag_ef_viable = False
            if (eff_self_replay and not eff_ext_open) or (bool(eff_captured) and not eff_viable):
                self_sealing = True
        elif eff_unmapped:
            eff_viable = [str(v) for v in viable_nodes] if viable_nodes is not None else ["q0", "q1"]
            eff_captured = [str(c) for c in captured_basin] if captured_basin is not None else []
            of_branch = "undecided"
            ag_ef_viable = True
        else:
            eff_viable = [str(v) for v in viable_nodes] if viable_nodes is not None else ["q0", "q1"]
            eff_captured = [str(c) for c in captured_basin] if captured_basin is not None else []
            of_branch = "open_future"
            ag_ef_viable = True

        open_future_dim = {
            "branch": of_branch,
            "ag_ef_viable": ag_ef_viable,
            "viable_nodes": eff_viable,
            "captured_basin": eff_captured,
            "self_sealing_detected": self_sealing,
            "revocable_handoff": eff_revocable,
        }

        # Dimension 4: Per-variable monotone taint
        taint_dim = self._merge_step_taints(
            var_taints,
            step_stratum=step_stratum,
            step_lean_anchors=lean_anchors,
            meta_quote_isolated=meta_quote_isolated,
            unmapped_slots=eff_unmapped,
        )

        # Dimension 5: Out-of-boundary vigilance + OnlineTrajectoryMonitor / Ker(pi_model)
        wall_tag = "WALL_FIREWALL1_FINITE_PREFIX"
        attribution = "ATTRIBUTION_CONSISTENT_NOT_ETERNAL"
        ville_crossed = False
        crossing_step: int | None = None
        wealth_rat: str | None = None
        offending_obs: str | None = None
        ker_collision = bool(ker_pi_model_collision) if ker_pi_model_collision is not None else False
        eq_opp = _reject_float_value(dict(equal_image_opposite_outcomes), "eq_opp") if equal_image_opposite_outcomes is not None else None
        stop_verbal = False
        widening_action = "拓界_INTERFACE_WIDENING" if added_obs_list else "NONE"
        widening_demand: dict[str, Any] | None = None

        if self.monitor is not None and monitor_obs is not None:
            mon_res = _reject_float_value(self.monitor.observe(monitor_obs), f"monitor.observe[{step_idx}]")
            wall_tag = str(mon_res.get("wall_tag", wall_tag))
            attribution = str(mon_res.get("attribution", attribution))
            ville_crossed = bool(mon_res.get("ville_crossed", False))
            if mon_res.get("crossing_step") is not None:
                crossing_step = int(mon_res["crossing_step"])
            if mon_res.get("wealth_rat") is not None:
                wealth_rat = _format_rat(mon_res["wealth_rat"], "monitor.wealth_rat")
            elif mon_res.get("wealth") is not None:
                wealth_rat = _format_rat(mon_res["wealth"], "monitor.wealth")
            if mon_res.get("offending_observable") is not None:
                offending_obs = str(mon_res["offending_observable"])
            stop_verbal = bool(mon_res.get("stop_verbal_refinement", False))
            w_dem = mon_res.get("widening_demand")
            if isinstance(w_dem, Mapping):
                widening_demand = dict(w_dem)
            if wall_tag == "WALL_MODEL_FIBER_COLLAPSE":
                ker_collision = True
                stop_verbal = True
                if not added_obs_list:
                    widening_action = "拓界_INTERFACE_WIDENING"
                if eq_opp is None and isinstance(widening_demand, Mapping):
                    eq_opp = {
                        "equal_model_image": widening_demand.get("equal_model_image"),
                        "opposite_outcome_steps": widening_demand.get("opposite_outcome_steps"),
                    }
            elif wall_tag == "ATTRIBUTION_KER_PI_LANG" and not added_obs_list:
                widening_action = "VERBAL_WIDENING"
        elif ker_collision:
            wall_tag = "WALL_MODEL_FIBER_COLLAPSE"
            attribution = "ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT"
            stop_verbal = True
            if not added_obs_list:
                widening_action = "拓界_INTERFACE_WIDENING"
            widening_demand = {
                "demand_type": "OBSERVABLE_INTERFACE_WIDENING",
                "stop_verbal_refinement": True,
                "lean_ref": "ProjectionAudit.model_fiber_split_refutes_every_verbal_refinement",
            }

        if ker_collision:
            self._has_unresolved_ker_collision = True
        elif added_obs_list:
            self._has_unresolved_ker_collision = False

        has_open = bool(eff_unmapped) or bool(self.observable_object.loci_unmapped) or bool(taint_dim["has_unmapped_yet"])
        bm_dim = {
            "boundary_marker": self.observable_object.open_boundary_marker,
            "unmapped_slots": eff_unmapped,
            "has_open_locus": has_open,
            "epistemic_status": "依然未知" if has_open else "mapped",
            "wall_tag": wall_tag,
            "attribution": attribution,
            "ville_crossed": ville_crossed,
            "crossing_step": crossing_step,
            "wealth_rat": wealth_rat,
            "offending_observable": offending_obs,
            "ker_pi_model_collision": ker_collision,
            "equal_image_opposite_outcomes": eq_opp,
            "stop_verbal_refinement": stop_verbal,
            "widening_action": widening_action,
            "widening_demand": widening_demand,
            "added_observables": added_obs_list,
        }

        entry = StepLedgerEntry(
            step_index=step_idx,
            from_state=from_state_id,
            to_state=to_state_id,
            verb=verb,
            overall_certification=bus.OVERALL_CERTIFICATION,
            fiber=fiber_dim,
            coupling=coupling_dim,
            oplax_seam=oplax_dim,
            support_flow=support_dim,
            open_future=open_future_dim,
            taint=taint_dim,
            boundary_and_monitor=bm_dim,
        )
        self.steps.append(entry)
        self.current_state = nxt_state

        # Project step into a normalized daoli-obs-v1 envelope
        step_obstructed = (
            qbw
            or (not uncoupled_ok)
            or (not cond_nd_ok)
            or (chi_tag == "OPLAX_COLLAPSED")
            or (not ag_ef_viable)
            or ker_collision
            or (claim_open_viability and depleted)
        )
        step_verdict = (
            "REFUTED"
            if ville_crossed
            else ("OBSTRUCTED" if step_obstructed else ("UNDECIDED" if has_open else "PASS_IN_FINITE_WINDOW"))
        )
        missing_obs: list[dict[str, Any]] = []
        if qbw and blind_witness is not None:
            missing_obs.append({"kind": "quotient_blindness", **blind_witness})
        if backaction_wit is not None:
            missing_obs.append({"kind": "observer_backaction", **backaction_wit})
        if ker_collision:
            missing_obs.append({"kind": "ker_pi_model_collision", "wall_tag": wall_tag})
        if eff_unmapped:
            missing_obs.append({"kind": "unmapped_yet", "slots": eff_unmapped})

        obs_state = {
            "state_id": to_state_id,
            "loci": [
                {
                    "id": loc.locus_id,
                    "kind": loc.kind,
                    "attrs": {str(k): _reject_float_value(v, f"obs_state.attrs[{k}]") for k, v in loc.attrs},
                    "allowed": list(loc.allowed_transitions),
                    "blocked": list(loc.blocked_transitions),
                }
                for _, loc in nxt_state.loci
            ],
            "couplings": [
                {
                    "observer": c["observer"],
                    "observed": c["observed"],
                    "fiber_map": list(c["fiber_map"]),
                    "disturbance": list(c["disturbance"]),
                }
                for c in couplings_active
            ],
            "step_relation": [
                {
                    "step_id": f"step_{step_idx}_{verb}",
                    "verb": verb,
                    "actor_locus": "agent",
                    "target_locus": eff_observed,
                    "preconditions_checked": [],
                    "couplings_activated": [[c["observer"], c["observed"]] for c in couplings_active],
                    "support_delta": [[k, _format_rat(v)] for k, v in norm_ch_deltas.items()],
                    "outcome_status": "BLOCKED_PRECONDITION" if step_obstructed else "APPLIED",
                }
            ],
            "support_flows": [
                {
                    "source_locus": ch.source_locus,
                    "sink_locus": ch.sink_locus,
                    "channel": ch.channel,
                    "capacity": _format_rat(ch.capacity),
                    "flow_rate": _format_rat(r_after),
                    "depleted": depleted,
                }
                for ch in self.observable_object.support_channels
            ],
            "missing_observations": missing_obs,
        }
        traj_obs = {
            "nodes": list(dict.fromkeys(["q0", "q1", *eff_viable, *eff_captured])),
            "initial": "q0",
            "transitions": (
                [["q0", eff_captured[0]], *[[c, c] for c in eff_captured]]
                if of_branch == "captured_basin" and eff_captured
                else [["q0", "q1"], ["q1", "q0"]]
            ),
            "viable_nodes": eff_viable,
            "captured_basin": eff_captured,
        }
        op14_single = bus.build_op14_payload(
            stratum=taint_dim["step_stratum"],
            unfolding_state=obs_state,
            lean_anchors=taint_dim["lean_anchors"],
            verb=verb,
            preconditions_hold=not step_obstructed,
            expected_step_admissible=not step_obstructed,
            mutated_loci=mut_list,
            observed_locus=eff_observed,
            coupled_loci=coupled_loci,
            causal_edges=eff_edges,
            trajectory=traj_obs,
            captured=(of_branch == "captured_basin"),
            claim_non_disturbance=claim_non_disturbance,
            unmapped_slots=eff_unmapped,
        )
        obs_env = bus.UnfoldingObservationEnvelope(
            schema=bus.SCHEMA_VERSION,
            source_module="object_lineage",
            stratum=taint_dim["step_stratum"],
            verdict=step_verdict,
            overall_certification=bus.OVERALL_CERTIFICATION,
            unfolding_state=obs_state,
            op14_payload=op14_single,
            exact_rat_metrics={
                "reserve_before": support_dim["reserve_before"],
                "reserve_after": support_dim["reserve_after"],
                "floor": support_dim["floor"],
                "headroom": support_dim["headroom"],
                "mass_outside_floor": fiber_dim["mass_outside_floor_rat"],
            },
            lean_anchors=taint_dim["lean_anchors"],
            diagnostics={
                "step_index": step_idx,
                "verb": verb,
                "wall_tag": wall_tag,
                "summary": f"Step {step_idx} ({verb}): {step_verdict}",
                "normative_offer": self.normative_offer_active or taint_dim["step_stratum"] == "S3",
            },
        )
        self.obs_envelopes.append(obs_env.to_dict())
        return entry

    def widen_interface(
        self,
        new_obs: ObservationSpec,
        *,
        world_states: Sequence[Mapping[str, Any]] | None = None,
        monitor_obs: Mapping[str, Any] | None = None,
        var_taints: Mapping[str, Mapping[str, Any] | VarTaintSpec] | None = None,
        inflow: Any = None,
        outflow: Any = None,
    ) -> StepLedgerEntry:
        """Record an explicit ``拓界`` interface widening step expanding ``observation_family``."""
        self.observable_object = self.observable_object.with_observation(new_obs)
        self._widening_events += 1
        added = list(new_obs.projected_keys) or [new_obs.obs_id]
        eff_var_taints = dict(var_taints or {})
        eff_var_taints.setdefault(
            new_obs.obs_id,
            VarTaintSpec(
                stratum=new_obs.stratum,
                unmapped_yet=new_obs.unmapped_yet,
                lean_anchors=new_obs.lean_anchors,
                source_span="拓界",
            ),
        )
        return self.step(
            "拓界",
            world_states=world_states,
            monitor_obs=monitor_obs,
            var_taints=eff_var_taints,
            added_observables=added,
            inflow=inflow,
            outflow=outflow,
            fiber_action="REFINED",
            fate="INTACT",
            ker_pi_model_collision=False,
        )

    def to_trace_envelope(
        self,
        *,
        verify_wasm: bool = False,
        repo_root: Path | None = None,
        node_bin: str | None = None,
    ) -> StepLedgerEnvelope:
        """Finalize and return a normalized ``daoli-trace-v1`` ``StepLedgerEnvelope``."""
        step_dicts = [s.to_dict() for s in self.steps]
        saw_u = any(s["taint"]["step_stratum"] == "U" for s in step_dicts)
        non_u_strata = [s["taint"]["step_stratum"] for s in step_dicts if s["taint"]["step_stratum"] != "U"]
        if saw_u and not non_u_strata:
            max_stratum = "U"
        elif non_u_strata:
            best_rank = max(_STRATUM_RANK[st] for st in non_u_strata)
            max_stratum = "S3" if best_rank == 3 else ("S2" if best_rank == 2 else "S1")
        else:
            max_stratum = self.observable_object.stratum

        top_stratum = max_stratum
        if self.observable_object.stratum != "U" and max_stratum != "U":
            if _STRATUM_RANK[self.observable_object.stratum] > _STRATUM_RANK[max_stratum]:
                top_stratum = self.observable_object.stratum

        any_open = (
            bool(self.observable_object.unmapped_slots)
            or bool(self.observable_object.loci_unmapped)
            or any(s["boundary_and_monitor"]["has_open_locus"] for s in step_dicts)
        )
        any_blind = any(s["fiber"]["quotient_blindness_witnessed"] for s in step_dicts)
        any_backaction = any(not s["coupling"]["conditional_non_disturbance_ok"] or s["coupling"]["backaction_witness"] is not None for s in step_dicts)
        any_capture = any(
            s["open_future"]["branch"] == "captured_basin" or s["open_future"]["self_sealing_detected"]
            for s in step_dicts
        )
        any_ker = any(s["boundary_and_monitor"]["ker_pi_model_collision"] for s in step_dicts)
        any_ville = any(s["boundary_and_monitor"]["ville_crossed"] for s in step_dicts)
        any_uncoupled_fail = any(not s["coupling"]["uncoupled_invariance_ok"] for s in step_dicts)
        any_seam_collapse = any(s["oplax_seam"]["chi_tag"] == "OPLAX_COLLAPSED" for s in step_dicts)
        any_reserve_claim_mismatch = any(
            s["support_flow"]["depleted"] and s["open_future"]["branch"] == "open_future"
            for s in step_dicts
        )
        widening_events = sum(
            1
            for s in step_dicts
            if s["boundary_and_monitor"]["widening_action"] == "拓界_INTERFACE_WIDENING"
            and s["boundary_and_monitor"]["added_observables"]
        )

        if any_ville:
            verdict = "REFUTED"
        elif (
            any_blind
            or any_uncoupled_fail
            or any(not s["coupling"]["conditional_non_disturbance_ok"] for s in step_dicts)
            or any_capture
            or any_seam_collapse
            or any_reserve_claim_mismatch
            or self._has_unresolved_ker_collision
        ):
            verdict = "OBSTRUCTED"
        elif any_open:
            verdict = "UNDECIDED"
        else:
            verdict = "PASS_IN_FINITE_WINDOW"

        if top_stratum in ("S3", "U") or self.normative_offer_active:
            top_anchors: list[str] = []
        else:
            top_anchors = list(self.observable_object.lean_anchors)

        final_res = step_dicts[-1]["support_flow"]["reserve_after"] if step_dicts else _format_rat(self.reserve)
        final_head = step_dicts[-1]["support_flow"]["headroom"] if step_dicts else _format_rat(self.reserve - self.floor)

        raw_env = {
            "schema": bus.TRACE_SCHEMA_VERSION,
            "base_obs_schema": bus.SCHEMA_VERSION,
            "trace_id": self.trace_id,
            "source_mode": self.source_mode,
            "overall_certification": bus.OVERALL_CERTIFICATION,
            "verdict": verdict,
            "stratum": top_stratum,
            "lean_anchors": top_anchors,
            "observable_object": self.observable_object.to_dict(),
            "steps": step_dicts,
            "summary": {
                "total_steps": len(step_dicts),
                "max_stratum": max_stratum,
                "has_open_locus": any_open,
                "any_blindness_witnessed": any_blind,
                "any_backaction": any_backaction,
                "any_capture": any_capture,
                "any_ker_model_collision": any_ker,
                "widening_events": widening_events,
                "final_reserve_rat": final_res,
                "final_headroom_rat": final_head,
            },
            "obs_envelopes": list(self.obs_envelopes),
            "op14_multi_step_receipt": None,
            "dcert_receipt": None,
        }

        op14_payload = bus.build_multi_step_op14_payload_from_trace(raw_env)
        if verify_wasm:
            wasm_res = verify_verb_transition_via_cgg_wasm(
                op14_payload, repo_root=repo_root, node_bin=node_bin
            )
            if wasm_res.get("status") == STATUS_WASM_UNAVAILABLE:
                receipt = bus.oracle_verify_multi_step_op14(op14_payload)
                receipt["wasm_fallback_note"] = "daoli_cgg_wasm unavailable; pure-Python multi-step oracle used"
            else:
                receipt = wasm_res
        else:
            receipt = bus.oracle_verify_multi_step_op14(op14_payload)

        raw_env["op14_multi_step_receipt"] = _reject_float_value(receipt, "op14_multi_step_receipt")
        norm = bus.normalize_trace_envelope(
            raw_env, normative_offer_present=self.normative_offer_active
        )
        return StepLedgerEnvelope(**norm)


def _extract_clauses_from_ast(node: SemExpr) -> list[SemExpr]:
    """Flatten top-level conjunction clauses for multi-step ``Op 15`` lowering."""
    if node.kind is OperatorKind.AND and node.args:
        out: list[SemExpr] = []
        for child in node.args:
            out.extend(_extract_clauses_from_ast(child))
        return out
    return [node]


def _collect_var_taints_from_expr(expr: SemExpr) -> dict[str, VarTaintSpec]:
    out: dict[str, VarTaintSpec] = {}
    stack: list[SemExpr] = [expr]
    seen: set[int] = set()
    while stack:
        node = stack.pop()
        nid = id(node)
        if nid in seen:
            continue
        seen.add(nid)
        if node.kind in (OperatorKind.CARRIER, OperatorKind.UNMAPPED_YET, OperatorKind.META_QUOTE, OperatorKind.FW2_OFFER):
            key = node.label or node.kind.value
            st_val = node.taint.stratum.value
            offers = tuple(sorted(node.taint.offers))
            if node.kind is OperatorKind.FW2_OFFER and not offers:
                offers = (node.label,)
            anc = () if (st_val in ("S3", "U") or offers) else tuple(node.lean_anchors)
            out[key] = VarTaintSpec(
                stratum=st_val,
                offers=offers,
                eff_vars=tuple(sorted(node.taint.eff_vars)),
                unmapped_yet=(node.kind is OperatorKind.UNMAPPED_YET),
                lean_anchors=anc,
                source_span=node.label,
            )
        for child in node.args:
            stack.append(child)
        for _, rv in node.roles:
            stack.append(rv)
    return out


def trace_from_yu_prose(
    text: str,
    *,
    unfolding_state: UnfoldingState | Mapping[str, Any] | None = None,
    collision_witness: Mapping[str, Any] | None = None,
    context_school: str | None = None,
    custom_lexicon: Mapping[str, LexEntry] | None = None,
    registry: VerbRegistry | None = None,
    verify_op14_wasm: bool = True,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    trace_id: str | None = None,
) -> StepLedgerEnvelope:
    """Compile natural Chinese ``语`` prose via ``daoli_cgg_wasm`` ``Op 15`` into ``daoli-trace-v1``.

    Strictly requires ``daoli_cgg_wasm.wasm`` (``Op 15`` via ``daoli.wasm_client``);
    fails explicitly with ``WasmUnavailableError`` when the WASM module is absent—
    never fabricates a Python parser fallback.
    """
    if not isinstance(text, str) or not text.strip():
        raise ValueError("trace_from_yu_prose requires non-empty Chinese text")

    overlay: dict[str, Any] = {}
    if custom_lexicon:
        overlay["custom_entries"] = [_serialize_lex_entry(e) for e in custom_lexicon.values()]
        overlay["custom_lexicon_keys"] = sorted(custom_lexicon.keys())
    if registry is not None:
        overlay["verb_registry_overlay"] = sorted(registry.names())

    req: dict[str, Any] = {"text": text}
    if context_school:
        req["context_school"] = context_school
    if overlay:
        req["lexicon_overlay"] = overlay
    if unfolding_state is not None:
        if isinstance(unfolding_state, UnfoldingState):
            req["unfolding_state"] = {
                "states": [
                    {
                        "id": lid,
                        "fiber": _reject_float_value(dict(loc.attrs), f"unfolding_state.loci[{lid!r}].attrs"),
                        "guard": bool(dict(loc.attrs).get("guard", True)),
                    }
                    for lid, loc in unfolding_state.loci
                ]
            }
        else:
            req["unfolding_state"] = _reject_float_value(dict(unfolding_state), "unfolding_state")
    if collision_witness is not None:
        req["collision_witness"] = _reject_float_value(dict(collision_witness), "collision_witness")

    req_wire = _reject_float_value(req, "op15_request")
    try:
        resp = wasm_client.invoke_module(
            "daoli_cgg_wasm",
            15,
            json.dumps(req_wire, ensure_ascii=False, allow_nan=False).encode("utf-8"),
            repo_root=repo_root,
            node_bin=node_bin,
            parse_float_as_fraction=True,
        )
    except FileNotFoundError as exc:
        raise WasmUnavailableError(
            f"WASM_UNAVAILABLE: daoli_cgg_wasm.wasm Op 15 is required for trace_from_yu_prose "
            f"(zero Python fallback): {exc}"
        ) from exc
    except (OSError, RuntimeError) as exc:
        msg = str(exc)
        if "ENOENT" in msg or "not found" in msg.lower():
            raise WasmUnavailableError(
                f"WASM_UNAVAILABLE: daoli_cgg_wasm.wasm Op 15 unavailable: {msg}"
            ) from exc
        raise

    resp = _reject_float_value(resp, "op15_response")
    raw_errors = list(resp.get("errors") or ())
    if not raw_errors and isinstance(resp.get("error"), Mapping):
        raw_errors = [resp["error"]]

    norm_errors: list[tuple[str, str]] = []
    for item in raw_errors:
        if isinstance(item, Mapping):
            raw_code = str(item.get("code") or "")
            msg = str(item.get("message") or item.get("msg") or "")
        else:
            raw_code = ""
            msg = str(item)
        norm_errors.append((_normalize_diag_code(raw_code, msg), msg or raw_code))

    status = str(resp.get("status") or "")
    for code, msg in norm_errors:
        if code.startswith(("E-FW2", "E-READ", "E-FW1")):
            raise FirewallError(code, msg)
    if status == "REJECTED_READING_U":
        raise FirewallError("E-READ-IMPORT", "Reading [U] cannot mix into logical kernel")
    if status == "REJECTED_FW2":
        raise FirewallError("E-FW2-SMUGGLE", "Firewall 2 rejected Op 15 parse")

    ast_raw = resp.get("ast")
    if not isinstance(ast_raw, Mapping):
        raise ValueError(f"Op 15 did not return an AST (status={status!r}, errors={norm_errors!r})")
    expr = _hydrate_sem_expr(dict(ast_raw))

    fw2_ok, fw2_errs = polarity_check_fw2(expr)
    if not fw2_ok:
        code = _normalize_diag_code("", fw2_errs[0])
        raise FirewallError(code, fw2_errs[0])
    fw1_ok, fw1_errs = check_fw1_promotion(expr)
    if not fw1_ok:
        code = _normalize_diag_code("", fw1_errs[0])
        raise FirewallError(code, fw1_errs[0])

    unmapped_glyphs = [str(g) for g in (resp.get("unmapped_glyphs") or ())]
    fate_top = str(resp.get("fate") or "INTACT")
    blindness_obligations = list(resp.get("blindness_obligations") or ())
    qbw = bool(resp.get("quotient_blindness_witnessed", False))
    coll_pair = resp.get("collision_witness_pair")
    has_open_locus = bool(resp.get("has_open_locus", False)) or bool(unmapped_glyphs) or (fate_top == "OPEN_LOCUS")
    root_stratum = expr.taint.stratum.value
    if root_stratum == "U":
        raise FirewallError("E-READ-IMPORT", "Isolated reading [U] cannot enter dynamical trace")

    base_u_state = (
        unfolding_state
        if isinstance(unfolding_state, UnfoldingState)
        else UnfoldingState(
            state_id="yu_s0",
            loci=(
                ("system", Locus("system", attrs=(("reserve", Fraction(1, 1)), ("floor", Fraction(0, 1))))),
                ("observer", Locus("observer")),
            ),
            couplings=(
                Coupling("observer", "system", fiber_map=(("surface", render_natural_zh(expr)),), disturbance=()),
            ),
        )
    )
    obs_specs = tuple(
        ObservationSpec(
            obs_id=f"yu_ob_{idx}",
            observer_locus="observer",
            observed_locus="system",
            projected_keys=(str(ob.get("operator", "obs")),),
            quotient_map_id="pi_yu_op15",
            stratum=root_stratum if root_stratum in ("S1", "S2") else "S2",
            unmapped_yet=has_open_locus,
        )
        for idx, ob in enumerate(blindness_obligations)
        if isinstance(ob, Mapping)
    ) or (
        ObservationSpec(
            obs_id="yu_surface",
            observer_locus="observer",
            observed_locus="system",
            projected_keys=("surface",),
            quotient_map_id="pi_yu_op15",
            stratum=root_stratum if root_stratum in ("S1", "S2") else "S2",
            unmapped_yet=has_open_locus,
        ),
    )

    norm_offers = ()
    if root_stratum == "S3" or expr.taint.offers:
        norm_offers = (
            {
                "offer_id": ",".join(sorted(expr.taint.offers)) or "愿",
                "stratum": "S3",
                "text": text,
                "lean_anchors": [],
            },
        )

    var_taints_top = _collect_var_taints_from_expr(expr)
    obj = ObservableObject(
        object_id=f"yu_obj:{trace_id or 'prose'}",
        domain="yu_prose_op15",
        state=base_u_state,
        stratum=root_stratum,
        observation_family=obs_specs,
        support_channels=(
            SupportChannelSpec("source", "system", "reserve", Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)),
        ),
        var_taints=var_taints_top,
        unmapped_slots=tuple(unmapped_glyphs),
        normative_offers=norm_offers,
        lean_anchors=tuple(expr.lean_anchors) if root_stratum in ("S1", "S2") and not expr.taint.offers else (),
    )

    tracer = ObjectTracer(
        obj,
        trace_id=trace_id or f"yu_op15:{hash(text) & 0xFFFFFFFF:08x}",
        source_mode="yu_op15",
        normative_offer_active=(root_stratum == "S3" or bool(expr.taint.offers)),
    )

    clauses = _extract_clauses_from_ast(expr)
    for idx, cl_expr in enumerate(clauses):
        cl_taints = _collect_var_taints_from_expr(cl_expr)
        cl_stratum = cl_expr.taint.stratum.value
        cl_blind_witness = None
        if qbw and idx == 0:
            s_a = str(coll_pair[0]) if isinstance(coll_pair, list) and len(coll_pair) >= 2 else "s_a"
            s_b = str(coll_pair[1]) if isinstance(coll_pair, list) and len(coll_pair) >= 2 else "s_b"
            cl_blind_witness = {
                "state_a": s_a,
                "state_b": s_b,
                "equal_image": {"surface": render_natural_zh(cl_expr)},
                "opposite_guard": [True, False],
            }
        loss_ovr = (
            [
                {
                    "item_id": "yu_surface",
                    "status": "COARSENED",
                    "before_fiber": [cl_blind_witness["state_a"], cl_blind_witness["state_b"]],
                    "after_fiber": [render_natural_zh(cl_expr)],
                    "blindness_witness": cl_blind_witness,
                    "note": "Op 15 PROJECTED with concrete UnfoldingState collision witness",
                }
            ]
            if cl_blind_witness is not None
            else None
        )
        cl_fate = (
            "OPEN_LOCUS"
            if has_open_locus
            else (
                "PROJECTED"
                if (qbw or (fate_top == "PROJECTED" and len(clauses) == 1))
                else ("SEVERED" if resp.get("severed_present") else "INTACT")
            )
        )
        cl_action = (
            "OPEN_LOCUS"
            if has_open_locus
            else ("COARSENED" if cl_fate == "PROJECTED" else ("SEVERED" if cl_fate == "SEVERED" else "PRESERVED"))
        )
        tracer.step(
            verb=cl_expr.label or f"clause_{idx}",
            var_taints=cl_taints,
            step_stratum=cl_stratum,
            lean_anchors=list(cl_expr.lean_anchors) if cl_stratum in ("S1", "S2") and not cl_expr.taint.offers else [],
            unmapped_slots=unmapped_glyphs,
            loss_ledger_overrides=loss_ovr,
            fiber_action=cl_action,
            fate=cl_fate,
            state_label=f"yu_s{idx + 1}",
        )

    env = tracer.to_trace_envelope(
        verify_wasm=verify_op14_wasm, repo_root=repo_root, node_bin=node_bin
    )
    # Attach Op 15 metadata cleanly inside op14_multi_step_receipt without breaking schema
    receipt = dict(env.op14_multi_step_receipt or {})
    receipt["op15_summary"] = {
        "status": status,
        "fate": fate_top,
        "quotient_blindness_witnessed": qbw,
        "unmapped_glyphs": unmapped_glyphs,
        "blindness_obligations": blindness_obligations,
        "clause_structure": _describe_structure(expr),
        "natural_zh": render_natural_zh(expr),
        "parse_count": int(resp.get("parse_count", 1)),
    }
    norm = bus.normalize_trace_envelope(
        {**env.to_dict(), "op14_multi_step_receipt": receipt},
        normative_offer_present=(root_stratum == "S3" or bool(expr.taint.offers)),
    )
    return StepLedgerEnvelope(**norm)


def build_trace_from_spec(
    spec: Mapping[str, Any],
    *,
    verify_wasm: bool = False,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> StepLedgerEnvelope:
    """Build or normalize a ``daoli-trace-v1`` envelope from a trace JSON or programmatic spec."""
    clean = _reject_float_value(dict(spec), "trace_spec")
    if clean.get("schema") == bus.TRACE_SCHEMA_VERSION:
        norm = bus.normalize_trace_envelope(clean)
        return StepLedgerEnvelope(**norm)
    if isinstance(clean.get("yu_text"), str):
        return trace_from_yu_prose(
            clean["yu_text"],
            unfolding_state=clean.get("unfolding_state"),
            collision_witness=clean.get("collision_witness"),
            context_school=clean.get("context_school"),
            verify_op14_wasm=verify_wasm,
            repo_root=repo_root,
            node_bin=node_bin,
            trace_id=clean.get("trace_id"),
        )

    obj_raw = clean.get("observable_object")
    if not isinstance(obj_raw, Mapping):
        raise ValueError("trace spec requires 'schema=\"daoli-trace-v1\"', 'yu_text', or 'observable_object'")

    loci_tuples = []
    loci_strata: dict[str, str] = {}
    loci_unmapped: set[str] = set()
    loci_anchors: dict[str, tuple[str, ...]] = {}
    for loc in obj_raw.get("loci", ()):
        lid = str(loc.get("locus_id", loc.get("id", "system")))
        loci_tuples.append((
            lid,
            Locus(
                locus_id=lid,
                kind=str(loc.get("kind", "entity")),
                attrs=tuple(dict(loc.get("attrs", {})).items()),
                allowed_transitions=tuple(loc.get("allowed_transitions", loc.get("allowed", ()))),
                blocked_transitions=tuple(loc.get("blocked_transitions", loc.get("blocked", ()))),
            ),
        ))
        loci_strata[lid] = str(loc.get("epistemic_stratum", "S1"))
        if loc.get("unmapped_yet"):
            loci_unmapped.add(lid)
        if loc.get("lean_anchors"):
            loci_anchors[lid] = tuple(str(a) for a in loc["lean_anchors"])

    cpls = tuple(
        Coupling(
            observer_locus=str(c.get("observer", c.get("observer_locus"))),
            observed_locus=str(c.get("observed", c.get("observed_locus"))),
            fiber_map=tuple((str(p[0]), p[1]) for p in c.get("fiber_map", ())),
            disturbance=tuple((str(p[0]), p[1]) for p in c.get("disturbance", ())),
        )
        for c in obj_raw.get("couplings", ())
    )
    u_state = UnfoldingState(
        state_id=str(clean.get("initial_state_id", "s0")),
        loci=tuple(loci_tuples),
        couplings=cpls,
    )
    obs_fam = tuple(
        ObservationSpec(
            obs_id=str(o["obs_id"]),
            observer_locus=str(o["observer_locus"]),
            observed_locus=str(o["observed_locus"]),
            projected_keys=tuple(o.get("projected_keys", ())),
            quotient_map_id=str(o.get("quotient_map_id", o["obs_id"])),
            stratum=str(o.get("stratum", "S1")),
            lean_anchors=tuple(o.get("lean_anchors", ())),
        )
        for o in obj_raw.get("observation_family", ())
    )
    sup_chs = tuple(
        SupportChannelSpec(
            source_locus=str(ch["source_locus"]),
            sink_locus=str(ch["sink_locus"]),
            channel=str(ch["channel"]),
            capacity=ch.get("capacity", "0/1"),
            initial_reserve=ch.get("initial_reserve", "0/1"),
            floor=ch.get("floor", "0/1"),
        )
        for ch in obj_raw.get("support_channels", ())
    )
    obj = ObservableObject(
        object_id=str(obj_raw["object_id"]),
        domain=str(obj_raw.get("domain", "general")),
        state=u_state,
        stratum=str(obj_raw.get("stratum", clean.get("stratum", "S1"))),
        observation_family=obs_fam,
        support_channels=sup_chs,
        loci_strata=loci_strata,
        loci_unmapped=frozenset(loci_unmapped),
        loci_anchors=loci_anchors,
        unmapped_slots=tuple(obj_raw.get("unmapped_slots", ())),
        normative_offers=tuple(obj_raw.get("normative_offers", ())),
        isolated_readings=tuple(obj_raw.get("isolated_readings", ())),
        lean_anchors=tuple(clean.get("lean_anchors", ())),
    )
    tracer = ObjectTracer(
        obj,
        trace_id=clean.get("trace_id"),
        source_mode=str(clean.get("source_mode", "object_tracer")),
        normative_offer_active=bool(clean.get("normative_offer_active", False)),
    )
    for st in clean.get("steps", ()):
        if st.get("action") == "widen_interface" and isinstance(st.get("new_obs"), Mapping):
            no = st["new_obs"]
            tracer.widen_interface(
                ObservationSpec(
                    obs_id=str(no["obs_id"]),
                    observer_locus=str(no["observer_locus"]),
                    observed_locus=str(no["observed_locus"]),
                    projected_keys=tuple(no.get("projected_keys", ())),
                    quotient_map_id=str(no.get("quotient_map_id", no["obs_id"])),
                    stratum=str(no.get("stratum", "S1")),
                    lean_anchors=tuple(no.get("lean_anchors", ())),
                ),
                world_states=st.get("world_states"),
                var_taints=st.get("var_taints"),
                inflow=st.get("inflow"),
                outflow=st.get("outflow"),
            )
        else:
            step_cpls = (
                tuple(
                    Coupling(
                        observer_locus=str(c.get("observer", c.get("observer_locus"))),
                        observed_locus=str(c.get("observed", c.get("observed_locus"))),
                        fiber_map=tuple((str(p[0]), p[1]) for p in c.get("fiber_map", ())),
                        disturbance=tuple((str(p[0]), p[1]) for p in c.get("disturbance", ())),
                    )
                    for c in st["couplings"]
                )
                if "couplings" in st
                else None
            )
            tracer.step(
                verb=str(st.get("verb", "observe")),
                mutated_loci=st.get("mutated_loci", ()),
                observed_locus=st.get("observed_locus"),
                coupled_loci=st.get("coupled_loci", ()),
                causal_edges=st.get("causal_edges", ()),
                claim_non_disturbance=bool(st.get("claim_non_disturbance", False)),
                couplings=step_cpls,
                channel_deltas=st.get("channel_deltas"),
                inflow=st.get("inflow"),
                outflow=st.get("outflow"),
                reserve_after=st.get("reserve_after"),
                floor=st.get("floor"),
                external_channels_open=st.get("external_channels_open"),
                self_replay_only=st.get("self_replay_only"),
                revocable_handoff=st.get("revocable_handoff"),
                viable_nodes=st.get("viable_nodes"),
                captured_basin=st.get("captured_basin"),
                claim_open_viability=bool(st.get("claim_open_viability", False)),
                world_states=st.get("world_states"),
                var_taints=st.get("var_taints"),
                step_stratum=st.get("step_stratum"),
                lean_anchors=st.get("lean_anchors"),
                unmapped_slots=st.get("unmapped_slots", ()),
                ker_pi_model_collision=st.get("ker_pi_model_collision"),
                equal_image_opposite_outcomes=st.get("equal_image_opposite_outcomes"),
                added_observables=st.get("added_observables", ()),
                state_label=st.get("state_label"),
            )
    return tracer.to_trace_envelope(
        verify_wasm=verify_wasm, repo_root=repo_root, node_bin=node_bin
    )


__all__ = [
    "OPEN_BOUNDARY_MARKER",
    "ObjectTracer",
    "ObservableObject",
    "ObservationSpec",
    "StepLedgerEntry",
    "StepLedgerEnvelope",
    "SupportChannelSpec",
    "VarTaintSpec",
    "WasmUnavailableError",
    "build_trace_from_spec",
    "load_online_monitor",
    "load_online_monitor_class",
    "trace_from_yu_prose",
]
