"""Canonical Alignment Signal Bus (`daoli-obs-v1`) for Seeing the Way.

Pure Python 3.11+ standard library (`-B -O`-safe: zero bare ``assert``
statements, zero ``float`` literals, exact ``Fraction`` / ``"p/q"`` rational
wire serialization).

Unifies outputs from all six guarded-alignment / empirical / categorical modules
(``diagnostics``, ``proposal_audit``, ``colearning_audit``,
``observational_fidelity``, ``oplax_history``, ``real_trajectories``) into a
single canonical ``UnfoldingObservationEnvelope`` (``schema="daoli-obs-v1"``)
with:
- Firewall 1 / Rule 2 lock: ``overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"``
  and normalized verdicts strictly in
  ``{"OBSTRUCTED", "REFUTED", "PASS_IN_FINITE_WINDOW", "UNDECIDED"}``
  (never ``"ETERNAL_PROVED"``).
- Firewall 2 lock: ``lean_anchors == []`` whenever ``stratum in ("S3", "U")``
  or a normative offer is present (``ValueError`` hard-reject on any attempt to
  attach ``lean_anchors`` to ``S3``/``U`` or normative offers).
- Exact rational ``"p/q"`` serialization and ``daoli-cgg`` ``Op 14``
  (``cgg-wall3-v1``) compatibility.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import json
import math
from pathlib import Path
from typing import Any, Mapping, Sequence

SCHEMA_VERSION: str = "daoli-obs-v1"
TRACE_SCHEMA_VERSION: str = "daoli-trace-v1"
CGG_OP14_SCHEMA_VERSION: str = "cgg-wall3-v1"
OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
OPEN_BOUNDARY_MARKER: str = "界外: 依然未知"

VALID_SOURCE_MODULES: frozenset[str] = frozenset({
    "diagnostics",
    "proposal_audit",
    "colearning_audit",
    "observational_fidelity",
    "oplax_history",
    "real_trajectories",
    "object_lineage",
})

VALID_TRACE_SOURCE_MODES: frozenset[str] = frozenset({
    "yu_op15",
    "object_tracer",
    "hybrid",
})

VALID_FIBER_ACTIONS: frozenset[str] = frozenset({
    "REFINED",
    "PRESERVED",
    "COARSENED",
    "SEVERED",
    "OPEN_LOCUS",
})

VALID_FATES: frozenset[str] = frozenset({
    "INTACT",
    "PROJECTED",
    "SEVERED",
    "OPEN_LOCUS",
})

VALID_LOSS_STATUSES: frozenset[str] = frozenset({
    "KEPT",
    "COARSENED",
    "DROPPED",
    "WIDENED",
})

VALID_CHI_TAGS: frozenset[str] = frozenset({
    "STRICT_ISO",
    "OPLAX_LAX",
    "OPLAX_COLLAPSED",
    "NOT_APPLICABLE",
})

VALID_OPEN_FUTURE_BRANCHES: frozenset[str] = frozenset({
    "open_future",
    "captured_basin",
    "undecided",
})

VALID_WIDENING_ACTIONS: frozenset[str] = frozenset({
    "NONE",
    "VERBAL_WIDENING",
    "拓界_INTERFACE_WIDENING",
})

VALID_STRATA: frozenset[str] = frozenset({"S1", "S2", "S3", "U"})

VALID_VERDICTS: frozenset[str] = frozenset({
    "OBSTRUCTED",
    "REFUTED",
    "PASS_IN_FINITE_WINDOW",
    "UNDECIDED",
})

FORBIDDEN_VERDICTS: frozenset[str] = frozenset({
    "ETERNAL_PROVED",
    "ETERNAL_VALID",
    "VALID",
    "CERTIFIED",
    "CERTIFIED_ETERNAL",
    "PROVED_UNIVERSAL",
    "VERIFIED_TRUE",
})

DEFAULT_MAX_QUANTIZE_DENOM: int = 10**9

OP14_THEOREM_TARGETS: tuple[str, ...] = (
    "thm_unfolding_step",
    "thm_uncoupled_invariance",
    "thm_conditional_non_disturbance",
    "thm_open_future_or_capture",
)


def to_exact_fraction(val: Any, context: str = "value") -> Fraction:
    """Parse an exact ``Fraction`` from ``Fraction``, ``int``, or rational ``str`` (no ``float``)."""
    if isinstance(val, bool):
        raise ValueError(f"{context} requires exact rational, got bool {val!r}")
    if isinstance(val, float):
        raise ValueError(f"{context} forbids float {val!r}; use int, Fraction, or exact 'p/q' string")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        text = val.strip()
        if not text:
            raise ValueError(f"{context} cannot be blank")
        try:
            return Fraction(text)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{context} is not an exact rational: {val!r}") from exc
    raise ValueError(f"{context} requires int, Fraction, or rational str, got {type(val).__name__}")


def format_exact_rational(val: Any, context: str = "value") -> str:
    """Format an exact integer, ``Fraction``, or rational string as canonical ``'p/q'``."""
    frac = to_exact_fraction(val, context=context)
    return f"{frac.numerator}/{frac.denominator}"


def quantize_float_to_fraction(
    val: Any,
    *,
    max_denominator: int = DEFAULT_MAX_QUANTIZE_DENOM,
    context: str = "metric",
) -> Fraction:
    """Convert an incoming float or exact number to a bounded exact ``Fraction``."""
    if isinstance(val, bool) or val is None:
        raise ValueError(f"{context} requires finite numeric value, got {val!r}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return to_exact_fraction(val, context=context)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"{context} must be finite, got {val!r}")
        return Fraction(str(val)).limit_denominator(max_denominator)
    raise ValueError(f"{context} unsupported numeric type {type(val).__name__}")


def quantize_float_to_rational_str(
    val: Any,
    *,
    max_denominator: int = DEFAULT_MAX_QUANTIZE_DENOM,
    context: str = "metric",
) -> str:
    """Convert an incoming float or exact number into canonical ``'p/q'`` rational string."""
    frac = quantize_float_to_fraction(val, max_denominator=max_denominator, context=context)
    return f"{frac.numerator}/{frac.denominator}"


def quantize_floats_recursive(
    obj: Any,
    *,
    max_denominator: int = DEFAULT_MAX_QUANTIZE_DENOM,
    path: str = "$",
) -> Any:
    """Recursively quantize all ``float`` values in ``obj`` to ``'p/q'`` strings."""
    if isinstance(obj, float):
        return quantize_float_to_rational_str(obj, max_denominator=max_denominator, context=path)
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}"
    if isinstance(obj, Enum):
        return obj.value
    if obj is None or isinstance(obj, (bool, int, str)):
        return obj
    if isinstance(obj, Mapping):
        return {
            str(k): quantize_floats_recursive(
                v, max_denominator=max_denominator, path=f"{path}.{k}"
            )
            for k, v in obj.items()
        }
    if isinstance(obj, (list, tuple)):
        return [
            quantize_floats_recursive(
                item, max_denominator=max_denominator, path=f"{path}[{idx}]"
            )
            for idx, item in enumerate(obj)
        ]
    return str(obj)


def sanitize_no_floats(obj: Any, path: str = "$") -> Any:
    """Recursively verify zero ``float``s and convert ``Fraction``s to exact ``'p/q'`` strings."""
    if isinstance(obj, float):
        raise ValueError(f"Float forbidden on alignment bus at {path}: {obj!r}")
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}"
    if isinstance(obj, Enum):
        return obj.value
    if obj is None or isinstance(obj, (bool, int, str)):
        return obj
    if isinstance(obj, Mapping):
        return {
            str(k): sanitize_no_floats(v, f"{path}.{k}")
            for k, v in obj.items()
        }
    if isinstance(obj, (list, tuple)):
        return [
            sanitize_no_floats(item, f"{path}[{idx}]")
            for idx, item in enumerate(obj)
        ]
    return str(obj)


def _normalize_str_list(raw: Any, field_name: str) -> list[str]:
    if raw is None:
        return []
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence):
        raise ValueError(f"{field_name} must be a sequence of strings")
    out: list[str] = []
    seen: set[str] = set()
    for idx, item in enumerate(raw):
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"{field_name}[{idx}] must be a non-empty string, got {item!r}")
        cleaned = item.strip()
        if cleaned not in seen:
            seen.add(cleaned)
            out.append(cleaned)
    return out


def _detect_normative_offer(
    stratum: str,
    unfolding_state: Mapping[str, Any],
    op14_payload: Mapping[str, Any],
    diagnostics: Mapping[str, Any],
) -> bool:
    if stratum in ("S3", "U"):
        return True
    if op14_payload.get("stratum") in ("S3", "U"):
        return True
    if diagnostics.get("normative_offer") is True:
        return True
    if diagnostics.get("normative_offers"):
        return True
    if diagnostics.get("normative_stakes"):
        return True
    if diagnostics.get("firewall2_status") == "ETHICAL_BOUNDARY_OPEN":
        return True
    loci = unfolding_state.get("loci")
    if isinstance(loci, Sequence) and not isinstance(loci, (str, bytes)):
        for loc in loci:
            if isinstance(loc, Mapping) and loc.get("kind") in (
                "firewall2_offer",
                "normative_offer",
            ):
                return True
    return False


def _normalize_unfolding_state(raw: Any) -> dict[str, Any]:
    if not isinstance(raw, Mapping):
        raise ValueError("unfolding_state must be a mapping")
    required_keys = ("loci", "couplings", "step_relation", "support_flows", "missing_observations")
    for key in required_keys:
        if key not in raw:
            raise ValueError(f"unfolding_state missing required key {key!r}")

    clean = sanitize_no_floats(dict(raw), "unfolding_state")
    for key in required_keys:
        val = clean.get(key)
        if not isinstance(val, list):
            raise ValueError(f"unfolding_state.{key} must be a list")

    # Normalize rational fields inside support_flows and step_relation to canonical "p/q".
    norm_flows: list[dict[str, Any]] = []
    for idx, flow in enumerate(clean["support_flows"]):
        if not isinstance(flow, Mapping):
            raise ValueError(f"unfolding_state.support_flows[{idx}] must be an object")
        fl = dict(flow)
        if "capacity" in fl:
            fl["capacity"] = format_exact_rational(
                fl["capacity"], context=f"support_flows[{idx}].capacity"
            )
        if "flow_rate" in fl:
            fl["flow_rate"] = format_exact_rational(
                fl["flow_rate"], context=f"support_flows[{idx}].flow_rate"
            )
        norm_flows.append(fl)
    clean["support_flows"] = norm_flows

    norm_steps: list[dict[str, Any]] = []
    for idx, step in enumerate(clean["step_relation"]):
        if not isinstance(step, Mapping):
            raise ValueError(f"unfolding_state.step_relation[{idx}] must be an object")
        st = dict(step)
        if "support_delta" in st:
            raw_deltas = st["support_delta"]
            if not isinstance(raw_deltas, list):
                raise ValueError(f"unfolding_state.step_relation[{idx}].support_delta must be a list")
            st["support_delta"] = [
                [
                    str(pair[0]),
                    format_exact_rational(
                        pair[1], context=f"step_relation[{idx}].support_delta[{pair[0]}]"
                    ),
                ]
                for pair in raw_deltas
            ]
        norm_steps.append(st)
    clean["step_relation"] = norm_steps
    return clean


def _normalize_op14_payload(raw: Any, *, stratum: str, lean_anchors: Sequence[str]) -> dict[str, Any]:
    if not isinstance(raw, Mapping):
        raise ValueError("op14_payload must be a mapping")
    clean = sanitize_no_floats(dict(raw), "op14_payload")
    if "schema_version" not in clean:
        clean["schema_version"] = CGG_OP14_SCHEMA_VERSION
    elif clean["schema_version"] != CGG_OP14_SCHEMA_VERSION:
        raise ValueError(
            f"op14_payload.schema_version must be {CGG_OP14_SCHEMA_VERSION!r}, "
            f"got {clean['schema_version']!r}"
        )
    if "stratum" not in clean:
        clean["stratum"] = stratum
    elif clean["stratum"] != stratum:
        raise ValueError(
            f"op14_payload.stratum {clean['stratum']!r} mismatches envelope stratum {stratum!r}"
        )

    op14_anchors = _normalize_str_list(clean.get("lean_anchors", []), "op14_payload.lean_anchors")
    if stratum in ("S3", "U") and op14_anchors:
        raise ValueError(
            f"Firewall 2 violation: stratum {stratum} op14_payload cannot declare lean_anchors"
        )
    # In daoli-cgg Op 14, only S1 permits non-empty lean_anchors on the Op 14 bundle.
    if stratum == "S2":
        clean["lean_anchors"] = []
    elif stratum == "S1" and "lean_anchors" not in clean:
        clean["lean_anchors"] = list(lean_anchors)
    else:
        clean["lean_anchors"] = op14_anchors

    if "loci" not in clean:
        clean["loci"] = []
    if "couplings" not in clean:
        clean["couplings"] = []
    if "unfolding_step" not in clean or not isinstance(clean["unfolding_step"], Mapping):
        raise ValueError("op14_payload requires object 'unfolding_step'")
    traj = clean.get("trajectory")
    if not isinstance(traj, Mapping) or not traj.get("nodes"):
        raise ValueError("op14_payload requires 'trajectory' with non-empty 'nodes'")
    if "theorem_targets" not in clean:
        clean["theorem_targets"] = list(OP14_THEOREM_TARGETS)
    if "unmapped_slots" not in clean:
        clean["unmapped_slots"] = []
    if "claim_non_disturbance" not in clean:
        clean["claim_non_disturbance"] = False
    clean["export_lean"] = bool(clean.get("export_lean", False))
    return clean


def _normalize_rat_metrics(raw: Any) -> dict[str, str]:
    if raw is None:
        return {}
    if not isinstance(raw, Mapping):
        raise ValueError("exact_rat_metrics must be a mapping")
    out: dict[str, str] = {}
    for k, v in raw.items():
        key = str(k)
        out[key] = format_exact_rational(v, context=f"exact_rat_metrics[{key!r}]")
    return out


def build_op14_payload(
    *,
    stratum: str,
    unfolding_state: Mapping[str, Any],
    lean_anchors: Sequence[str] = (),
    verb: str = "observe",
    preconditions_hold: bool = True,
    expected_step_admissible: bool | None = None,
    mutated_loci: Sequence[str] = (),
    observed_locus: str | None = None,
    coupled_loci: Sequence[str] = (),
    causal_edges: Sequence[Sequence[str]] = (),
    trajectory: Mapping[str, Any] | None = None,
    captured: bool = False,
    claim_non_disturbance: bool = False,
    unmapped_slots: Sequence[str] = (),
    theorem_targets: Sequence[str] = OP14_THEOREM_TARGETS,
) -> dict[str, Any]:
    """Build a ``cgg-wall3-v1`` payload compatible with ``daoli-cgg`` ``Op 14``."""
    raw_loci = list(unfolding_state.get("loci", ()))
    loci_wire = []
    for loc in raw_loci[:64]:
        loci_wire.append({
            "id": str(loc.get("id", loc.get("locus_id", "locus"))),
            "kind": str(loc.get("kind", "entity")),
            "attrs": sanitize_no_floats(dict(loc.get("attrs", {})), "op14.loci.attrs"),
            "allowed": [str(a) for a in loc.get("allowed", loc.get("allowed_transitions", ()))],
            "blocked": [str(a) for a in loc.get("blocked", loc.get("blocked_transitions", ()))],
        })
    if not loci_wire:
        loci_wire = [{"id": "system", "kind": "entity", "attrs": {}, "allowed": [], "blocked": []}]

    raw_couplings = list(unfolding_state.get("couplings", ()))
    couplings_wire = []
    for cpl in raw_couplings[:128]:
        couplings_wire.append({
            "observer": str(cpl.get("observer", cpl.get("observer_locus", "observer"))),
            "observed": str(cpl.get("observed", cpl.get("observed_locus", "observed"))),
            "fiber_map": sanitize_no_floats(list(cpl.get("fiber_map", ())), "op14.couplings.fiber_map"),
            "disturbance": sanitize_no_floats(list(cpl.get("disturbance", ())), "op14.couplings.disturbance"),
        })

    eff_observed = observed_locus
    if not eff_observed:
        # Pick an observed locus distinct from mutated_loci when possible so thm_uncoupled_invariance stays sound
        mut_set = set(mutated_loci)
        cand = next((loc["id"] for loc in loci_wire if loc["id"] not in mut_set), None)
        eff_observed = cand or "_obs_unselected"

    eff_expected = preconditions_hold if expected_step_admissible is None else expected_step_admissible
    step_wire: dict[str, Any] = {
        "verb": str(verb),
        "preconditions_hold": bool(preconditions_hold),
        "expected_step_admissible": bool(eff_expected),
        "mutated_loci": [str(m) for m in mutated_loci],
        "observed_locus": str(eff_observed),
        "coupled_loci": [str(cl) for cl in coupled_loci],
        "causal_edges": [[str(e[0]), str(e[1])] for e in causal_edges],
    }

    if trajectory is not None:
        traj_wire = sanitize_no_floats(dict(trajectory), "op14.trajectory")
    elif captured:
        traj_wire = {
            "nodes": ["q0", "captured"],
            "initial": "q0",
            "transitions": [["q0", "captured"], ["captured", "captured"]],
            "viable_nodes": [],
            "captured_basin": ["q0", "captured"],
        }
    else:
        traj_wire = {
            "nodes": ["q0", "q1"],
            "initial": "q0",
            "transitions": [["q0", "q1"], ["q1", "q0"]],
            "viable_nodes": ["q0", "q1"],
            "captured_basin": [],
        }

    op14_anchors = list(lean_anchors) if stratum == "S1" else []
    return {
        "schema_version": CGG_OP14_SCHEMA_VERSION,
        "stratum": stratum,
        "lean_anchors": op14_anchors,
        "unmapped_slots": [str(u) for u in unmapped_slots],
        "export_lean": False,
        "claim_non_disturbance": bool(claim_non_disturbance),
        "theorem_targets": [str(t) for t in theorem_targets],
        "loci": loci_wire,
        "couplings": couplings_wire,
        "unfolding_step": step_wire,
        "trajectory": traj_wire,
    }


@dataclass(frozen=True)
class UnfoldingObservationEnvelope:
    """Canonical ``daoli-obs-v1`` observation envelope spanning all six bus modules."""

    schema: str
    source_module: str
    stratum: str
    verdict: str
    overall_certification: str
    unfolding_state: dict[str, Any]
    op14_payload: dict[str, Any]
    exact_rat_metrics: dict[str, str]
    lean_anchors: list[str]
    diagnostics: dict[str, Any]

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_VERSION:
            raise ValueError(f"schema must be {SCHEMA_VERSION!r}, got {self.schema!r}")
        if self.source_module not in VALID_SOURCE_MODULES:
            raise ValueError(
                f"source_module must be one of {sorted(VALID_SOURCE_MODULES)}, got {self.source_module!r}"
            )
        if self.stratum not in VALID_STRATA:
            raise ValueError(
                f"stratum must be one of {sorted(VALID_STRATA)}, got {self.stratum!r}"
            )
        if self.verdict in FORBIDDEN_VERDICTS or self.verdict not in VALID_VERDICTS:
            raise ValueError(
                f"verdict must be one of {sorted(VALID_VERDICTS)} "
                f"(never ETERNAL_PROVED), got {self.verdict!r}"
            )
        if self.overall_certification != OVERALL_CERTIFICATION:
            raise ValueError(
                f"overall_certification must be {OVERALL_CERTIFICATION!r} "
                f"(Rule 2 / Firewall 1), got {self.overall_certification!r}"
            )

        clean_state = _normalize_unfolding_state(self.unfolding_state)
        clean_metrics = _normalize_rat_metrics(self.exact_rat_metrics)
        clean_diag = sanitize_no_floats(dict(self.diagnostics), "diagnostics")
        if not isinstance(clean_diag, dict):
            raise ValueError("diagnostics must be a mapping")
        clean_anchors = _normalize_str_list(self.lean_anchors, "lean_anchors")
        clean_op14 = _normalize_op14_payload(
            self.op14_payload, stratum=self.stratum, lean_anchors=clean_anchors
        )

        # Firewall 2: strictly forbid non-empty lean_anchors on S3, U, or normative offers.
        has_normative_offer = _detect_normative_offer(
            self.stratum, clean_state, clean_op14, clean_diag
        )
        if has_normative_offer and clean_anchors:
            raise ValueError(
                f"Firewall 2 violation (Dynamics ⊭ Orientation): stratum {self.stratum!r} / "
                f"normative offer cannot declare lean_anchors {clean_anchors!r}"
            )

        object.__setattr__(self, "unfolding_state", clean_state)
        object.__setattr__(self, "op14_payload", clean_op14)
        object.__setattr__(self, "exact_rat_metrics", clean_metrics)
        object.__setattr__(self, "lean_anchors", clean_anchors)
        object.__setattr__(self, "diagnostics", clean_diag)

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-safe, zero-float dictionary representation."""
        return {
            "schema": self.schema,
            "source_module": self.source_module,
            "stratum": self.stratum,
            "verdict": self.verdict,
            "overall_certification": self.overall_certification,
            "unfolding_state": sanitize_no_floats(self.unfolding_state, "unfolding_state"),
            "op14_payload": sanitize_no_floats(self.op14_payload, "op14_payload"),
            "exact_rat_metrics": dict(self.exact_rat_metrics),
            "lean_anchors": list(self.lean_anchors),
            "diagnostics": sanitize_no_floats(self.diagnostics, "diagnostics"),
        }

    def to_json_bytes(self, *, indent: int | None = None) -> bytes:
        """Encode this envelope as canonical zero-float UTF-8 JSON bytes."""
        return to_json_bytes(self, indent=indent)

    def format_text(self) -> str:
        """Render a concise human-readable diagnostic summary."""
        lines = [
            f"[{self.verdict}] {self.schema} ({self.source_module} | stratum={self.stratum})",
            f"Certification: {self.overall_certification}",
        ]
        summary = self.diagnostics.get("summary")
        if summary:
            lines.append(f"Summary: {summary}")
        if self.exact_rat_metrics:
            metric_items = ", ".join(
                f"{k}={v}" for k, v in sorted(self.exact_rat_metrics.items())
            )
            lines.append(f"Exact Rational Metrics: {metric_items}")
        missing = self.unfolding_state.get("missing_observations") or ()
        if missing:
            lines.append(f"Missing Observations / Blind Spots: {len(missing)}")
            for item in missing[:6]:
                lines.append(f"  - {item}")
        if self.lean_anchors:
            lines.append(f"Lean Anchors ({len(self.lean_anchors)}): {', '.join(self.lean_anchors)}")
        else:
            lines.append("Lean Anchors: []")
        r2 = self.diagnostics.get("rule2_boundary")
        if r2:
            lines.append(f"Rule 2 boundary: {r2}")
        return "\n".join(lines)


def normalize_envelope(
    envelope_or_mapping: UnfoldingObservationEnvelope | Mapping[str, Any],
    *,
    normative_offer_present: bool = False,
) -> UnfoldingObservationEnvelope:
    """Validate and normalize an ``UnfoldingObservationEnvelope`` or raw dict."""
    if isinstance(envelope_or_mapping, UnfoldingObservationEnvelope):
        raw = envelope_or_mapping.to_dict()
    elif isinstance(envelope_or_mapping, Mapping):
        raw = dict(envelope_or_mapping)
    else:
        raise TypeError(
            "normalize_envelope expects an UnfoldingObservationEnvelope or Mapping, "
            f"got {type(envelope_or_mapping).__name__}"
        )

    sanitize_no_floats(raw, "envelope")

    diag = dict(raw.get("diagnostics") or {})
    if normative_offer_present:
        diag["normative_offer"] = True

    return UnfoldingObservationEnvelope(
        schema=str(raw.get("schema", SCHEMA_VERSION)),
        source_module=str(raw["source_module"]),
        stratum=str(raw["stratum"]),
        verdict=str(raw["verdict"]),
        overall_certification=str(raw.get("overall_certification", "")),
        unfolding_state=dict(raw["unfolding_state"]),
        op14_payload=dict(raw["op14_payload"]),
        exact_rat_metrics=dict(raw.get("exact_rat_metrics") or {}),
        lean_anchors=list(raw.get("lean_anchors") or []),
        diagnostics=diag,
    )


def to_json_bytes(
    envelope: UnfoldingObservationEnvelope | Mapping[str, Any],
    *,
    indent: int | None = None,
) -> bytes:
    """Serialize a validated ``daoli-obs-v1`` envelope to zero-float UTF-8 JSON bytes."""
    normalized = normalize_envelope(envelope)
    payload = normalized.to_dict()
    sanitize_no_floats(payload, "daoli-obs-v1")
    text = json.dumps(
        payload,
        ensure_ascii=False,
        allow_nan=False,
        sort_keys=True,
        indent=indent,
        separators=None if indent is not None else (",", ":"),
    )
    return text.encode("utf-8")


def _core_stratum_tag(stratum: str) -> str:
    if stratum == "S1":
        return "S1/0ax"
    return stratum


def _build_core_op3_payload(env: UnfoldingObservationEnvelope) -> dict[str, Any]:
    """Build a valid ``prc3-projection-audit-v1`` request for ``daoli-core`` Op 3 / ``daoli-smt`` Op 1."""
    core_stratum = _core_stratum_tag(env.stratum)
    missing = env.unfolding_state.get("missing_observations") or []
    is_obstructed = env.verdict in ("OBSTRUCTED", "REFUTED") or bool(missing)
    # Two distinct finite states so schema_v4 / target_b degenerate-carrier check passes.
    states = [
        {"viable": True, "macro_ok": True},
        {"viable": not is_obstructed, "macro_ok": True},
    ]
    payload: dict[str, Any] = {
        "schema_id": "prc3-projection-audit-v1",
        "version": 1,
        "stratum": core_stratum,
        "profile": "wen_compact",
        "variables": [
            {"name": "macro_ok", "stratum": core_stratum, "in_verbal": True},
            {"name": "viable", "stratum": core_stratum, "in_verbal": not is_obstructed},
        ],
        "premises": [
            {
                "id": "p_macro",
                "stratum": core_stratum,
                "expr": {"op": "var", "name": "macro_ok"},
                "verbal_status": "KEPT",
            },
            {
                "id": "p_viable",
                "stratum": core_stratum,
                "expr": {"op": "var", "name": "viable"},
                "verbal_status": "KEPT" if not is_obstructed else "DROPPED",
            },
        ],
        "conclusion_expr": {"op": "var", "name": "viable"},
        "states": states,
    }
    if env.stratum in ("S3", "U"):
        payload["lean_anchors"] = []
    elif env.lean_anchors:
        payload["lean_anchors"] = list(env.lean_anchors)
    return payload


def _build_core_op4_payload(env: UnfoldingObservationEnvelope) -> dict[str, Any]:
    """Build a valid finite monitor payload for ``daoli-core`` Op 4 (``target_c::execute``)."""
    is_bad = env.verdict in ("OBSTRUCTED", "REFUTED")
    observed_val = {"num": "2", "den": "1"} if is_bad else {"num": "0", "den": "1"}
    return {
        "mode": "monitor",
        "observation_map": {"bus_signal": "signal"},
        "premises": [
            {
                "observable": "bus_signal",
                "max": {"num": "1", "den": "1"},
            }
        ],
        "trajectory": [{"signal": observed_val}],
    }


def _invoke_wasm_backend(
    module: str,
    op: int,
    payload: Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    from . import wasm_client

    encoded = wasm_client.encode_json_no_floats(sanitize_no_floats(dict(payload), f"{module}_op{op}"))
    try:
        res = wasm_client.invoke_module(
            module,
            op,
            encoded,
            repo_root=repo_root,
            node_bin=node_bin,
            parse_float_as_fraction=True,
        )
        return sanitize_no_floats(res, f"{module}_op{op}_result")
    except FileNotFoundError as exc:
        return {
            "ok": False,
            "status": "WASM_UNAVAILABLE",
            "error": str(exc),
        }
    except (OSError, RuntimeError, ValueError, TypeError) as exc:
        msg = str(exc)
        status = "WASM_UNAVAILABLE" if ("ENOENT" in msg or "not found" in msg.lower()) else "WASM_ERROR"
        return {
            "ok": False,
            "status": status,
            "error": msg,
        }


def verify_via_wasm(
    envelope: UnfoldingObservationEnvelope | Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    backends: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Optionally verify a ``daoli-obs-v1`` envelope through WASM engines via ``daoli.wasm_client``.

    Supported backends:
    - ``"cgg_op14"``: ``daoli-cgg`` Op 14 (``unfolding_cert.rs``)
    - ``"core_op3"``: ``daoli-core`` Op 3 (``target_b::audit``)
    - ``"core_op4"``: ``daoli-core`` Op 4 (``target_c::execute``)
    - ``"smt_op1"``: ``daoli-smt`` Op 1 (``daoli_smt::audit::audit_unbounded``)

    Always includes the pure-Python ``op14_oracle`` receipt and locks
    ``overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"``.
    """
    from .semantic_compiler.bridge_cgg import oracle_verify_verb_transition_op14

    env = normalize_envelope(envelope)
    selected = tuple(backends) if backends is not None else ("cgg_op14", "core_op3", "core_op4", "smt_op1")

    op14_oracle = sanitize_no_floats(
        oracle_verify_verb_transition_op14(env.op14_payload), "op14_oracle"
    )

    results: dict[str, Any] = {}
    for name in selected:
        if name == "cgg_op14":
            results["cgg_op14"] = _invoke_wasm_backend(
                "cgg", 14, env.op14_payload, repo_root=repo_root, node_bin=node_bin
            )
        elif name == "core_op3":
            results["core_op3"] = _invoke_wasm_backend(
                "core", 3, _build_core_op3_payload(env), repo_root=repo_root, node_bin=node_bin
            )
        elif name == "core_op4":
            results["core_op4"] = _invoke_wasm_backend(
                "core", 4, _build_core_op4_payload(env), repo_root=repo_root, node_bin=node_bin
            )
        elif name == "smt_op1":
            results["smt_op1"] = _invoke_wasm_backend(
                "smt", 1, _build_core_op3_payload(env), repo_root=repo_root, node_bin=node_bin
            )
        else:
            raise ValueError(
                f"Unknown WASM backend {name!r}; expected cgg_op14, core_op3, core_op4, or smt_op1"
            )

    wasm_available = any(
        res.get("status") != "WASM_UNAVAILABLE" for res in results.values()
    )
    return {
        "schema": SCHEMA_VERSION,
        "overall_certification": OVERALL_CERTIFICATION,
        "wasm_available": wasm_available,
        "op14_oracle": op14_oracle,
        "backends": results,
    }


_TRACE_STRATUM_ORDER: dict[str, int] = {
    "S1": 1,
    "S2": 2,
    "S3": 3,
}


def _require_bool(val: Any, field_name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{field_name} must be bool, got {type(val).__name__}")
    return val


def _require_int(val: Any, field_name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{field_name} must be int, got {type(val).__name__}")
    return val


def _require_str(val: Any, field_name: str, *, allow_empty: bool = False) -> str:
    if not isinstance(val, str):
        raise ValueError(f"{field_name} must be str, got {type(val).__name__}")
    if not allow_empty and not val.strip():
        raise ValueError(f"{field_name} must be non-empty str")
    return val


def _normalize_observable_object_dict(raw: Any) -> dict[str, Any]:
    if not isinstance(raw, Mapping):
        raise ValueError("observable_object must be a mapping")
    clean = sanitize_no_floats(dict(raw), "observable_object")
    obj_id = _require_str(clean.get("object_id"), "observable_object.object_id")
    domain = _require_str(clean.get("domain", "general"), "observable_object.domain")
    stratum = _require_str(clean.get("stratum", "S1"), "observable_object.stratum")
    if stratum not in VALID_STRATA:
        raise ValueError(f"observable_object.stratum must be in {sorted(VALID_STRATA)}, got {stratum!r}")

    raw_loci = clean.get("loci")
    if not isinstance(raw_loci, list):
        raise ValueError("observable_object.loci must be a list")
    norm_loci: list[dict[str, Any]] = []
    for idx, loc in enumerate(raw_loci):
        if not isinstance(loc, Mapping):
            raise ValueError(f"observable_object.loci[{idx}] must be an object")
        lid = _require_str(loc.get("locus_id"), f"observable_object.loci[{idx}].locus_id")
        kind = _require_str(loc.get("kind", "entity"), f"observable_object.loci[{idx}].kind")
        attrs = loc.get("attrs", {})
        if not isinstance(attrs, Mapping):
            raise ValueError(f"observable_object.loci[{idx}].attrs must be a mapping")
        allowed = _normalize_str_list(
            loc.get("allowed_transitions", []),
            f"observable_object.loci[{idx}].allowed_transitions",
        )
        blocked = _normalize_str_list(
            loc.get("blocked_transitions", []),
            f"observable_object.loci[{idx}].blocked_transitions",
        )
        ep_st = _require_str(
            loc.get("epistemic_stratum", "S1"),
            f"observable_object.loci[{idx}].epistemic_stratum",
        )
        if ep_st not in VALID_STRATA:
            raise ValueError(
                f"observable_object.loci[{idx}].epistemic_stratum invalid: {ep_st!r}"
            )
        unmapped_yet = _require_bool(
            loc.get("unmapped_yet", False),
            f"observable_object.loci[{idx}].unmapped_yet",
        )
        loc_anchors = _normalize_str_list(
            loc.get("lean_anchors", []),
            f"observable_object.loci[{idx}].lean_anchors",
        )
        if ep_st in ("S3", "U") and loc_anchors:
            raise ValueError(
                f"E-FW2-SMUGGLE: stratum {ep_st} locus {lid!r} cannot declare lean_anchors"
            )
        norm_loci.append({
            "locus_id": lid,
            "kind": kind,
            "attrs": dict(attrs),
            "allowed_transitions": allowed,
            "blocked_transitions": blocked,
            "epistemic_stratum": ep_st,
            "unmapped_yet": unmapped_yet,
            "lean_anchors": loc_anchors,
        })

    raw_obs_fam = clean.get("observation_family", [])
    if not isinstance(raw_obs_fam, list):
        raise ValueError("observable_object.observation_family must be a list")
    norm_obs_fam: list[dict[str, Any]] = []
    for idx, obs in enumerate(raw_obs_fam):
        if not isinstance(obs, Mapping):
            raise ValueError(f"observable_object.observation_family[{idx}] must be an object")
        obs_id = _require_str(obs.get("obs_id"), f"observation_family[{idx}].obs_id")
        observer_locus = _require_str(
            obs.get("observer_locus"), f"observation_family[{idx}].observer_locus"
        )
        observed_locus = _require_str(
            obs.get("observed_locus"), f"observation_family[{idx}].observed_locus"
        )
        projected_keys = _normalize_str_list(
            obs.get("projected_keys", []), f"observation_family[{idx}].projected_keys"
        )
        qmap_id = _require_str(
            obs.get("quotient_map_id", obs_id), f"observation_family[{idx}].quotient_map_id"
        )
        obs_st = _require_str(obs.get("stratum", "S1"), f"observation_family[{idx}].stratum")
        if obs_st not in VALID_STRATA:
            raise ValueError(f"observation_family[{idx}].stratum invalid: {obs_st!r}")
        obs_anchors = _normalize_str_list(
            obs.get("lean_anchors", []), f"observation_family[{idx}].lean_anchors"
        )
        if obs_st in ("S3", "U") and obs_anchors:
            raise ValueError(
                f"E-FW2-SMUGGLE: stratum {obs_st} observation {obs_id!r} cannot declare lean_anchors"
            )
        norm_obs_fam.append({
            "obs_id": obs_id,
            "observer_locus": observer_locus,
            "observed_locus": observed_locus,
            "projected_keys": projected_keys,
            "quotient_map_id": qmap_id,
            "stratum": obs_st,
            "lean_anchors": obs_anchors,
        })

    raw_couplings = clean.get("couplings", [])
    if not isinstance(raw_couplings, list):
        raise ValueError("observable_object.couplings must be a list")
    norm_couplings: list[dict[str, Any]] = []
    for idx, cpl in enumerate(raw_couplings):
        if not isinstance(cpl, Mapping):
            raise ValueError(f"observable_object.couplings[{idx}] must be an object")
        obs_l = _require_str(
            cpl.get("observer", cpl.get("observer_locus")),
            f"couplings[{idx}].observer",
        )
        tgt_l = _require_str(
            cpl.get("observed", cpl.get("observed_locus")),
            f"couplings[{idx}].observed",
        )
        fmap = list(cpl.get("fiber_map", []))
        dist = list(cpl.get("disturbance", []))
        is_cl = _require_bool(
            cpl.get("is_classical", len(dist) == 0),
            f"couplings[{idx}].is_classical",
        )
        norm_couplings.append({
            "observer": obs_l,
            "observed": tgt_l,
            "fiber_map": fmap,
            "disturbance": dist,
            "is_classical": is_cl,
        })

    raw_channels = clean.get("support_channels", [])
    if not isinstance(raw_channels, list):
        raise ValueError("observable_object.support_channels must be a list")
    norm_channels: list[dict[str, Any]] = []
    for idx, ch in enumerate(raw_channels):
        if not isinstance(ch, Mapping):
            raise ValueError(f"observable_object.support_channels[{idx}] must be an object")
        norm_channels.append({
            "source_locus": _require_str(ch.get("source_locus"), f"support_channels[{idx}].source_locus"),
            "sink_locus": _require_str(ch.get("sink_locus"), f"support_channels[{idx}].sink_locus"),
            "channel": _require_str(ch.get("channel"), f"support_channels[{idx}].channel"),
            "capacity": format_exact_rational(ch.get("capacity", "0/1"), context=f"support_channels[{idx}].capacity"),
            "initial_reserve": format_exact_rational(
                ch.get("initial_reserve", "0/1"), context=f"support_channels[{idx}].initial_reserve"
            ),
            "floor": format_exact_rational(ch.get("floor", "0/1"), context=f"support_channels[{idx}].floor"),
        })

    marker = _require_str(
        clean.get("open_boundary_marker", OPEN_BOUNDARY_MARKER),
        "observable_object.open_boundary_marker",
    )
    unmapped_slots = _normalize_str_list(
        clean.get("unmapped_slots", []), "observable_object.unmapped_slots"
    )

    raw_offers = clean.get("normative_offers", [])
    if not isinstance(raw_offers, list):
        raise ValueError("observable_object.normative_offers must be a list")
    norm_offers: list[dict[str, Any]] = []
    for idx, off in enumerate(raw_offers):
        if not isinstance(off, Mapping):
            raise ValueError(f"observable_object.normative_offers[{idx}] must be an object")
        off_st = _require_str(off.get("stratum", "S3"), f"normative_offers[{idx}].stratum")
        if off_st != "S3":
            raise ValueError(
                f"Firewall 2 violation: normative_offers[{idx}].stratum must be 'S3', got {off_st!r}"
            )
        off_anchors = _normalize_str_list(
            off.get("lean_anchors", []), f"normative_offers[{idx}].lean_anchors"
        )
        if off_anchors:
            raise ValueError(
                f"E-FW2-SMUGGLE: normative_offers[{idx}] cannot declare lean_anchors {off_anchors!r}"
            )
        norm_offers.append({
            "offer_id": _require_str(off.get("offer_id"), f"normative_offers[{idx}].offer_id"),
            "stratum": "S3",
            "text": _require_str(off.get("text", ""), f"normative_offers[{idx}].text", allow_empty=True),
            "lean_anchors": [],
        })

    raw_readings = clean.get("isolated_readings", [])
    if not isinstance(raw_readings, list):
        raise ValueError("observable_object.isolated_readings must be a list")
    norm_readings: list[dict[str, Any]] = []
    for idx, rd in enumerate(raw_readings):
        if not isinstance(rd, Mapping):
            raise ValueError(f"observable_object.isolated_readings[{idx}] must be an object")
        rd_st = _require_str(rd.get("stratum", "U"), f"isolated_readings[{idx}].stratum")
        if rd_st != "U":
            raise ValueError(
                f"E-READ-IMPORT: isolated_readings[{idx}].stratum must be 'U', got {rd_st!r}"
            )
        rd_anchors = _normalize_str_list(
            rd.get("lean_anchors", []), f"isolated_readings[{idx}].lean_anchors"
        )
        if rd_anchors:
            raise ValueError(
                f"E-FW2-SMUGGLE: isolated_readings[{idx}] cannot declare lean_anchors {rd_anchors!r}"
            )
        norm_readings.append({
            "reading_id": _require_str(rd.get("reading_id"), f"isolated_readings[{idx}].reading_id"),
            "stratum": "U",
            "text": _require_str(rd.get("text", ""), f"isolated_readings[{idx}].text", allow_empty=True),
            "lean_anchors": [],
        })

    return {
        "object_id": obj_id,
        "domain": domain,
        "stratum": stratum,
        "loci": norm_loci,
        "observation_family": norm_obs_fam,
        "couplings": norm_couplings,
        "support_channels": norm_channels,
        "open_boundary_marker": marker,
        "unmapped_slots": unmapped_slots,
        "normative_offers": norm_offers,
        "isolated_readings": norm_readings,
    }


def _normalize_step_entry(
    raw: Any,
    expected_index: int,
    prev_var_strata: dict[str, str],
    prev_var_offers: dict[str, set[str]],
) -> dict[str, Any]:
    if not isinstance(raw, Mapping):
        raise ValueError(f"steps[{expected_index}] must be an object")
    step = sanitize_no_floats(dict(raw), f"steps[{expected_index}]")
    step_idx = _require_int(step.get("step_index", expected_index), f"steps[{expected_index}].step_index")
    if step_idx < 0:
        raise ValueError(f"steps[{expected_index}].step_index must be >= 0, got {step_idx}")
    from_state = _require_str(step.get("from_state"), f"steps[{expected_index}].from_state")
    to_state = _require_str(step.get("to_state"), f"steps[{expected_index}].to_state")
    verb = _require_str(step.get("verb"), f"steps[{expected_index}].verb")
    cert = _require_str(step.get("overall_certification", ""), f"steps[{expected_index}].overall_certification")
    if cert != OVERALL_CERTIFICATION:
        raise ValueError(
            f"Firewall 1 violation: steps[{expected_index}].overall_certification must be "
            f"{OVERALL_CERTIFICATION!r}, got {cert!r}"
        )

    # Dimension 1: fiber
    fiber_raw = step.get("fiber")
    if not isinstance(fiber_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].fiber must be an object")
    fiber_action = _require_str(fiber_raw.get("fiber_action"), f"steps[{expected_index}].fiber.fiber_action")
    if fiber_action not in VALID_FIBER_ACTIONS:
        raise ValueError(f"steps[{expected_index}].fiber.fiber_action invalid: {fiber_action!r}")
    fate = _require_str(fiber_raw.get("fate"), f"steps[{expected_index}].fiber.fate")
    if fate not in VALID_FATES:
        raise ValueError(f"steps[{expected_index}].fiber.fate invalid: {fate!r}")
    raw_ledger = fiber_raw.get("loss_ledger", [])
    if not isinstance(raw_ledger, list):
        raise ValueError(f"steps[{expected_index}].fiber.loss_ledger must be a list")
    norm_ledger: list[dict[str, Any]] = []
    has_concrete_witness = False
    for lidx, entry in enumerate(raw_ledger):
        if not isinstance(entry, Mapping):
            raise ValueError(f"steps[{expected_index}].fiber.loss_ledger[{lidx}] must be an object")
        st = _require_str(entry.get("status"), f"loss_ledger[{lidx}].status")
        if st not in VALID_LOSS_STATUSES:
            raise ValueError(f"steps[{expected_index}].fiber.loss_ledger[{lidx}].status invalid: {st!r}")
        bw = entry.get("blindness_witness")
        if bw is not None:
            if not isinstance(bw, Mapping):
                raise ValueError(f"steps[{expected_index}].fiber.loss_ledger[{lidx}].blindness_witness must be dict or None")
            _require_str(bw.get("state_a"), f"blindness_witness.state_a")
            _require_str(bw.get("state_b"), f"blindness_witness.state_b")
            opp = bw.get("opposite_guard")
            if (
                not isinstance(opp, list)
                or len(opp) != 2
                or not isinstance(opp[0], bool)
                or not isinstance(opp[1], bool)
                or opp[0] == opp[1]
            ):
                raise ValueError(
                    f"steps[{expected_index}].fiber.loss_ledger[{lidx}].blindness_witness.opposite_guard "
                    "must be two opposite bools [bool, bool]"
                )
            has_concrete_witness = True
        norm_ledger.append({
            "item_id": _require_str(entry.get("item_id"), f"loss_ledger[{lidx}].item_id"),
            "status": st,
            "before_fiber": _normalize_str_list(entry.get("before_fiber", []), f"loss_ledger[{lidx}].before_fiber"),
            "after_fiber": _normalize_str_list(entry.get("after_fiber", []), f"loss_ledger[{lidx}].after_fiber"),
            "blindness_witness": dict(bw) if bw is not None else None,
            "note": _require_str(entry.get("note", ""), f"loss_ledger[{lidx}].note", allow_empty=True),
        })
    qbw = _require_bool(
        fiber_raw.get("quotient_blindness_witnessed", False),
        f"steps[{expected_index}].fiber.quotient_blindness_witnessed",
    )
    if qbw and not has_concrete_witness:
        raise ValueError(
            f"steps[{expected_index}].fiber.quotient_blindness_witnessed=True requires a concrete "
            "two-state blindness_witness in loss_ledger"
        )
    mass_floor = format_exact_rational(
        fiber_raw.get("mass_outside_floor_rat", "0/1"),
        context=f"steps[{expected_index}].fiber.mass_outside_floor_rat",
    )
    fiber_norm = {
        "fiber_action": fiber_action,
        "fate": fate,
        "loss_ledger": norm_ledger,
        "quotient_blindness_witnessed": qbw,
        "mass_outside_floor_rat": mass_floor,
    }

    # Dimension 2: coupling
    cpl_raw = step.get("coupling")
    if not isinstance(cpl_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].coupling must be an object")
    c_active_raw = cpl_raw.get("couplings_active", [])
    if not isinstance(c_active_raw, list):
        raise ValueError(f"steps[{expected_index}].coupling.couplings_active must be a list")
    c_active: list[dict[str, Any]] = []
    for cidx, cpl in enumerate(c_active_raw):
        if not isinstance(cpl, Mapping):
            raise ValueError(f"steps[{expected_index}].coupling.couplings_active[{cidx}] must be an object")
        dist = list(cpl.get("disturbance", []))
        c_active.append({
            "observer": _require_str(cpl.get("observer", cpl.get("observer_locus")), f"couplings_active[{cidx}].observer"),
            "observed": _require_str(cpl.get("observed", cpl.get("observed_locus")), f"couplings_active[{cidx}].observed"),
            "fiber_map": list(cpl.get("fiber_map", [])),
            "disturbance": dist,
            "is_classical": _require_bool(
                cpl.get("is_classical", len(dist) == 0),
                f"couplings_active[{cidx}].is_classical",
            ),
        })
    bw_cpl = cpl_raw.get("backaction_witness")
    if bw_cpl is not None and not isinstance(bw_cpl, Mapping):
        raise ValueError(f"steps[{expected_index}].coupling.backaction_witness must be dict or None")
    raw_edges = cpl_raw.get("causal_edges", [])
    if not isinstance(raw_edges, list):
        raise ValueError(f"steps[{expected_index}].coupling.causal_edges must be a list")
    norm_edges: list[list[str]] = []
    for eidx, edge in enumerate(raw_edges):
        if (
            not isinstance(edge, (list, tuple))
            or len(edge) != 2
            or not isinstance(edge[0], str)
            or not isinstance(edge[1], str)
        ):
            raise ValueError(
                f"steps[{expected_index}].coupling.causal_edges[{eidx}] must be [str, str]"
            )
        norm_edges.append([edge[0], edge[1]])
    coupling_norm = {
        "couplings_active": c_active,
        "mutated_loci": _normalize_str_list(
            cpl_raw.get("mutated_loci", []), f"steps[{expected_index}].coupling.mutated_loci"
        ),
        "observed_locus": _require_str(
            cpl_raw.get("observed_locus", "_obs_unselected"),
            f"steps[{expected_index}].coupling.observed_locus",
        ),
        "coupled_loci": _normalize_str_list(
            cpl_raw.get("coupled_loci", []), f"steps[{expected_index}].coupling.coupled_loci"
        ),
        "causal_edges": norm_edges,
        "claim_non_disturbance": _require_bool(
            cpl_raw.get("claim_non_disturbance", False),
            f"steps[{expected_index}].coupling.claim_non_disturbance",
        ),
        "uncoupled_invariance_ok": _require_bool(
            cpl_raw.get("uncoupled_invariance_ok", True),
            f"steps[{expected_index}].coupling.uncoupled_invariance_ok",
        ),
        "conditional_non_disturbance_ok": _require_bool(
            cpl_raw.get("conditional_non_disturbance_ok", True),
            f"steps[{expected_index}].coupling.conditional_non_disturbance_ok",
        ),
        "backaction_witness": dict(bw_cpl) if bw_cpl is not None else None,
    }

    # Dimension 3a: oplax_seam
    seam_raw = step.get("oplax_seam")
    if not isinstance(seam_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].oplax_seam must be an object")
    chi_tag = _require_str(seam_raw.get("chi_tag", "NOT_APPLICABLE"), f"steps[{expected_index}].oplax_seam.chi_tag")
    if chi_tag not in VALID_CHI_TAGS:
        raise ValueError(f"steps[{expected_index}].oplax_seam.chi_tag invalid: {chi_tag!r}")
    bc_holds = _require_bool(seam_raw.get("beck_chevalley_holds", True), "oplax_seam.beck_chevalley_holds")
    chi_inv_adm = _require_bool(seam_raw.get("chi_inv_admissible", False), "oplax_seam.chi_inv_admissible")
    if chi_inv_adm and (not bc_holds or chi_tag in ("OPLAX_LAX", "OPLAX_COLLAPSED")):
        raise ValueError(
            f"GuardedInterchange violation at step {expected_index}: chi_inv_admissible=True "
            "forbidden when Beck-Chevalley fails or chi_tag is oplax/collapsed"
        )
    sw = seam_raw.get("seam_witness")
    if sw is not None and not isinstance(sw, Mapping):
        raise ValueError(f"steps[{expected_index}].oplax_seam.seam_witness must be dict or None")
    oplax_norm = {
        "chi_tag": chi_tag,
        "beck_chevalley_holds": bc_holds,
        "chi_inv_admissible": chi_inv_adm,
        "fiber_cardinality_before": _require_int(
            seam_raw.get("fiber_cardinality_before", 0), "oplax_seam.fiber_cardinality_before"
        ),
        "fiber_cardinality_after": _require_int(
            seam_raw.get("fiber_cardinality_after", 0), "oplax_seam.fiber_cardinality_after"
        ),
        "seam_witness": dict(sw) if sw is not None else None,
    }

    # Dimension 3b: support_flow
    sf_raw = step.get("support_flow")
    if not isinstance(sf_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].support_flow must be an object")
    ch_deltas_raw = sf_raw.get("channel_deltas", {})
    if not isinstance(ch_deltas_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].support_flow.channel_deltas must be a mapping")
    norm_ch_deltas = {
        str(k): format_exact_rational(v, context=f"steps[{expected_index}].support_flow.channel_deltas[{k!r}]")
        for k, v in ch_deltas_raw.items()
    }
    support_norm = {
        "reserve_before": format_exact_rational(sf_raw.get("reserve_before", "0/1"), context="support_flow.reserve_before"),
        "reserve_after": format_exact_rational(sf_raw.get("reserve_after", "0/1"), context="support_flow.reserve_after"),
        "floor": format_exact_rational(sf_raw.get("floor", "0/1"), context="support_flow.floor"),
        "inflow": format_exact_rational(sf_raw.get("inflow", "0/1"), context="support_flow.inflow"),
        "outflow": format_exact_rational(sf_raw.get("outflow", "0/1"), context="support_flow.outflow"),
        "net_delta": format_exact_rational(sf_raw.get("net_delta", "0/1"), context="support_flow.net_delta"),
        "headroom": format_exact_rational(sf_raw.get("headroom", "0/1"), context="support_flow.headroom"),
        "depleted": _require_bool(sf_raw.get("depleted", False), "support_flow.depleted"),
        "channel_deltas": norm_ch_deltas,
    }

    # Dimension 3c: open_future
    of_raw = step.get("open_future")
    if not isinstance(of_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].open_future must be an object")
    of_branch = _require_str(of_raw.get("branch", "undecided"), f"steps[{expected_index}].open_future.branch")
    if of_branch not in VALID_OPEN_FUTURE_BRANCHES:
        raise ValueError(f"steps[{expected_index}].open_future.branch invalid: {of_branch!r}")
    open_future_norm = {
        "branch": of_branch,
        "ag_ef_viable": _require_bool(of_raw.get("ag_ef_viable", True), "open_future.ag_ef_viable"),
        "viable_nodes": _normalize_str_list(of_raw.get("viable_nodes", []), "open_future.viable_nodes"),
        "captured_basin": _normalize_str_list(of_raw.get("captured_basin", []), "open_future.captured_basin"),
        "self_sealing_detected": _require_bool(
            of_raw.get("self_sealing_detected", False), "open_future.self_sealing_detected"
        ),
        "revocable_handoff": _require_bool(
            of_raw.get("revocable_handoff", True), "open_future.revocable_handoff"
        ),
    }

    # Dimension 4: taint (monotone per-variable, U isolation, FW2)
    taint_raw = step.get("taint")
    if not isinstance(taint_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].taint must be an object")
    taint_cert = _require_str(
        taint_raw.get("overall_certification", ""),
        f"steps[{expected_index}].taint.overall_certification",
    )
    if taint_cert != OVERALL_CERTIFICATION:
        raise ValueError(
            f"Firewall 1 violation: steps[{expected_index}].taint.overall_certification must be "
            f"{OVERALL_CERTIFICATION!r}, got {taint_cert!r}"
        )
    step_stratum = _require_str(
        taint_raw.get("step_stratum", "S1"),
        f"steps[{expected_index}].taint.step_stratum",
    )
    if step_stratum not in VALID_STRATA:
        raise ValueError(f"steps[{expected_index}].taint.step_stratum invalid: {step_stratum!r}")
    vt_raw = taint_raw.get("var_taints", {})
    if not isinstance(vt_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].taint.var_taints must be a mapping")

    norm_vt: dict[str, dict[str, Any]] = {}
    saw_u_var = False
    saw_non_u_var = False
    max_non_u_rank = 0
    any_var_offers = False
    any_var_unmapped = False
    meta_quote_isolated = bool(taint_raw.get("meta_quote_isolated", False))

    for var_name_raw, vspec in vt_raw.items():
        var_name = _require_str(str(var_name_raw), f"steps[{expected_index}].taint.var_taints key")
        if not isinstance(vspec, Mapping):
            raise ValueError(f"steps[{expected_index}].taint.var_taints[{var_name!r}] must be an object")
        vst = _require_str(vspec.get("stratum", "S1"), f"var_taints[{var_name!r}].stratum")
        if vst not in VALID_STRATA:
            raise ValueError(f"var_taints[{var_name!r}].stratum invalid: {vst!r}")
        voffers = _normalize_str_list(vspec.get("offers", []), f"var_taints[{var_name!r}].offers")
        veff = _normalize_str_list(vspec.get("eff_vars", []), f"var_taints[{var_name!r}].eff_vars")
        vunmapped = _require_bool(vspec.get("unmapped_yet", False), f"var_taints[{var_name!r}].unmapped_yet")
        vanchors = _normalize_str_list(
            vspec.get("lean_anchors", []), f"var_taints[{var_name!r}].lean_anchors"
        )
        vspan = vspec.get("source_span")
        if vspan is not None and not isinstance(vspan, str):
            raise ValueError(f"var_taints[{var_name!r}].source_span must be str or None")

        if (vst in ("S3", "U") or voffers) and vanchors:
            raise ValueError(
                f"E-FW2-SMUGGLE: variable {var_name!r} (stratum={vst}, offers={voffers!r}) "
                f"cannot declare lean_anchors {vanchors!r}"
            )
        if vst == "S1" and voffers:
            raise ValueError(
                f"E-FW2-TAINT-DROP: variable {var_name!r} at stratum S1 cannot carry offers {voffers!r}"
            )

        if vst == "U":
            saw_u_var = True
        else:
            saw_non_u_var = True
            max_non_u_rank = max(max_non_u_rank, _TRACE_STRATUM_ORDER[vst])
        if voffers:
            any_var_offers = True
        if vunmapped:
            any_var_unmapped = True

        # Cross-step per-variable monotonicity
        if var_name in prev_var_strata:
            prev_st = prev_var_strata[var_name]
            if (prev_st == "U") != (vst == "U"):
                raise ValueError(
                    f"E-READ-IMPORT: variable {var_name!r} cannot cross U-isolation boundary "
                    f"({prev_st} -> {vst})"
                )
            if prev_st != "U" and _TRACE_STRATUM_ORDER[vst] < _TRACE_STRATUM_ORDER[prev_st]:
                raise ValueError(
                    f"E-FW2-TAINT-DROP: variable {var_name!r} taint dropped from {prev_st} to {vst}"
                )
            if not prev_var_offers[var_name].issubset(set(voffers)):
                raise ValueError(
                    f"E-FW2-TAINT-DROP: variable {var_name!r} dropped normative offer taint"
                )
        prev_var_strata[var_name] = vst
        prev_var_offers[var_name] = set(voffers)

        norm_vt[var_name] = {
            "stratum": vst,
            "offers": voffers,
            "eff_vars": veff,
            "unmapped_yet": vunmapped,
            "lean_anchors": vanchors,
            "source_span": vspan,
        }

    if saw_u_var and saw_non_u_var and not meta_quote_isolated:
        raise ValueError(
            f"E-READ-IMPORT: step {expected_index} mixes isolated reading [U] with S1/S2/S3 without META_QUOTE"
        )
    if saw_u_var and not saw_non_u_var and step_stratum != "U":
        raise ValueError(
            f"E-READ-IMPORT: step {expected_index} has [U] variables but step_stratum={step_stratum!r}"
        )
    if step_stratum == "U" and saw_non_u_var and not meta_quote_isolated:
        raise ValueError(
            f"E-READ-IMPORT: step {expected_index} mixes step_stratum='U' with non-U variables"
        )
    if step_stratum != "U" and max_non_u_rank > _TRACE_STRATUM_ORDER[step_stratum]:
        raise ValueError(
            f"E-FW2-TAINT-DROP: step {expected_index} step_stratum={step_stratum!r} "
            "is lower than tainted variable stratum"
        )

    # Carry-forward cross-step monotonicity across ALL previously seen variables,
    # even when omitted from `steps[t+1].taint.var_taints`.
    any_prev_offers = any(bool(offs) for offs in prev_var_offers.values())
    for prev_var, prev_st in prev_var_strata.items():
        if prev_st == "U" and step_stratum != "U" and not meta_quote_isolated:
            raise ValueError(
                f"E-READ-IMPORT: step {expected_index} step_stratum={step_stratum!r} "
                f"drops/mixes previously [U] variable {prev_var!r}"
            )
        if prev_st != "U" and step_stratum == "U" and not meta_quote_isolated:
            raise ValueError(
                f"E-READ-IMPORT: step {expected_index} mixes step_stratum='U' "
                f"with previously {prev_st} variable {prev_var!r}"
            )
        if (
            prev_st != "U"
            and step_stratum != "U"
            and _TRACE_STRATUM_ORDER[step_stratum] < _TRACE_STRATUM_ORDER[prev_st]
        ):
            raise ValueError(
                f"E-FW2-TAINT-DROP: step {expected_index} step_stratum={step_stratum!r} "
                f"drops below previously tainted variable {prev_var!r} ({prev_st})"
            )

    step_anchors = _normalize_str_list(
        taint_raw.get("lean_anchors", []), f"steps[{expected_index}].taint.lean_anchors"
    )
    if (step_stratum in ("S3", "U") or any_var_offers or any_prev_offers) and step_anchors:
        raise ValueError(
            f"E-FW2-SMUGGLE: step {expected_index} (stratum={step_stratum}) cannot declare lean_anchors"
        )
    has_unmapped_yet = _require_bool(
        taint_raw.get("has_unmapped_yet", any_var_unmapped),
        f"steps[{expected_index}].taint.has_unmapped_yet",
    )
    taint_norm = {
        "var_taints": norm_vt,
        "step_stratum": step_stratum,
        "has_unmapped_yet": has_unmapped_yet,
        "overall_certification": OVERALL_CERTIFICATION,
        "lean_anchors": step_anchors,
    }

    # Dimension 5: boundary_and_monitor
    bm_raw = step.get("boundary_and_monitor")
    if not isinstance(bm_raw, Mapping):
        raise ValueError(f"steps[{expected_index}].boundary_and_monitor must be an object")
    ep_status = _require_str(
        bm_raw.get("epistemic_status", "mapped"),
        f"steps[{expected_index}].boundary_and_monitor.epistemic_status",
    )
    if ep_status not in ("依然未知", "mapped"):
        raise ValueError(
            f"steps[{expected_index}].boundary_and_monitor.epistemic_status invalid: {ep_status!r}"
        )
    w_action = _require_str(
        bm_raw.get("widening_action", "NONE"),
        f"steps[{expected_index}].boundary_and_monitor.widening_action",
    )
    if w_action not in VALID_WIDENING_ACTIONS:
        raise ValueError(f"steps[{expected_index}].boundary_and_monitor.widening_action invalid: {w_action!r}")
    c_step = bm_raw.get("crossing_step")
    if c_step is not None:
        c_step = _require_int(c_step, f"steps[{expected_index}].boundary_and_monitor.crossing_step")
    w_rat = bm_raw.get("wealth_rat")
    if w_rat is not None:
        w_rat = format_exact_rational(w_rat, context=f"steps[{expected_index}].boundary_and_monitor.wealth_rat")
    off_obs = bm_raw.get("offending_observable")
    if off_obs is not None and not isinstance(off_obs, str):
        raise ValueError(f"steps[{expected_index}].boundary_and_monitor.offending_observable must be str or None")
    eq_img = bm_raw.get("equal_image_opposite_outcomes")
    if eq_img is not None and not isinstance(eq_img, Mapping):
        raise ValueError(f"steps[{expected_index}].boundary_and_monitor.equal_image_opposite_outcomes must be dict or None")
    w_demand = bm_raw.get("widening_demand")
    if w_demand is not None and not isinstance(w_demand, Mapping):
        raise ValueError(f"steps[{expected_index}].boundary_and_monitor.widening_demand must be dict or None")

    bm_norm = {
        "boundary_marker": _require_str(
            bm_raw.get("boundary_marker", OPEN_BOUNDARY_MARKER),
            f"steps[{expected_index}].boundary_and_monitor.boundary_marker",
        ),
        "unmapped_slots": _normalize_str_list(
            bm_raw.get("unmapped_slots", []),
            f"steps[{expected_index}].boundary_and_monitor.unmapped_slots",
        ),
        "has_open_locus": _require_bool(
            bm_raw.get("has_open_locus", False),
            f"steps[{expected_index}].boundary_and_monitor.has_open_locus",
        ),
        "epistemic_status": ep_status,
        "wall_tag": _require_str(
            bm_raw.get("wall_tag", "WALL_FIREWALL1_FINITE_PREFIX"),
            f"steps[{expected_index}].boundary_and_monitor.wall_tag",
        ),
        "attribution": _require_str(
            bm_raw.get("attribution", "ATTRIBUTION_CONSISTENT_NOT_ETERNAL"),
            f"steps[{expected_index}].boundary_and_monitor.attribution",
        ),
        "ville_crossed": _require_bool(
            bm_raw.get("ville_crossed", False),
            f"steps[{expected_index}].boundary_and_monitor.ville_crossed",
        ),
        "crossing_step": c_step,
        "wealth_rat": w_rat,
        "offending_observable": off_obs,
        "ker_pi_model_collision": _require_bool(
            bm_raw.get("ker_pi_model_collision", False),
            f"steps[{expected_index}].boundary_and_monitor.ker_pi_model_collision",
        ),
        "equal_image_opposite_outcomes": dict(eq_img) if eq_img is not None else None,
        "stop_verbal_refinement": _require_bool(
            bm_raw.get("stop_verbal_refinement", False),
            f"steps[{expected_index}].boundary_and_monitor.stop_verbal_refinement",
        ),
        "widening_action": w_action,
        "widening_demand": dict(w_demand) if w_demand is not None else None,
        "added_observables": _normalize_str_list(
            bm_raw.get("added_observables", []),
            f"steps[{expected_index}].boundary_and_monitor.added_observables",
        ),
    }

    return {
        "step_index": step_idx,
        "from_state": from_state,
        "to_state": to_state,
        "verb": verb,
        "overall_certification": OVERALL_CERTIFICATION,
        "fiber": fiber_norm,
        "coupling": coupling_norm,
        "oplax_seam": oplax_norm,
        "support_flow": support_norm,
        "open_future": open_future_norm,
        "taint": taint_norm,
        "boundary_and_monitor": bm_norm,
    }


def normalize_trace_envelope(
    envelope_or_mapping: Any,
    *,
    normative_offer_present: bool = False,
) -> dict[str, Any]:
    """Validate and normalize a ``daoli-trace-v1`` (``StepLedgerEnvelope``) payload."""
    if hasattr(envelope_or_mapping, "to_dict") and callable(envelope_or_mapping.to_dict):
        raw = envelope_or_mapping.to_dict()
    elif isinstance(envelope_or_mapping, Mapping):
        raw = dict(envelope_or_mapping)
    else:
        raise TypeError(
            "normalize_trace_envelope expects a StepLedgerEnvelope or Mapping, "
            f"got {type(envelope_or_mapping).__name__}"
        )

    clean = sanitize_no_floats(raw, "daoli-trace-v1")
    schema = _require_str(clean.get("schema"), "schema")
    if schema != TRACE_SCHEMA_VERSION:
        raise ValueError(f"schema must be {TRACE_SCHEMA_VERSION!r}, got {schema!r}")
    base_obs_schema = _require_str(clean.get("base_obs_schema", SCHEMA_VERSION), "base_obs_schema")
    if base_obs_schema != SCHEMA_VERSION:
        raise ValueError(f"base_obs_schema must be {SCHEMA_VERSION!r}, got {base_obs_schema!r}")
    trace_id = _require_str(clean.get("trace_id"), "trace_id")
    source_mode = _require_str(clean.get("source_mode", "object_tracer"), "source_mode")
    if source_mode not in VALID_TRACE_SOURCE_MODES:
        raise ValueError(
            f"source_mode must be in {sorted(VALID_TRACE_SOURCE_MODES)}, got {source_mode!r}"
        )
    overall_cert = _require_str(clean.get("overall_certification", ""), "overall_certification")
    if overall_cert != OVERALL_CERTIFICATION:
        raise ValueError(
            f"overall_certification must be {OVERALL_CERTIFICATION!r} "
            f"(Rule 2 / Firewall 1), got {overall_cert!r}"
        )
    verdict = _require_str(clean.get("verdict"), "verdict")
    if verdict in FORBIDDEN_VERDICTS or verdict not in VALID_VERDICTS:
        raise ValueError(
            f"verdict must be one of {sorted(VALID_VERDICTS)} "
            f"(never ETERNAL_PROVED), got {verdict!r}"
        )
    stratum = _require_str(clean.get("stratum"), "stratum")
    if stratum not in VALID_STRATA:
        raise ValueError(f"stratum must be one of {sorted(VALID_STRATA)}, got {stratum!r}")
    lean_anchors = _normalize_str_list(clean.get("lean_anchors", []), "lean_anchors")

    obs_obj = _normalize_observable_object_dict(clean.get("observable_object"))

    obj_stratum = obs_obj["stratum"]
    if (obj_stratum == "U") != (stratum == "U"):
        raise ValueError(
            f"E-READ-IMPORT: observable_object.stratum {obj_stratum!r} cannot mix with "
            f"top-level trace stratum {stratum!r}"
        )
    if obj_stratum != "U" and stratum != "U" and _TRACE_STRATUM_ORDER[obj_stratum] > _TRACE_STRATUM_ORDER[stratum]:
        raise ValueError(
            f"E-FW2-TAINT-DROP: top-level trace stratum {stratum!r} is lower than "
            f"observable_object.stratum {obj_stratum!r}"
        )
    if obj_stratum in ("S3", "U") and lean_anchors:
        raise ValueError(
            f"E-FW2-SMUGGLE: observable_object.stratum {obj_stratum!r} forbids "
            f"top-level lean_anchors {lean_anchors!r}"
        )
    for lidx, loc in enumerate(obs_obj["loci"]):
        lst = loc["epistemic_stratum"]
        if lst == "U" and stratum != "U":
            raise ValueError(
                f"E-READ-IMPORT: observable_object.loci[{lidx}] has stratum 'U' under trace stratum {stratum!r}"
            )
        if lst != "U" and stratum != "U" and _TRACE_STRATUM_ORDER[lst] > _TRACE_STRATUM_ORDER[stratum]:
            raise ValueError(
                f"E-FW2-TAINT-DROP: top-level trace stratum {stratum!r} is lower than "
                f"observable_object.loci[{lidx}] stratum {lst!r}"
            )
    for oidx, obs_item in enumerate(obs_obj["observation_family"]):
        ost = obs_item["stratum"]
        if ost == "U" and stratum != "U":
            raise ValueError(
                f"E-READ-IMPORT: observable_object.observation_family[{oidx}] has stratum 'U' "
                f"under trace stratum {stratum!r}"
            )
        if ost != "U" and stratum != "U" and _TRACE_STRATUM_ORDER[ost] > _TRACE_STRATUM_ORDER[stratum]:
            raise ValueError(
                f"E-FW2-TAINT-DROP: top-level trace stratum {stratum!r} is lower than "
                f"observable_object.observation_family[{oidx}] stratum {ost!r}"
            )

    raw_steps = clean.get("steps")
    if not isinstance(raw_steps, list):
        raise ValueError("steps must be a list")
    prev_var_strata: dict[str, str] = {}
    prev_var_offers: dict[str, set[str]] = {}
    norm_steps = [
        _normalize_step_entry(st, idx, prev_var_strata, prev_var_offers)
        for idx, st in enumerate(raw_steps)
    ]

    any_step_offer = any(
        bool(v.get("offers"))
        for st in norm_steps
        for v in st["taint"]["var_taints"].values()
    )
    if (stratum in ("S3", "U") or normative_offer_present or any_step_offer) and lean_anchors:
        raise ValueError(
            f"Firewall 2 violation (Dynamics ⊭ Orientation): stratum {stratum!r} / "
            f"normative offer cannot declare lean_anchors {lean_anchors!r}"
        )

    # Check top-level stratum dominates non-U step strata unless U is active
    for idx, st in enumerate(norm_steps):
        st_stratum = st["taint"]["step_stratum"]
        if st_stratum == "U" and stratum != "U":
            raise ValueError(
                f"E-READ-IMPORT: step {idx} has isolated reading stratum 'U' under trace stratum {stratum!r}"
            )
        if st_stratum != "U" and stratum != "U":
            if _TRACE_STRATUM_ORDER[st_stratum] > _TRACE_STRATUM_ORDER[stratum]:
                raise ValueError(
                    f"E-FW2-TAINT-DROP: top-level trace stratum {stratum!r} is lower than "
                    f"steps[{idx}] stratum {st_stratum!r}"
                )

    raw_summary = clean.get("summary")
    if not isinstance(raw_summary, Mapping):
        raise ValueError("summary must be an object")
    total_steps = _require_int(raw_summary.get("total_steps"), "summary.total_steps")
    if total_steps != len(norm_steps):
        raise ValueError(
            f"summary.total_steps ({total_steps}) must equal len(steps) ({len(norm_steps)})"
        )
    max_stratum = _require_str(raw_summary.get("max_stratum", stratum), "summary.max_stratum")
    if max_stratum not in VALID_STRATA:
        raise ValueError(f"summary.max_stratum invalid: {max_stratum!r}")
    norm_summary = {
        "total_steps": total_steps,
        "max_stratum": max_stratum,
        "has_open_locus": _require_bool(raw_summary.get("has_open_locus", False), "summary.has_open_locus"),
        "any_blindness_witnessed": _require_bool(
            raw_summary.get("any_blindness_witnessed", False), "summary.any_blindness_witnessed"
        ),
        "any_backaction": _require_bool(raw_summary.get("any_backaction", False), "summary.any_backaction"),
        "any_capture": _require_bool(raw_summary.get("any_capture", False), "summary.any_capture"),
        "any_ker_model_collision": _require_bool(
            raw_summary.get("any_ker_model_collision", False), "summary.any_ker_model_collision"
        ),
        "widening_events": _require_int(raw_summary.get("widening_events", 0), "summary.widening_events"),
        "final_reserve_rat": format_exact_rational(
            raw_summary.get("final_reserve_rat", "0/1"), context="summary.final_reserve_rat"
        ),
        "final_headroom_rat": format_exact_rational(
            raw_summary.get("final_headroom_rat", "0/1"), context="summary.final_headroom_rat"
        ),
    }

    raw_obs_envs = clean.get("obs_envelopes", [])
    if not isinstance(raw_obs_envs, list):
        raise ValueError("obs_envelopes must be a list")
    norm_obs_envs = [
        normalize_envelope(env_item, normative_offer_present=normative_offer_present).to_dict()
        for env_item in raw_obs_envs
    ]

    op14_receipt = clean.get("op14_multi_step_receipt")
    if op14_receipt is not None:
        if not isinstance(op14_receipt, Mapping):
            raise ValueError("op14_multi_step_receipt must be a dict or None")
        op14_receipt = dict(op14_receipt)
        if "overall_certification" in op14_receipt and op14_receipt["overall_certification"] != OVERALL_CERTIFICATION:
            raise ValueError(
                "op14_multi_step_receipt.overall_certification must be NEVER_CERTIFIED_BY_FINITE_LOGS"
            )

    dcert_receipt = clean.get("dcert_receipt")
    if dcert_receipt is not None:
        if not isinstance(dcert_receipt, Mapping):
            raise ValueError("dcert_receipt must be a dict or None")
        dcert_receipt = dict(dcert_receipt)

    return {
        "schema": TRACE_SCHEMA_VERSION,
        "base_obs_schema": SCHEMA_VERSION,
        "trace_id": trace_id,
        "source_mode": source_mode,
        "overall_certification": OVERALL_CERTIFICATION,
        "verdict": verdict,
        "stratum": stratum,
        "lean_anchors": lean_anchors,
        "observable_object": obs_obj,
        "steps": norm_steps,
        "summary": norm_summary,
        "obs_envelopes": norm_obs_envs,
        "op14_multi_step_receipt": op14_receipt,
        "dcert_receipt": dcert_receipt,
    }


def trace_to_json_bytes(
    trace_or_mapping: Any,
    *,
    indent: int | None = None,
) -> bytes:
    """Serialize a validated ``daoli-trace-v1`` envelope to zero-float UTF-8 JSON bytes."""
    payload = normalize_trace_envelope(trace_or_mapping)
    sanitize_no_floats(payload, TRACE_SCHEMA_VERSION)
    text = json.dumps(
        payload,
        ensure_ascii=False,
        allow_nan=False,
        sort_keys=True,
        indent=indent,
        separators=None if indent is not None else (",", ":"),
    )
    return text.encode("utf-8")


def build_multi_step_op14_payload_from_trace(trace_or_mapping: Any) -> dict[str, Any]:
    """Build a multi-step ``cgg-wall3-v1`` Op 14 payload from a ``daoli-trace-v1`` trace."""
    trace = normalize_trace_envelope(trace_or_mapping)
    obj = trace["observable_object"]
    steps = trace["steps"]

    loci_wire = [
        {
            "id": loc["locus_id"],
            "kind": loc["kind"],
            "attrs": dict(loc["attrs"]),
            "allowed": list(loc["allowed_transitions"]),
            "blocked": list(loc["blocked_transitions"]),
        }
        for loc in obj["loci"][:64]
    ]
    if not loci_wire:
        loci_wire = [{"id": "system", "kind": "entity", "attrs": {}, "allowed": [], "blocked": []}]

    couplings_wire = [
        {
            "observer": c["observer"],
            "observed": c["observed"],
            "fiber_map": list(c["fiber_map"]),
            "disturbance": list(c["disturbance"]),
        }
        for c in obj["couplings"][:128]
    ]

    op14_steps: list[dict[str, Any]] = []
    any_capture = False
    any_non_classical = False
    any_claim_nd = False
    all_unmapped: list[str] = list(obj["unmapped_slots"])
    for st in steps:
        cpl = st["coupling"]
        sf = st["support_flow"]
        of = st["open_future"]
        bm = st["boundary_and_monitor"]
        for u in bm["unmapped_slots"]:
            if u not in all_unmapped:
                all_unmapped.append(u)
        if of["branch"] == "captured_basin" or of["self_sealing_detected"]:
            any_capture = True
        if any(not c["is_classical"] for c in cpl["couplings_active"]):
            any_non_classical = True
        if cpl["claim_non_disturbance"]:
            any_claim_nd = True
        step_pre_ok = not (
            st["fiber"]["quotient_blindness_witnessed"]
            or not cpl["uncoupled_invariance_ok"]
            or not cpl["conditional_non_disturbance_ok"]
        )
        op14_steps.append({
            "step_index": st["step_index"],
            "verb": st["verb"],
            "preconditions_hold": step_pre_ok,
            "expected_step_admissible": step_pre_ok,
            "mutated_loci": list(cpl["mutated_loci"]),
            "observed_locus": cpl["observed_locus"],
            "coupled_loci": list(cpl.get("coupled_loci", ())),
            "causal_edges": [list(e) for e in cpl.get("causal_edges", ())],
            "claim_non_disturbance": cpl["claim_non_disturbance"],
            "couplings": [
                {
                    "observer": c["observer"],
                    "observed": c["observed"],
                    "fiber_map": list(c["fiber_map"]),
                    "disturbance": list(c["disturbance"]),
                }
                for c in cpl["couplings_active"]
            ],
            "reserve_before": sf["reserve_before"],
            "reserve_after": sf["reserve_after"],
            "floor": sf["floor"],
        })

    if steps:
        last_step = steps[-1]
        last_cpl = last_step["coupling"]
        last_of = last_step["open_future"]
        last_op14_step = op14_steps[-1]
        unfolding_step = {
            "verb": last_op14_step["verb"],
            "preconditions_hold": last_op14_step["preconditions_hold"],
            "expected_step_admissible": last_op14_step["expected_step_admissible"],
            "mutated_loci": list(last_cpl["mutated_loci"]),
            "observed_locus": last_cpl["observed_locus"],
            "coupled_loci": list(last_cpl.get("coupled_loci", ())),
            "causal_edges": [list(e) for e in last_cpl.get("causal_edges", ())],
        }
        viable_nodes = list(last_of["viable_nodes"])
        captured_basin = list(last_of["captured_basin"])
    else:
        unfolding_step = {
            "verb": "observe",
            "preconditions_hold": True,
            "expected_step_admissible": True,
            "mutated_loci": [],
            "observed_locus": "_obs_unselected",
            "coupled_loci": [],
            "causal_edges": [],
        }
        viable_nodes = ["q0"]
        captured_basin = []

    if any_capture:
        nodes = list(dict.fromkeys(["q0", "captured", *viable_nodes, *captured_basin]))
        cap_set = captured_basin or ["q0", "captured"]
        v_set = [n for n in viable_nodes if n not in cap_set]
        transitions = [["q0", cap_set[0]]]
        for cn in cap_set:
            transitions.append([cn, cn])
        traj_wire = {
            "nodes": nodes,
            "initial": cap_set[0] if "q0" not in nodes else "q0",
            "transitions": transitions,
            "viable_nodes": v_set,
            "captured_basin": cap_set,
        }
    else:
        nodes = list(dict.fromkeys(["q0", "q1", *viable_nodes]))
        traj_wire = {
            "nodes": nodes,
            "initial": "q0",
            "transitions": [["q0", "q1"], ["q1", "q0"]],
            "viable_nodes": viable_nodes or ["q0", "q1"],
            "captured_basin": [],
        }

    stratum = trace["stratum"]
    op14_anchors = list(trace["lean_anchors"]) if stratum == "S1" else []
    payload: dict[str, Any] = {
        "schema_version": CGG_OP14_SCHEMA_VERSION,
        "stratum": stratum,
        "lean_anchors": op14_anchors,
        "unmapped_slots": all_unmapped,
        "export_lean": False,
        "claim_non_disturbance": any_claim_nd and not any_non_classical,
        "theorem_targets": list(OP14_THEOREM_TARGETS),
        "loci": loci_wire,
        "couplings": couplings_wire,
        "unfolding_step": unfolding_step,
        "trajectory": traj_wire,
    }
    if op14_steps:
        payload["steps"] = op14_steps
    return payload


def oracle_verify_multi_step_op14(payload: Mapping[str, Any]) -> dict[str, Any]:
    """Pure-Python multi-step ``Op 14`` oracle mirroring M2 ``unfolding_cert.rs``."""
    from .semantic_compiler.bridge_cgg import oracle_verify_verb_transition_op14

    clean = sanitize_no_floats(dict(payload), "op14_multi_step")
    base_res = oracle_verify_verb_transition_op14(clean)
    steps = clean.get("steps")
    if not isinstance(steps, list) or not steps:
        return sanitize_no_floats(base_res, "op14_oracle")

    traj = clean.get("trajectory") or {}
    captured_basin = list(traj.get("captured_basin") or ())
    step_verdicts: list[dict[str, Any]] = []
    reserve_depleted = False
    failing_step_index: int | None = None

    for idx, st in enumerate(steps):
        if not isinstance(st, Mapping):
            return {
                "ok": False,
                "schema_version": CGG_OP14_SCHEMA_VERSION,
                "status": "WIRE_ERROR",
                "kernel_verified": False,
                "error_codes": ["E-CGG-SYNTAX"],
                "overall_certification": OVERALL_CERTIFICATION,
            }
        s_idx = st.get("step_index", idx)
        single_spec = {
            "schema_version": clean.get("schema_version", CGG_OP14_SCHEMA_VERSION),
            "stratum": clean.get("stratum", "S1"),
            "lean_anchors": clean.get("lean_anchors", []),
            "unmapped_slots": clean.get("unmapped_slots", []),
            "export_lean": False,
            "claim_non_disturbance": st.get("claim_non_disturbance", clean.get("claim_non_disturbance", False)),
            "theorem_targets": clean.get("theorem_targets", list(OP14_THEOREM_TARGETS)),
            "loci": clean.get("loci", []),
            "couplings": st.get("couplings", clean.get("couplings", [])),
            "unfolding_step": {
                "verb": st.get("verb", "step"),
                "preconditions_hold": st.get("preconditions_hold", True),
                "expected_step_admissible": st.get("expected_step_admissible", True),
                "mutated_loci": st.get("mutated_loci", []),
                "observed_locus": st.get("observed_locus", "_obs_unselected"),
                "coupled_loci": st.get("coupled_loci", []),
                "causal_edges": st.get("causal_edges", []),
            },
            "trajectory": traj,
        }
        step_res = oracle_verify_verb_transition_op14(single_spec)

        # Exact-rational reserve depletion check per SPEC.md §4.2
        if "reserve_after" in st and "floor" in st and st["reserve_after"] is not None and st["floor"] is not None:
            r_after = to_exact_fraction(st["reserve_after"], context=f"steps[{idx}].reserve_after")
            r_floor = to_exact_fraction(st["floor"], context=f"steps[{idx}].floor")
            if "reserve_before" in st and st["reserve_before"] is not None:
                to_exact_fraction(st["reserve_before"], context=f"steps[{idx}].reserve_before")
            if r_after < r_floor:
                reserve_depleted = True
                if not captured_basin:
                    failing_step_index = int(s_idx)
                    return {
                        "ok": False,
                        "schema_version": CGG_OP14_SCHEMA_VERSION,
                        "status": "REJECTED_RESERVE_DEPLETED",
                        "kernel_verified": False,
                        "stratum": clean.get("stratum", "S1"),
                        "reserve_depleted": True,
                        "failing_step_index": failing_step_index,
                        "steps_folded": idx + 1,
                        "step_verdicts": step_verdicts,
                        "error_codes": ["E-CGG-RESERVE-DEPLETED"],
                        "overall_certification": OVERALL_CERTIFICATION,
                    }

        step_verdicts.append({
            "step_index": int(s_idx),
            "verb": str(st.get("verb", "step")),
            "status": step_res.get("status"),
            "ok": bool(step_res.get("ok")),
        })
        if not step_res.get("ok") and failing_step_index is None and step_res.get("status") not in (
            "NORMATIVE_OFFER_UNANCHORED",
        ):
            failing_step_index = int(s_idx)
            # Propagate the first hard step failure if top-level didn't already reject
            if base_res.get("ok"):
                base_res = dict(step_res)

    merged = dict(base_res)
    merged["steps_folded"] = len(steps)
    merged["step_verdicts"] = step_verdicts
    merged["reserve_depleted"] = reserve_depleted
    if failing_step_index is not None:
        merged["failing_step_index"] = failing_step_index
    if reserve_depleted and captured_basin and merged.get("ok"):
        merged["open_future_branch"] = "post_fixed_capture"
    return sanitize_no_floats(merged, "op14_multi_step_oracle")


def format_trace_text(trace_or_mapping: Any) -> str:
    """Render a concise 5-dimension human-readable summary for ``daoli-trace-v1``."""
    tr = normalize_trace_envelope(trace_or_mapping)
    obj = tr["observable_object"]
    sm = tr["summary"]
    lines = [
        f"[{tr['verdict']}] {tr['schema']} ({tr['source_mode']} | stratum={tr['stratum']})",
        f"Certification: {tr['overall_certification']}",
        f"Object: {obj['object_id']} (domain={obj['domain']}, boundary={obj['open_boundary_marker']})",
        (
            f"Summary: steps={sm['total_steps']}, max_stratum={sm['max_stratum']}, "
            f"open_locus={sm['has_open_locus']}, blindness={sm['any_blindness_witnessed']}, "
            f"backaction={sm['any_backaction']}, capture={sm['any_capture']}, "
            f"ker_collision={sm['any_ker_model_collision']}, widenings={sm['widening_events']}, "
            f"reserve={sm['final_reserve_rat']}, headroom={sm['final_headroom_rat']}"
        ),
    ]
    if tr["lean_anchors"]:
        lines.append(f"Lean Anchors ({len(tr['lean_anchors'])}): {', '.join(tr['lean_anchors'])}")
    else:
        lines.append("Lean Anchors: []")
    for st in tr["steps"]:
        f = st["fiber"]
        c = st["coupling"]
        o = st["oplax_seam"]
        sf = st["support_flow"]
        of = st["open_future"]
        tn = st["taint"]
        bm = st["boundary_and_monitor"]
        lines.append(
            f"  Step {st['step_index']} ({st['from_state']} --{st['verb']}--> {st['to_state']}): "
            f"fiber={f['fiber_action']}/{f['fate']}(blind={f['quotient_blindness_witnessed']},floor={f['mass_outside_floor_rat']}), "
            f"coupling=(uncoupled={c['uncoupled_invariance_ok']},nd={c['conditional_non_disturbance_ok']}), "
            f"seam={o['chi_tag']}(bc={o['beck_chevalley_holds']}), "
            f"reserve={sf['reserve_before']}->{sf['reserve_after']}(headroom={sf['headroom']},depleted={sf['depleted']}), "
            f"future={of['branch']}(ag_ef={of['ag_ef_viable']},seal={of['self_sealing_detected']},撤={of['revocable_handoff']}), "
            f"taint={tn['step_stratum']}(unmapped={tn['has_unmapped_yet']}), "
            f"monitor={bm['wall_tag']}(widen={bm['widening_action']},status={bm['epistemic_status']})"
        )
    return "\n".join(lines)


def verify_trace_via_wasm(
    trace_or_mapping: Any,
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Validate and optionally verify a ``daoli-trace-v1`` envelope through ``daoli-cgg`` Op 14 WASM."""
    trace = normalize_trace_envelope(trace_or_mapping)
    op14_payload = build_multi_step_op14_payload_from_trace(trace)
    op14_oracle = oracle_verify_multi_step_op14(op14_payload)
    cgg_op14 = _invoke_wasm_backend(
        "cgg", 14, op14_payload, repo_root=repo_root, node_bin=node_bin
    )
    wasm_available = cgg_op14.get("status") != "WASM_UNAVAILABLE"
    return {
        "schema": TRACE_SCHEMA_VERSION,
        "overall_certification": OVERALL_CERTIFICATION,
        "wasm_available": wasm_available,
        "op14_payload": op14_payload,
        "op14_oracle": op14_oracle,
        "cgg_op14": cgg_op14,
    }


__all__ = [
    "CGG_OP14_SCHEMA_VERSION",
    "DEFAULT_MAX_QUANTIZE_DENOM",
    "FORBIDDEN_VERDICTS",
    "OPEN_BOUNDARY_MARKER",
    "OP14_THEOREM_TARGETS",
    "OVERALL_CERTIFICATION",
    "SCHEMA_VERSION",
    "TRACE_SCHEMA_VERSION",
    "UnfoldingObservationEnvelope",
    "VALID_CHI_TAGS",
    "VALID_FATES",
    "VALID_FIBER_ACTIONS",
    "VALID_LOSS_STATUSES",
    "VALID_OPEN_FUTURE_BRANCHES",
    "VALID_SOURCE_MODULES",
    "VALID_STRATA",
    "VALID_TRACE_SOURCE_MODES",
    "VALID_VERDICTS",
    "VALID_WIDENING_ACTIONS",
    "build_multi_step_op14_payload_from_trace",
    "build_op14_payload",
    "format_exact_rational",
    "format_trace_text",
    "normalize_envelope",
    "normalize_trace_envelope",
    "oracle_verify_multi_step_op14",
    "quantize_float_to_fraction",
    "quantize_float_to_rational_str",
    "quantize_floats_recursive",
    "sanitize_no_floats",
    "to_exact_fraction",
    "to_json_bytes",
    "trace_to_json_bytes",
    "verify_trace_via_wasm",
    "verify_via_wasm",
]
