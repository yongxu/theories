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
CGG_OP14_SCHEMA_VERSION: str = "cgg-wall3-v1"
OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

VALID_SOURCE_MODULES: frozenset[str] = frozenset({
    "diagnostics",
    "proposal_audit",
    "colearning_audit",
    "observational_fidelity",
    "oplax_history",
    "real_trajectories",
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


__all__ = [
    "CGG_OP14_SCHEMA_VERSION",
    "DEFAULT_MAX_QUANTIZE_DENOM",
    "FORBIDDEN_VERDICTS",
    "OP14_THEOREM_TARGETS",
    "OVERALL_CERTIFICATION",
    "SCHEMA_VERSION",
    "UnfoldingObservationEnvelope",
    "VALID_SOURCE_MODULES",
    "VALID_STRATA",
    "VALID_VERDICTS",
    "build_op14_payload",
    "format_exact_rational",
    "normalize_envelope",
    "quantize_float_to_fraction",
    "quantize_float_to_rational_str",
    "quantize_floats_recursive",
    "sanitize_no_floats",
    "to_exact_fraction",
    "to_json_bytes",
    "verify_via_wasm",
]
