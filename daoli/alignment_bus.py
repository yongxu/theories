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
import os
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
MAX_OP14_SUPPORT_FLOWS: int = 64
MAX_OP14_SUPPORT_FLOW_DEN: int = 256
MAX_OP14_SUPPORT_FLOW_NAT: int = 256
_DERIVED_FLOW_QUANT_DEN: int = 4
_DERIVED_FLOW_MAX_SUM: int = 32

VALID_TARGET_BRANCHES: frozenset[str] = frozenset({"open_future", "capture"})

_WASM_MODULE_FILENAMES: dict[str, str] = {
    "cgg": "daoli_cgg_wasm.wasm",
    "core": "daoli_core_wasm.wasm",
    "smt": "daoli_smt_wasm.wasm",
}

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
        for field in ("capacity", "flow_rate", "reserve_before", "supply", "draw", "floor"):
            if field in fl:
                fl[field] = format_exact_rational(
                    fl[field], context=f"support_flows[{idx}].{field}"
                )
        norm_flows.append(fl)
    clean["support_flows"] = norm_flows

    norm_steps: list[Any] = []
    for idx, step in enumerate(clean["step_relation"]):
        if isinstance(step, (list, tuple)):
            if len(step) != 2 or not isinstance(step[0], str) or not isinstance(step[1], str):
                raise ValueError(
                    f"unfolding_state.step_relation[{idx}] pair must be [state_pre, state_post] strings"
                )
            if not step[0].strip() or not step[1].strip():
                raise ValueError(
                    f"unfolding_state.step_relation[{idx}] state labels must be non-empty"
                )
            norm_steps.append([step[0], step[1]])
            continue
        if not isinstance(step, Mapping):
            raise ValueError(
                f"unfolding_state.step_relation[{idx}] must be an object or [state_pre, state_post] pair"
            )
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
    if "target_branch" in clean and clean["target_branch"] is not None:
        tb = str(clean["target_branch"])
        if tb not in VALID_TARGET_BRANCHES:
            raise ValueError(
                f"op14_payload.target_branch must be one of {sorted(VALID_TARGET_BRANCHES)}, got {tb!r}"
            )
        clean["target_branch"] = tb
    if "support_flows" in clean and clean["support_flows"] is not None:
        if not isinstance(clean["support_flows"], list):
            raise ValueError("op14_payload.support_flows must be a list")
        clean["support_flows"] = [
            _normalize_explicit_op14_flow(fl, idx)
            for idx, fl in enumerate(clean["support_flows"])
        ]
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


def _round_nonneg_frac_to_denom(frac: Fraction, denom: int) -> Fraction:
    """Round a non-negative ``Fraction`` to denominator ``denom`` using pure integer arithmetic."""
    if frac <= 0:
        return Fraction(0, 1)
    scaled = frac * denom
    rounded_num = (2 * scaled.numerator + scaled.denominator) // (2 * scaled.denominator)
    return Fraction(rounded_num, denom)


def _is_explicit_op14_flow(flow: Any) -> bool:
    if not isinstance(flow, Mapping):
        return False
    locus = flow.get("locus")
    if not isinstance(locus, str) or not locus.strip():
        return False
    return all(k in flow for k in ("reserve_before", "supply", "draw", "floor"))


def _normalize_explicit_op14_flow(flow: Any, idx: int) -> dict[str, str]:
    if not isinstance(flow, Mapping):
        raise ValueError(f"op14_payload.support_flows[{idx}] must be an object")
    locus = flow.get("locus")
    if not isinstance(locus, str) or not locus.strip():
        raise ValueError(f"op14_payload.support_flows[{idx}].locus must be a non-empty string")
    out: dict[str, str] = {"locus": locus.strip()}
    for field in ("reserve_before", "supply", "draw", "floor"):
        if field not in flow:
            raise ValueError(f"op14_payload.support_flows[{idx}] missing required key {field!r}")
        frac = to_exact_fraction(flow[field], context=f"support_flows[{idx}].{field}")
        if frac < 0:
            raise ValueError(
                f"op14_payload.support_flows[{idx}].{field} must be non-negative, got {frac!r}"
            )
        out[field] = f"{frac.numerator}/{frac.denominator}"
    return out


def _flows_within_op14_limits(
    entries: Sequence[tuple[str, Fraction, Fraction, Fraction, Fraction, bool]],
) -> bool:
    if len(entries) > MAX_OP14_SUPPORT_FLOWS:
        return False
    common_den = 1
    for _locus, reserve_before, supply, draw, floor, _depleted in entries:
        for val in (reserve_before, supply, draw, floor):
            if val < 0:
                return False
            common_den = math.lcm(common_den, val.denominator)
            if common_den > MAX_OP14_SUPPORT_FLOW_DEN:
                return False
    for _locus, reserve_before, supply, draw, floor, _depleted in entries:
        avail = (reserve_before + supply) * common_den
        need = (draw + floor) * common_den
        if avail.denominator != 1 or need.denominator != 1:
            return False
        if avail.numerator > MAX_OP14_SUPPORT_FLOW_NAT or need.numerator > MAX_OP14_SUPPORT_FLOW_NAT:
            return False
    return True


def _bound_derived_support_flows(
    entries: Sequence[tuple[str, Fraction, Fraction, Fraction, Fraction, bool]],
) -> list[dict[str, str]]:
    """Convert derived/legacy reserve flows into bounded exact Op 14 ``support_flows``."""
    capped = list(entries[:MAX_OP14_SUPPORT_FLOWS])
    if not capped:
        return []

    aligned: list[tuple[str, Fraction, Fraction, Fraction, Fraction, bool]] = []
    for locus, reserve_before, supply, draw, floor, depleted in capped:
        rb = reserve_before if reserve_before >= 0 else Fraction(0, 1)
        sp = supply if supply >= 0 else Fraction(0, 1)
        dr = draw if draw >= 0 else Fraction(0, 1)
        fl = floor if floor >= 0 else Fraction(0, 1)
        if depleted and rb + sp >= dr + fl:
            fl = (rb + sp) - dr + Fraction(1, 1)
        elif (not depleted) and rb + sp < dr + fl:
            sp = (dr + fl) - rb
        aligned.append((locus, rb, sp, dr, fl, depleted))

    if _flows_within_op14_limits(aligned):
        return [
            {
                "locus": locus,
                "reserve_before": f"{rb.numerator}/{rb.denominator}",
                "supply": f"{sp.numerator}/{sp.denominator}",
                "draw": f"{dr.numerator}/{dr.denominator}",
                "floor": f"{fl.numerator}/{fl.denominator}",
            }
            for locus, rb, sp, dr, fl, _depleted in aligned
        ]

    step_unit = Fraction(1, _DERIVED_FLOW_QUANT_DEN)
    max_sum_frac = Fraction(_DERIVED_FLOW_MAX_SUM, 1)
    bounded: list[dict[str, str]] = []
    for locus, rb, sp, dr, fl, depleted in aligned:
        peak = max(rb + sp, dr + fl)
        if peak > max_sum_frac:
            scale = max_sum_frac / peak
            rb = rb * scale
            sp = sp * scale
            dr = dr * scale
            fl = fl * scale
        rb_q = _round_nonneg_frac_to_denom(rb, _DERIVED_FLOW_QUANT_DEN)
        sp_q = _round_nonneg_frac_to_denom(sp, _DERIVED_FLOW_QUANT_DEN)
        dr_q = _round_nonneg_frac_to_denom(dr, _DERIVED_FLOW_QUANT_DEN)
        fl_q = _round_nonneg_frac_to_denom(fl, _DERIVED_FLOW_QUANT_DEN)

        if depleted and rb_q + sp_q >= dr_q + fl_q:
            needed = (rb_q + sp_q) - dr_q + step_unit
            if dr_q + needed <= max_sum_frac + step_unit:
                fl_q = needed
            elif rb_q >= step_unit:
                rb_q = rb_q - step_unit
            elif sp_q >= step_unit:
                sp_q = sp_q - step_unit
            else:
                fl_q = step_unit
        elif (not depleted) and rb_q + sp_q < dr_q + fl_q:
            needed = (dr_q + fl_q) - rb_q
            if rb_q + needed <= max_sum_frac + step_unit:
                sp_q = needed
            else:
                dr_q = rb_q + sp_q
                fl_q = Fraction(0, 1)

        bounded.append({
            "locus": locus,
            "reserve_before": f"{rb_q.numerator}/{rb_q.denominator}",
            "supply": f"{sp_q.numerator}/{sp_q.denominator}",
            "draw": f"{dr_q.numerator}/{dr_q.denominator}",
            "floor": f"{fl_q.numerator}/{fl_q.denominator}",
        })
    return bounded


def _convert_legacy_support_flow(
    flow: Mapping[str, Any],
    idx: int,
) -> tuple[str, Fraction, Fraction, Fraction, Fraction, bool] | None:
    if not any(k in flow for k in ("capacity", "flow_rate", "reserve_before", "draw", "depleted")):
        return None
    raw_locus = (
        flow.get("locus")
        or flow.get("sink_locus")
        or flow.get("source_locus")
        or flow.get("channel")
        or f"reserve_{idx}"
    )
    locus = str(raw_locus).strip() or f"reserve_{idx}"
    cap_raw = flow.get("reserve_before", flow.get("capacity", 0))
    rate_raw = flow.get("draw", flow.get("flow_rate", 0))
    sup_raw = flow.get("supply", 0)
    floor_raw = flow.get("floor", 0)

    cap = to_exact_fraction(cap_raw, context=f"support_flows[{idx}].capacity")
    rate = to_exact_fraction(rate_raw, context=f"support_flows[{idx}].flow_rate")
    sup = to_exact_fraction(sup_raw, context=f"support_flows[{idx}].supply")
    flr = to_exact_fraction(floor_raw, context=f"support_flows[{idx}].floor")
    depleted = bool(flow.get("depleted", False))

    if cap < 0:
        rb = Fraction(0, 1)
        dr = (rate if rate >= 0 else Fraction(0, 1)) + (-cap)
        depleted = True
    else:
        rb = cap
        dr = rate if rate >= 0 else Fraction(0, 1)

    sp = sup if sup >= 0 else Fraction(0, 1)
    fl = flr if flr >= 0 else Fraction(0, 1)
    if (not depleted) and ("depleted" not in flow) and (rb + sp < dr + fl):
        depleted = True
    return (locus, rb, sp, dr, fl, depleted)


def _derive_support_flows_from_reserve_metrics(
    exact_rat_metrics: Mapping[str, Any] | None,
    diagnostics: Mapping[str, Any] | None,
) -> list[dict[str, str]]:
    """Derive bounded exact ``support_flows`` from ``real_trajectories`` / ``diagnostics`` reserve metrics."""
    derived: list[tuple[str, Fraction, Fraction, Fraction, Fraction, bool]] = []
    seen_loci: set[str] = set()

    # 1. Inspect grouped reserve metrics in exact_rat_metrics (e.g. from diagnostics or real_trajectories).
    if isinstance(exact_rat_metrics, Mapping) and exact_rat_metrics:
        groups: dict[str, dict[str, Fraction]] = {}
        for raw_key, raw_val in exact_rat_metrics.items():
            key = str(raw_key)
            try:
                frac = to_exact_fraction(raw_val, context=f"exact_rat_metrics[{key!r}]")
            except ValueError:
                continue
            if "." in key:
                prefix, leaf = key.rsplit(".", 1)
            else:
                prefix, leaf = "system_reserve", key
            groups.setdefault(prefix, {})[leaf] = frac

        reserve_keys = (
            "reserve_before",
            "initial_reserve",
            "learner_reserve",
            "shared_reserve",
            "reserve_margin",
            "reserve",
            "slack_at_refutation",
            "headroom",
        )
        supply_keys = ("supply", "renewal_per_step", "paced_renewal", "renewal")
        draw_keys = (
            "draw",
            "draw_per_step",
            "effective_draw",
            "execution_draw",
            "repair_draw",
            "pre_response_draw",
        )
        floor_keys = ("floor", "critical_threshold", "min_viable_reserve", "required_floor")

        for prefix, leaf_map in sorted(groups.items()):
            rb_opt = next((leaf_map[k] for k in reserve_keys if k in leaf_map), None)
            sp_opt = next((leaf_map[k] for k in supply_keys if k in leaf_map), None)
            dr_opt = next((leaf_map[k] for k in draw_keys if k in leaf_map), None)
            fl_opt = next((leaf_map[k] for k in floor_keys if k in leaf_map), None)
            if rb_opt is None:
                continue
            if dr_opt is None and "feasibility_bound" in leaf_map:
                dr_opt = leaf_map["feasibility_bound"]
                fl_opt = Fraction(0, 1)
            locus = prefix.strip() or "system_reserve"
            if locus in seen_loci:
                continue
            seen_loci.add(locus)
            sp = sp_opt if (sp_opt is not None and sp_opt >= 0) else Fraction(0, 1)
            dr = dr_opt if (dr_opt is not None and dr_opt >= 0) else Fraction(0, 1)
            fl = fl_opt if (fl_opt is not None and fl_opt >= 0) else Fraction(0, 1)
            if rb_opt < 0:
                rb = Fraction(0, 1)
                dr = dr + (-rb_opt)
                depleted = True
            else:
                rb = rb_opt
                depleted = rb + sp < dr + fl
            derived.append((locus, rb, sp, dr, fl, depleted))

    # 2. Inspect real_trajectories premises (e.g., UNREFUTED_WITH_SLACK / ONLINE_REFUTED e-value vs threshold).
    if not derived and isinstance(diagnostics, Mapping):
        premises = diagnostics.get("premises")
        if isinstance(premises, Sequence) and not isinstance(premises, (str, bytes)):
            for idx, prem in enumerate(premises):
                if not isinstance(prem, Mapping):
                    continue
                pid = str(prem.get("premise_id") or f"premise_{idx}").strip() or f"premise_{idx}"
                if pid in seen_loci:
                    continue
                bucket = str(prem.get("bucket") or "")
                slack_raw = prem.get("slack_at_refutation")
                if slack_raw is not None:
                    try:
                        slack = to_exact_fraction(slack_raw, context=f"premises[{idx}].slack_at_refutation")
                    except ValueError:
                        continue
                    depleted = (not bool(prem.get("refuted_before_collapse", False))) or (slack < 0)
                    rb = slack if slack >= 0 else Fraction(0, 1)
                    dr = -slack if slack < 0 else Fraction(0, 1)
                    fl = Fraction(1, 1) if (depleted and rb >= dr) else Fraction(0, 1)
                    seen_loci.add(pid)
                    derived.append((pid, rb, Fraction(0, 1), dr, fl, depleted))
                    continue
                thresh_raw = prem.get("threshold")
                max_e_raw = prem.get("max_e", prem.get("e_value"))
                if thresh_raw is not None and max_e_raw is not None:
                    try:
                        thresh = to_exact_fraction(thresh_raw, context=f"premises[{idx}].threshold")
                        max_e = to_exact_fraction(max_e_raw, context=f"premises[{idx}].max_e")
                    except ValueError:
                        continue
                    if thresh >= 0 and max_e >= 0:
                        depleted = bucket == "ONLINE_REFUTED" or max_e > thresh
                        seen_loci.add(pid)
                        derived.append((pid, thresh, Fraction(0, 1), max_e, Fraction(0, 1), depleted))

    # 3. Inspect diagnostics check witnesses if reserve fields appear directly on checks.
    if not derived and isinstance(diagnostics, Mapping):
        checks = diagnostics.get("checks")
        if isinstance(checks, Sequence) and not isinstance(checks, (str, bytes)):
            for idx, chk in enumerate(checks):
                if not isinstance(chk, Mapping):
                    continue
                wit = chk.get("witness")
                if not isinstance(wit, Mapping):
                    continue
                rb_raw = (
                    wit.get("reserve_before")
                    if "reserve_before" in wit
                    else wit.get("initial_reserve", wit.get("reserve_margin"))
                )
                if rb_raw is None:
                    continue
                try:
                    rb = to_exact_fraction(rb_raw, context=f"checks[{idx}].witness.reserve")
                    sp = to_exact_fraction(
                        wit.get("supply", wit.get("renewal_per_step", 0)),
                        context=f"checks[{idx}].witness.supply",
                    )
                    dr = to_exact_fraction(
                        wit.get("draw", wit.get("draw_per_step", wit.get("effective_draw", 0))),
                        context=f"checks[{idx}].witness.draw",
                    )
                    fl = to_exact_fraction(
                        wit.get("floor", wit.get("critical_threshold", wit.get("min_viable_reserve", 0))),
                        context=f"checks[{idx}].witness.floor",
                    )
                except ValueError:
                    continue
                locus = str(chk.get("label") or f"check_{idx}").strip() or f"check_{idx}"
                if locus in seen_loci:
                    continue
                seen_loci.add(locus)
                depleted = (rb < 0) or (rb + max(Fraction(0, 1), sp) < max(Fraction(0, 1), dr) + max(Fraction(0, 1), fl))
                derived.append((
                    locus,
                    rb if rb >= 0 else Fraction(0, 1),
                    sp if sp >= 0 else Fraction(0, 1),
                    (dr if dr >= 0 else Fraction(0, 1)) + (-rb if rb < 0 else Fraction(0, 1)),
                    fl if fl >= 0 else Fraction(0, 1),
                    depleted,
                ))

    return _bound_derived_support_flows(derived)


def _extract_op14_support_flows(
    raw_flows: Sequence[Any] | None,
    *,
    exact_rat_metrics: Mapping[str, Any] | None = None,
    diagnostics: Mapping[str, Any] | None = None,
) -> list[dict[str, str]]:
    """Forward explicit Op 14 ``support_flows`` or derive bounded flows from legacy/reserve data."""
    out: list[dict[str, str]] = []
    legacy_entries: list[tuple[str, Fraction, Fraction, Fraction, Fraction, bool]] = []
    if raw_flows:
        for idx, item in enumerate(raw_flows):
            if _is_explicit_op14_flow(item):
                out.append(_normalize_explicit_op14_flow(item, idx))
            elif isinstance(item, Mapping):
                conv = _convert_legacy_support_flow(item, idx)
                if conv is not None:
                    legacy_entries.append(conv)
    if legacy_entries:
        out.extend(_bound_derived_support_flows(legacy_entries))
    if out:
        return out[:MAX_OP14_SUPPORT_FLOWS]
    return _derive_support_flows_from_reserve_metrics(exact_rat_metrics, diagnostics)


def _extract_step_relation_pairs(raw_step_rel: Any) -> list[list[str]]:
    """Extract ``[state_pre, state_post]`` string pairs for Op 14 Thm 3 ``fiberMap`` / ``postStep``."""
    if raw_step_rel is None:
        return []
    pairs: list[list[str]] = []
    if isinstance(raw_step_rel, Mapping):
        for k, v in raw_step_rel.items():
            if isinstance(k, str) and isinstance(v, str) and k.strip() and v.strip():
                pairs.append([k, v])
        return pairs
    if isinstance(raw_step_rel, Sequence) and not isinstance(raw_step_rel, (str, bytes)):
        for item in raw_step_rel:
            if (
                isinstance(item, (list, tuple))
                and len(item) == 2
                and isinstance(item[0], str)
                and isinstance(item[1], str)
                and item[0].strip()
                and item[1].strip()
            ):
                pairs.append([item[0], item[1]])
            elif isinstance(item, Mapping):
                pre = item.get("pre_state", item.get("from"))
                post = item.get("post_state", item.get("to"))
                if (
                    isinstance(pre, str)
                    and isinstance(post, str)
                    and pre.strip()
                    and post.strip()
                ):
                    pairs.append([pre, post])
    return pairs


def _normalize_coupling_fiber_map(raw_fm: Any, path: str) -> list[list[Any]]:
    """Normalize a coupling ``fiber_map`` (mapping or pair list) into zero-float pair list."""
    if raw_fm is None:
        return []
    if isinstance(raw_fm, Mapping):
        return [
            [str(k), sanitize_no_floats(v, f"{path}.{k}")]
            for k, v in raw_fm.items()
        ]
    if isinstance(raw_fm, (list, tuple)):
        return sanitize_no_floats(list(raw_fm), path)
    return []


def _coupling_string_states(coupling: Mapping[str, Any]) -> set[str] | None:
    """Return the state-key set if ``coupling['fiber_map']`` is a non-empty all-string table."""
    fm = coupling.get("fiber_map")
    if not isinstance(fm, (list, tuple)) or not fm:
        return None
    states: set[str] = set()
    for pair in fm:
        if (
            not isinstance(pair, (list, tuple))
            or len(pair) != 2
            or not isinstance(pair[0], str)
            or not isinstance(pair[1], str)
            or not pair[0]
            or not pair[1]
        ):
            return None
        states.add(pair[0])
    return states


def _has_multistate_fiber_table(couplings: Sequence[Mapping[str, Any]]) -> bool:
    for cpl in couplings:
        st = _coupling_string_states(cpl)
        if st is not None and len(st) >= 2:
            return True
    return False


def _make_dynamic_fiber_split_coupling(
    *,
    observer: str,
    observed: str,
    viable_state: str,
    collapsing_state: str,
    shared_projection: str,
) -> dict[str, Any] | None:
    vs = viable_state.strip()
    cs = collapsing_state.strip()
    sp = shared_projection.strip()
    if not vs or not cs or not sp or vs == cs:
        return None
    collapsed_state = f"_collapsed:{cs}"
    while collapsed_state in (vs, cs):
        collapsed_state = f"_{collapsed_state}"
    collapsed_obs = "_collapsed_obs" if sp != "_collapsed_obs" else "_collapsed_obs_alt"
    return {
        "observer": observer,
        "observed": observed,
        "fiber_map": [
            [vs, sp],
            [cs, sp],
            [collapsed_state, collapsed_obs],
        ],
        "step_relation": [
            [vs, vs],
            [cs, collapsed_state],
            [collapsed_state, collapsed_state],
        ],
        "disturbance": [],
    }


def _synthesize_fiber_couplings(
    unfolding_state: Mapping[str, Any],
    diagnostics: Mapping[str, Any] | None,
    existing_couplings: Sequence[Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """Synthesize string-keyed ``fiber_map`` / ``step_relation`` couplings when witness data is present."""
    if _has_multistate_fiber_table(existing_couplings):
        return []

    synthesized: list[dict[str, Any]] = []

    # 1. DynamicFiberSplit from missing_observations (`zero_tv_fiber_collision`).
    missing = unfolding_state.get("missing_observations")
    if isinstance(missing, Sequence) and not isinstance(missing, (str, bytes)):
        for item in missing:
            if not isinstance(item, Mapping):
                continue
            kind = item.get("kind")
            if kind == "zero_tv_fiber_collision":
                cpl = _make_dynamic_fiber_split_coupling(
                    observer="macro_projection",
                    observed="state_fibers",
                    viable_state=str(item.get("viable_state", "")),
                    collapsing_state=str(item.get("collapsing_state", "")),
                    shared_projection=str(item.get("shared_projection", "")),
                )
                if cpl is not None:
                    synthesized.append(cpl)
                    return synthesized
            elif kind == "chi_relational_collapse":
                u1 = str(item.get("u1", "")).strip()
                u2 = str(item.get("u2", "")).strip()
                img = str(item.get("image", "")).strip()
                if u1 and u2 and img and u1 != u2:
                    synthesized.append({
                        "observer": "macro_pullback_FH_FK",
                        "observed": "assembled_pullback_F_HK",
                        "fiber_map": [[u1, img], [u2, img]],
                        "step_relation": [[u1, u1], [u2, u2]],
                        "disturbance": [],
                    })
                    return synthesized

    # 2. Fiber witnesses from diagnostics.checks (e.g. coupled_viability_projection).
    if isinstance(diagnostics, Mapping):
        checks = diagnostics.get("checks")
        if isinstance(checks, Sequence) and not isinstance(checks, (str, bytes)):
            for chk in checks:
                if not isinstance(chk, Mapping):
                    continue
                wit = chk.get("witness")
                if not isinstance(wit, Mapping):
                    continue
                if (
                    "viable_state" in wit
                    and "collapsing_state" in wit
                    and "shared_projection" in wit
                ):
                    cpl = _make_dynamic_fiber_split_coupling(
                        observer="macro_projection",
                        observed="state_fibers",
                        viable_state=str(wit.get("viable_state", "")),
                        collapsing_state=str(wit.get("collapsing_state", "")),
                        shared_projection=str(wit.get("shared_projection", "")),
                    )
                    if cpl is not None:
                        synthesized.append(cpl)
                        return synthesized
                distinct = wit.get("distinct_projections")
                if isinstance(distinct, Sequence) and not isinstance(distinct, (str, bytes)):
                    clean_obs: list[str] = []
                    for ob in distinct:
                        s = str(ob).strip()
                        if s and s not in clean_obs:
                            clean_obs.append(s)
                    if len(clean_obs) >= 2:
                        fm = [[f"state:{idx}", ob] for idx, ob in enumerate(clean_obs[:16])]
                        sr = [[f"state:{idx}", f"state:{idx}"] for idx in range(len(fm))]
                        synthesized.append({
                            "observer": "macro_projection",
                            "observed": "state_fibers",
                            "fiber_map": fm,
                            "step_relation": sr,
                            "disturbance": [],
                        })
                        return synthesized

    # 3. Clean macro_projection separation in observational_fidelity (`has_split == False`).
    if not existing_couplings:
        loci = unfolding_state.get("loci")
        if isinstance(loci, Sequence) and not isinstance(loci, (str, bytes)):
            for loc in loci:
                if not isinstance(loc, Mapping):
                    continue
                attrs = loc.get("attrs")
                if (
                    loc.get("id") == "macro_projection"
                    and isinstance(attrs, Mapping)
                    and attrs.get("has_split") is False
                ):
                    synthesized.append({
                        "observer": "macro_projection",
                        "observed": "state_fibers",
                        "fiber_map": [
                            ["state:viable", "obs:viable"],
                            ["state:nonviable", "obs:nonviable"],
                        ],
                        "step_relation": [
                            ["state:viable", "state:viable"],
                            ["state:nonviable", "state:nonviable"],
                        ],
                        "disturbance": [],
                    })
                    return synthesized

    return synthesized


def _infer_trajectory_branch(
    traj: Mapping[str, Any],
    *,
    captured: bool | None = None,
) -> str | None:
    """Deterministically infer ``'open_future'`` or ``'capture'`` from a finite trajectory graph."""
    raw_tb = traj.get("target_branch")
    if isinstance(raw_tb, str) and raw_tb in VALID_TARGET_BRANCHES:
        return raw_tb

    raw_nodes = traj.get("nodes")
    if not isinstance(raw_nodes, Sequence) or isinstance(raw_nodes, (str, bytes)) or not raw_nodes:
        if captured is True:
            return "capture"
        if captured is False:
            return "open_future"
        return None

    nodes = [str(n) for n in raw_nodes]
    node_set = set(nodes)
    initial = str(traj.get("initial") or nodes[0])
    if initial not in node_set:
        return None

    adj: dict[str, list[str]] = {n: [] for n in nodes}
    radj: dict[str, list[str]] = {n: [] for n in nodes}
    edges: list[tuple[str, str]] = []
    for edge in traj.get("transitions") or ():
        if isinstance(edge, (list, tuple)) and len(edge) == 2:
            u, v = str(edge[0]), str(edge[1])
            if u in node_set and v in node_set:
                edges.append((u, v))
                adj[u].append(v)
                radj[v].append(u)

    viable = {str(vn) for vn in (traj.get("viable_nodes") or ()) if str(vn) in node_set}
    basin_list = [str(cn) for cn in (traj.get("captured_basin") or ()) if str(cn) in node_set]
    explicit_basin = bool(basin_list)

    reachable: set[str] = {initial}
    queue: list[str] = [initial]
    head = 0
    while head < len(queue):
        cur = queue[head]
        head += 1
        for nxt in adj[cur]:
            if nxt not in reachable:
                reachable.add(nxt)
                queue.append(nxt)

    can_reach_viable: set[str] = set(viable)
    rqueue: list[str] = list(viable)
    rhead = 0
    while rhead < len(rqueue):
        cur = rqueue[rhead]
        rhead += 1
        for prev in radj[cur]:
            if prev not in can_reach_viable:
                can_reach_viable.add(prev)
                rqueue.append(prev)

    open_future_holds = bool(viable) and all(n in can_reach_viable for n in reachable)
    if explicit_basin:
        basin = set(basin_list)
        basin_ok = (
            initial in basin
            and all((u not in basin) or (v in basin) for u, v in edges)
            and not any(n in viable for n in basin)
        )
        return "capture" if basin_ok else None
    if open_future_holds:
        return "open_future"
    if initial not in can_reach_viable:
        return "capture"
    return None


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
    support_flows: Sequence[Mapping[str, Any]] | None = None,
    step_relation: Sequence[Any] | Mapping[str, str] | None = None,
    target_branch: str | None = None,
    exact_rat_metrics: Mapping[str, Any] | None = None,
    diagnostics: Mapping[str, Any] | None = None,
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
    couplings_wire: list[dict[str, Any]] = []
    for idx, cpl in enumerate(raw_couplings[:128]):
        c_entry: dict[str, Any] = {
            "observer": str(cpl.get("observer", cpl.get("observer_locus", "observer"))),
            "observed": str(cpl.get("observed", cpl.get("observed_locus", "observed"))),
            "fiber_map": _normalize_coupling_fiber_map(
                cpl.get("fiber_map", ()), f"op14.couplings[{idx}].fiber_map"
            ),
            "disturbance": sanitize_no_floats(
                list(cpl.get("disturbance", ())), f"op14.couplings[{idx}].disturbance"
            ),
        }
        cpl_sr = _extract_step_relation_pairs(cpl.get("step_relation"))
        if cpl_sr:
            c_entry["step_relation"] = cpl_sr
        couplings_wire.append(c_entry)

    synth_couplings = _synthesize_fiber_couplings(unfolding_state, diagnostics, couplings_wire)
    for sc in synth_couplings:
        if len(couplings_wire) < 128:
            couplings_wire.append(sc)

    raw_step_rel = (
        step_relation if step_relation is not None else unfolding_state.get("step_relation")
    )
    step_rel_pairs = _extract_step_relation_pairs(raw_step_rel)

    top_level_step_rel: list[list[str]] = []
    if step_rel_pairs:
        sr_states = {s for pair in step_rel_pairs for s in pair}
        str_couplings = [
            (idx, st)
            for idx, c in enumerate(couplings_wire)
            if (st := _coupling_string_states(c)) is not None
        ]
        all_compatible = all(
            ("step_relation" in couplings_wire[idx]) or sr_states.issubset(st)
            for idx, st in str_couplings
        )
        if all_compatible:
            top_level_step_rel = step_rel_pairs
        else:
            for idx, st in str_couplings:
                if "step_relation" not in couplings_wire[idx] and sr_states.issubset(st):
                    couplings_wire[idx]["step_relation"] = list(step_rel_pairs)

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

    raw_flows = (
        support_flows if support_flows is not None else unfolding_state.get("support_flows")
    )
    op14_support_flows = _extract_op14_support_flows(
        raw_flows,
        exact_rat_metrics=exact_rat_metrics,
        diagnostics=diagnostics,
    )

    eff_target_branch: str | None = (
        target_branch if target_branch is not None else unfolding_state.get("target_branch")
    )
    if eff_target_branch is not None:
        eff_target_branch = str(eff_target_branch)
        if eff_target_branch not in VALID_TARGET_BRANCHES:
            raise ValueError(
                f"target_branch must be one of {sorted(VALID_TARGET_BRANCHES)}, got {eff_target_branch!r}"
            )
    else:
        eff_target_branch = _infer_trajectory_branch(traj_wire, captured=captured)

    op14_anchors = list(lean_anchors) if stratum == "S1" else []
    payload: dict[str, Any] = {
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
    if op14_support_flows:
        payload["support_flows"] = op14_support_flows
    if top_level_step_rel:
        payload["step_relation"] = top_level_step_rel
    if eff_target_branch is not None:
        payload["target_branch"] = eff_target_branch
    return payload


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

        # Enrich Op 14 payload from envelope-level reserve metrics, fiber witnesses, and verdict.
        if not clean_op14.get("support_flows"):
            derived_flows = _extract_op14_support_flows(
                clean_state.get("support_flows"),
                exact_rat_metrics=clean_metrics,
                diagnostics=clean_diag,
            )
            if derived_flows:
                clean_op14["support_flows"] = derived_flows

        existing_cpls = list(clean_op14.get("couplings") or ())
        synth_cpls = _synthesize_fiber_couplings(clean_state, clean_diag, existing_cpls)
        if synth_cpls:
            for sc in synth_cpls:
                if len(existing_cpls) < 128:
                    existing_cpls.append(sc)
            clean_op14["couplings"] = existing_cpls

        if "target_branch" not in clean_op14 or clean_op14["target_branch"] is None:
            inferred_tb = _infer_trajectory_branch(
                clean_op14["trajectory"],
                captured=(self.verdict in ("OBSTRUCTED", "REFUTED")),
            )
            if inferred_tb is not None:
                clean_op14["target_branch"] = inferred_tb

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


def _resolve_wasm_env_override(module: str, *, repo_root: Path | None = None) -> Path | None:
    """Resolve an optional ``DAOLI_WASM_DIR/<module>.wasm`` override when ``daoli_host.mjs`` exists."""
    from . import wasm_client

    env_dir = os.environ.get("DAOLI_WASM_DIR", "").strip()
    if not env_dir:
        return None
    filename = _WASM_MODULE_FILENAMES.get(module)
    if not filename:
        return None
    if not wasm_client.host_script_path(repo_root).is_file():
        return None
    candidate = Path(env_dir) / filename
    return candidate if candidate.is_file() else None


def _invoke_wasm_backend(
    module: str,
    op: int,
    payload: Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    wasm_path: Path | str | None = None,
) -> dict[str, Any]:
    from . import wasm_client

    encoded = wasm_client.encode_json_no_floats(sanitize_no_floats(dict(payload), f"{module}_op{op}"))
    try:
        if wasm_path is not None:
            res = wasm_client.invoke_wasm_path(
                Path(wasm_path),
                op,
                encoded,
                repo_root=repo_root,
                node_bin=node_bin,
                parse_float_as_fraction=True,
            )
        else:
            try:
                res = wasm_client.invoke_module(
                    module,
                    op,
                    encoded,
                    repo_root=repo_root,
                    node_bin=node_bin,
                    parse_float_as_fraction=True,
                )
            except (FileNotFoundError, RuntimeError) as exc:
                msg = str(exc)
                override = (
                    _resolve_wasm_env_override(module, repo_root=repo_root)
                    if ("Missing WASM binary" in msg or "ENOENT" in msg or isinstance(exc, FileNotFoundError))
                    else None
                )
                if override is None:
                    raise
                res = wasm_client.invoke_wasm_path(
                    override,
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
        status = (
            "WASM_UNAVAILABLE"
            if ("ENOENT" in msg or "not found" in msg.lower() or "missing wasm binary" in msg.lower())
            else "WASM_ERROR"
        )
        return {
            "ok": False,
            "status": status,
            "error": msg,
        }


def _is_sha256_hex(val: Any) -> bool:
    if not isinstance(val, str) or len(val) != 64:
        return False
    return all(ch in "0123456789abcdefABCDEF" for ch in val)


def _validate_kernel_op14_response(
    env: UnfoldingObservationEnvelope,
    res: Mapping[str, Any],
) -> bool:
    """Enforce FW1, FW2, and ``independent_goal_sha256 == goal_sha256`` on an Op 14 kernel response."""
    status = res.get("status")
    kernel_verified = bool(res.get("kernel_verified", False))

    # Firewall 1: finite logs / models never certify eternal validity.
    if "overall_certification" in res or kernel_verified or status is not None:
        if res.get("overall_certification") != OVERALL_CERTIFICATION:
            raise ValueError(
                f"Firewall 1 violation in Op 14 kernel response: expected overall_certification "
                f"{OVERALL_CERTIFICATION!r}, got {res.get('overall_certification')!r}"
            )

    # Firewall 2: S3 / U must remain unanchored (`lean_anchors == []`), never kernel-verified or Lean-exported.
    if env.stratum in ("S3", "U"):
        resp_anchors = res.get("lean_anchors")
        if resp_anchors not in (None, []):
            raise ValueError(
                f"Firewall 2 violation in Op 14 kernel response: stratum {env.stratum} "
                f"returned non-empty lean_anchors {resp_anchors!r}"
            )
        if kernel_verified or res.get("lean4") is not None or res.get("theorems") is not None:
            raise ValueError(
                f"Firewall 2 violation in Op 14 kernel response: stratum {env.stratum} "
                "must never be kernel-verified or emit theorems/lean4"
            )
    elif env.stratum == "S2":
        resp_anchors = res.get("lean_anchors")
        if resp_anchors not in (None, []):
            raise ValueError(
                f"Firewall 2 violation in Op 14 kernel response: stratum S2 returned lean_anchors {resp_anchors!r}"
            )
        if res.get("lean4") is not None:
            raise ValueError("Firewall 2 violation in Op 14 kernel response: stratum S2 emitted lean4")

    # Independent goal SHA-256 integrity (`independent_goal_sha256 == goal_sha256`).
    goal_sha_verified = False
    if kernel_verified:
        indep_sha = res.get("independent_goal_sha256")
        goal_sha = res.get("goal_sha256")
        if not _is_sha256_hex(indep_sha) or not _is_sha256_hex(goal_sha) or indep_sha != goal_sha:
            raise ValueError(
                "Op 14 kernel response failed independent_goal_sha256 == goal_sha256 check: "
                f"independent_goal_sha256={indep_sha!r}, goal_sha256={goal_sha!r}"
            )
        theorems = res.get("theorems")
        if not isinstance(theorems, list) or not theorems:
            raise ValueError("Op 14 kernel_verified response missing non-empty 'theorems' list")
        for idx, thm in enumerate(theorems):
            if not isinstance(thm, Mapping):
                raise ValueError(f"Op 14 theorems[{idx}] must be an object")
            t_indep = thm.get("independent_goal_sha256")
            t_goal = thm.get("goal_sha256")
            if not _is_sha256_hex(t_indep) or not _is_sha256_hex(t_goal) or t_indep != t_goal:
                raise ValueError(
                    f"Op 14 theorems[{idx}] ({thm.get('name')!r}) failed "
                    f"independent_goal_sha256 == goal_sha256 check: {t_indep!r} != {t_goal!r}"
                )
        goal_sha_verified = True
    else:
        rw = res.get("refutation_witness")
        if isinstance(rw, Mapping):
            rw_indep = rw.get("independent_goal_sha256")
            rw_goal = rw.get("goal_sha256")
            if not _is_sha256_hex(rw_indep) or not _is_sha256_hex(rw_goal) or rw_indep != rw_goal:
                raise ValueError(
                    "Op 14 refutation_witness failed independent_goal_sha256 == goal_sha256 check: "
                    f"independent_goal_sha256={rw_indep!r}, goal_sha256={rw_goal!r}"
                )
            goal_sha_verified = True

    return goal_sha_verified


def verify_envelope_in_kernel(
    envelope: UnfoldingObservationEnvelope | Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    wasm_path: Path | str | None = None,
    export_lean: bool = False,
    emit_goal_dcert: bool = False,
) -> dict[str, Any]:
    """Verify a ``daoli-obs-v1`` envelope in live ``daoli_cgg_wasm`` Op 14 -> frozen ``daoli-kernel``.

    Validates:
    - Envelope normalization (zero floats, FW1 ``NEVER_CERTIFIED_BY_FINITE_LOGS``, FW2 ``S3``/``U``
      ``lean_anchors == []``) before invoking WASM.
    - Exact-rational JSON wire encoding/decoding via ``daoli.wasm_client``
      (``parse_float_as_fraction=True``).
    - Post-invocation FW1, FW2, and ``independent_goal_sha256 == goal_sha256`` integrity checks
      (raising ``ValueError`` on any mismatch or firewall breach).
    """
    env = normalize_envelope(envelope)
    if env.stratum in ("S3", "U") and (env.lean_anchors or env.op14_payload.get("lean_anchors")):
        raise ValueError(
            f"Firewall 2 violation (Dynamics ⊭ Orientation): stratum {env.stratum} "
            "envelope cannot declare lean_anchors"
        )

    payload = sanitize_no_floats(dict(env.op14_payload), "op14_payload")
    if export_lean:
        payload["export_lean"] = True
    if emit_goal_dcert:
        payload["emit_goal_dcert"] = True

    res = _invoke_wasm_backend(
        "cgg",
        14,
        payload,
        repo_root=repo_root,
        node_bin=node_bin,
        wasm_path=wasm_path,
    )
    if res.get("status") in ("WASM_UNAVAILABLE", "WASM_ERROR"):
        return {
            "schema": SCHEMA_VERSION,
            "source_module": env.source_module,
            "stratum": env.stratum,
            "verdict": env.verdict,
            "overall_certification": OVERALL_CERTIFICATION,
            "lean_anchors": list(env.lean_anchors),
            "ok": False,
            "status": str(res["status"]),
            "kernel_verified": False,
            "independent_goal_sha256": None,
            "goal_sha256": None,
            "goal_sha256_verified": False,
            "fw1_verified": True,
            "fw2_verified": True,
            "error": res.get("error"),
            "op14_result": res,
        }

    goal_sha_verified = _validate_kernel_op14_response(env, res)
    indep_sha = res.get("independent_goal_sha256")
    goal_sha = res.get("goal_sha256")
    if indep_sha is None and isinstance(res.get("refutation_witness"), Mapping):
        indep_sha = res["refutation_witness"].get("independent_goal_sha256")
        goal_sha = res["refutation_witness"].get("goal_sha256")

    return {
        "schema": SCHEMA_VERSION,
        "source_module": env.source_module,
        "stratum": env.stratum,
        "verdict": env.verdict,
        "overall_certification": OVERALL_CERTIFICATION,
        "lean_anchors": list(env.lean_anchors),
        "ok": bool(res.get("ok", False)),
        "status": str(res.get("status", "WIRE_ERROR")),
        "kernel_verified": bool(res.get("kernel_verified", False)),
        "independent_goal_sha256": indep_sha,
        "goal_sha256": goal_sha,
        "goal_sha256_verified": goal_sha_verified,
        "fw1_verified": True,
        "fw2_verified": True,
        "op14_result": res,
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
    "MAX_OP14_SUPPORT_FLOWS",
    "MAX_OP14_SUPPORT_FLOW_DEN",
    "MAX_OP14_SUPPORT_FLOW_NAT",
    "OP14_THEOREM_TARGETS",
    "OVERALL_CERTIFICATION",
    "SCHEMA_VERSION",
    "UnfoldingObservationEnvelope",
    "VALID_SOURCE_MODULES",
    "VALID_STRATA",
    "VALID_TARGET_BRANCHES",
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
    "verify_envelope_in_kernel",
    "verify_via_wasm",
]
