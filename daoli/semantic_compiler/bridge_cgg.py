"""Python-to-CGG/WASM wire bridge for ``SemExpr`` and ``VerbSchema`` (``PRC8 v3``).

Translates ``daoli.semantic_compiler.algebra.SemExpr`` trees and
``daoli.semantic_compiler.verb_schemas.VerbSchema`` definitions into pure,
JSON-serializable ``daoli-cgg`` (``cgg-wall3-v1`` / ``cgg-v3.1``) wire
dictionaries:

- Preserves epistemic ``Stratum`` (``S1`` / ``S2`` / ``S3`` / ``U``) and
  offer/effect-variable taint sets.
- Enforces Firewall 2 ``lean_anchors == ()`` on ``S3`` and ``U``.
- Preserves ``OperatorKind.UNMAPPED_YET`` (``依然未知``) per Rule 2, never
  collapsing unknown glyphs into deadwood.
- Maps polarity-aware Firewall 2 and reading-import diagnostics cleanly to
  ``daoli-cgg`` error codes (``E-CGG-FW2-TAINT``, ``E-CGG-FW2-OFFER-BODY``).
- Maps verb roles onto ``daoli-cgg``'s ``23 -> 11 -> 8`` ``RoleSlot``
  retraction alongside exact rational (``Fraction``) serialization.
- Sends ``SemExpr`` wires to ``daoli_cgg_wasm.wasm`` Op 12 and ``VerbSchema``
  specs to Op 13 (``verify_verb_schema_via_cgg_wasm``), with Python/Rust
  differential checks for both.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals).
"""

from __future__ import annotations

import base64
import json
import os
import shutil
import subprocess
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    polarity_check_fw2,
)
from .situation import (
    Coupling,
    RelationalState,
    Situation,
    UnfoldingState,
)
from .verb_schemas import (
    AddEdge,
    AddEntity,
    AllowTransitions,
    BindCoupling,
    DeltaAttr,
    GraphOp,
    MergeEntities,
    Precondition,
    RemoveEdge,
    RemoveEntity,
    RestrictTransitions,
    SetAttr,
    SetView,
    SplitEntity,
    UpdateSupport,
    VerbSchema,
)


@dataclass(frozen=True, slots=True)
class CombinatorSpec:
    """Metadata matching ``daoli-cgg::ir::CombinatorSymbol`` (ConstId 1..=23)."""

    const_id: int
    symbol: str
    kernel_decl: str
    group: str
    binary: bool


_COMBINATOR_TABLE: dict[str, CombinatorSpec] = {
    "Core.Root": CombinatorSpec(1, "Core.Root", "Core_Root", "leaf", False),
    "K1.Pi": CombinatorSpec(2, "K1.Pi", "K1_Pi", "K_1", True),
    "K1.Lam": CombinatorSpec(3, "K1.Lam", "K1_Lam", "K_1", True),
    "K1.App": CombinatorSpec(4, "K1.App", "K1_App", "K_1", True),
    "K1.Let": CombinatorSpec(5, "K1.Let", "K1_Let", "K_1", True),
    "K2.SigmaRefine": CombinatorSpec(6, "K2.SigmaRefine", "K2_SigmaRefine", "K_2", True),
    "K2.Restrict": CombinatorSpec(7, "K2.Restrict", "K2_Restrict", "K_2", True),
    "K2.ProjDom": CombinatorSpec(8, "K2.ProjDom", "K2_ProjDom", "K_2", False),
    "K2.ProjCod": CombinatorSpec(9, "K2.ProjCod", "K2_ProjCod", "K_2", False),
    "K3.Prod": CombinatorSpec(10, "K3.Prod", "K3_Prod", "K_3", True),
    "K3.Meet": CombinatorSpec(11, "K3.Meet", "K3_Meet", "K_3", True),
    "K3.Swap": CombinatorSpec(12, "K3.Swap", "K3_Swap", "K_3", False),
    "K4.ContextEq": CombinatorSpec(13, "K4.ContextEq", "K4_ContextEq", "K_4", False),
    "K4.ExactSummary": CombinatorSpec(14, "K4.ExactSummary", "K4_ExactSummary", "K_4", False),
    "K4.FiberPin": CombinatorSpec(15, "K4.FiberPin", "K4_FiberPin", "K_4", False),
    "K4.OpSeq": CombinatorSpec(16, "K4.OpSeq", "K4_OpSeq", "K_4", True),
    "K5.Lfp": CombinatorSpec(17, "K5.Lfp", "K5_Lfp", "K_5", False),
    "K5.Gfp": CombinatorSpec(18, "K5.Gfp", "K5_Gfp", "K_5", False),
    "K5.Box": CombinatorSpec(19, "K5.Box", "K5_Box", "K_5", True),
    "K5.Reach": CombinatorSpec(20, "K5.Reach", "K5_Reach", "K_5", False),
    "K6a.MonitorFW1": CombinatorSpec(21, "K6a.MonitorFW1", "K6a_MonitorFW1", "K_6a", False),
    "K6b.OfferFW2": CombinatorSpec(22, "K6b.OfferFW2", "K6b_OfferFW2", "K_6b", False),
    "K6c.QuoteWall4": CombinatorSpec(23, "K6c.QuoteWall4", "K6c_QuoteWall4", "K_6c", False),
}

_OPERATOR_TO_COMBINATOR: dict[OperatorKind, str] = {
    OperatorKind.CARRIER: "Core.Root",
    OperatorKind.PRED: "K1.App",
    OperatorKind.REL: "K1.App",
    OperatorKind.VERB_ACTION: "K1.App",
    OperatorKind.OBSERVE: "K4.ContextEq",
    OperatorKind.DO_INTERVENE: "K1.App",
    OperatorKind.PERSPECTIVE: "K1.App",
    OperatorKind.UNFOLD: "K1.App",
    OperatorKind.REIFY: "K1.Lam",
    OperatorKind.RESTRICT: "K2.Restrict",
    OperatorKind.PRODUCT: "K3.Prod",
    OperatorKind.MEET: "K3.Meet",
    OperatorKind.QUOTIENT: "K4.ExactSummary",
    OperatorKind.FIXPOINT: "K5.Gfp",
    OperatorKind.QUANT: "K1.Pi",
    OperatorKind.NOT: "K1.App",
    OperatorKind.AND: "K3.Meet",
    OperatorKind.OR: "K3.Meet",
    OperatorKind.IMPLIES: "K1.App",
    OperatorKind.IFF: "K1.App",
    OperatorKind.DEF_EQ: "K4.ContextEq",
    OperatorKind.COMPARE: "K1.App",
    OperatorKind.FW1_WINDOW: "K6a.MonitorFW1",
    OperatorKind.FW2_OFFER: "K6b.OfferFW2",
    OperatorKind.META_QUOTE: "K6c.QuoteWall4",
    OperatorKind.UNMAPPED_YET: "Core.Root",
}

_OPERATOR_TO_CGG_KIND: dict[OperatorKind, str] = {
    OperatorKind.CARRIER: "Root",
    OperatorKind.PRED: "RolePred",
    OperatorKind.REL: "Meet",
    OperatorKind.VERB_ACTION: "ValenceAct",
    OperatorKind.OBSERVE: "FreshRead",
    OperatorKind.DO_INTERVENE: "ValenceAct",
    OperatorKind.PERSPECTIVE: "ValenceAct",
    OperatorKind.UNFOLD: "Unfold",
    OperatorKind.REIFY: "Reify",
    OperatorKind.RESTRICT: "Restrict",
    OperatorKind.PRODUCT: "Prod",
    OperatorKind.MEET: "Meet",
    OperatorKind.QUOTIENT: "QuotPack",
    OperatorKind.FIXPOINT: "Redup",
    OperatorKind.QUANT: "Forall",
    OperatorKind.NOT: "Not",
    OperatorKind.AND: "Meet",
    OperatorKind.OR: "Seq",
    OperatorKind.IMPLIES: "Implies",
    OperatorKind.IFF: "Implies",
    OperatorKind.DEF_EQ: "WitnessTag",
    OperatorKind.COMPARE: "RoleApp",
    OperatorKind.FW1_WINDOW: "Monitor",
    OperatorKind.FW2_OFFER: "OfferNode",
    OperatorKind.META_QUOTE: "QuoteGate",
    OperatorKind.UNMAPPED_YET: "UnmappedYet",
}

# Retraction matching `daoli-cgg::ir::ZhRoleSlot::project_to_cgg11` and `RoleSlot::to_kernel`.
# `SemExpr` role names are mapped so that they invert
# `bridge_zh_grammar.CGG11_TO_SEMANTIC_ROLE`: the semantic-compiler `target`
# is the affected object (cgg11 `patient`), and `recipient` is the goal
# (cgg11 `target`). Raw zh23 names (`patient`, `src`, `dst`, ...) keep
# `daoli.zh_grammar.ZH23_TO_CGG11`.
_ROLE_TO_CGG11: dict[str, str] = {
    "subject": "subject",
    "head": "subject",
    "agent": "agent",
    "src": "agent",
    "source": "agent",
    "left": "agent",
    "lhs": "agent",
    "observer": "agent",
    "patient": "patient",
    "target": "patient",
    "observed": "patient",
    "dst": "patient",
    "right": "patient",
    "rhs": "patient",
    "arg": "patient",
    "value": "patient",
    "prop": "patient",
    "owner": "patient",
    "means": "means",
    "recipient": "target",
    "direction": "target",
    "live": "context",
    "ctx": "context",
    "context": "context",
    "mod": "context",
    "modifier": "context",
    "rel": "rel",
    "step_rel": "rel",
    "scale": "scale",
    "domain": "domain",
    "summary": "result",
    "result": "result",
    "effect": "result",
    "pred": "body",
    "predicate": "body",
    "body": "body",
}

_CGG11_TO_KERNEL8: dict[str, str] = {
    "body": "Any",
    "context": "Premise",
    "agent": "Witness",
    "domain": "Domain",
    "patient": "Value",
    "means": "Proof",
    "target": "Motive",
    "result": "Elim",
    "subject": "Domain",
    "rel": "Premise",
    "scale": "Domain",
}


def _reject_float(value: Any, path: str) -> Any:
    """Recursively normalize Python values to JSON-safe exact values; reject ``float``."""
    if isinstance(value, float):
        raise TypeError(f"{path} must not contain float; use int or Fraction")
    if isinstance(value, Fraction):
        return f"{value.numerator}/{value.denominator}"
    if value is None or isinstance(value, (bool, int, str)):
        return value
    if isinstance(value, (tuple, list)):
        return [_reject_float(item, f"{path}[]") for item in value]
    if isinstance(value, dict):
        return {
            str(k): _reject_float(v, f"{path}.{k}")
            for k, v in value.items()
        }
    return str(value)


def _enforce_no_forbidden_anchors(expr: SemExpr) -> None:
    """Enforce ``lean_anchors == ()`` across every ``S3``, ``U``, and ``FW2_OFFER`` node."""
    stack: list[SemExpr] = [expr]
    seen: set[int] = set()
    while stack:
        node = stack.pop()
        nid = id(node)
        if nid in seen:
            continue
        seen.add(nid)
        if node.taint.stratum in (Stratum.S3, Stratum.U) and node.lean_anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {node.taint.stratum.value} node {node.label!r} cannot carry lean_anchors",
            )
        if node.kind is OperatorKind.FW2_OFFER and node.lean_anchors:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"FW2_OFFER node {node.label!r} cannot carry lean_anchors",
            )
        for child in node.args:
            stack.append(child)
        for _, role_val in node.roles:
            stack.append(role_val)


def operator_to_combinator(
    kind: OperatorKind,
    *,
    meta: tuple[tuple[str, Any], ...] = (),
) -> CombinatorSpec:
    """Resolve ``OperatorKind`` (and optional redup metadata) to ``CombinatorSpec``."""
    if kind is OperatorKind.FIXPOINT:
        meta_map = dict(meta)
        if str(meta_map.get("redup_mode", "")).lower() == "lfp":
            return _COMBINATOR_TABLE["K5.Lfp"]
    symbol_name = _OPERATOR_TO_COMBINATOR[kind]
    return _COMBINATOR_TABLE[symbol_name]


def map_fw2_error(error_message: str) -> dict[str, str]:
    """Map Python ``algebra.py`` FW2/U error strings onto ``daoli-cgg`` error codes.

    Accepts both the ``"CODE: detail"`` strings returned by
    ``polarity_check_fw2`` and the ``"[CODE] detail"`` form of a raised
    ``FirewallError``.
    """
    text = error_message.strip()
    if text.startswith("[") and "]" in text:
        code_part, _, detail_part = text[1:].partition("]")
        text = f"{code_part.strip()}: {detail_part.strip()}"
    if "lean_anchors" in text and "FW2_OFFER" in text:
        python_code = "E-FW2-SMUGGLE"
        cgg_code = "E-CGG-FW2-OFFER-BODY"
    elif text.startswith("E-READ-IMPORT") or "[U]" in text:
        python_code = "E-READ-IMPORT"
        cgg_code = "E-CGG-FW2-TAINT"
    elif text.startswith("E-FW2-SMUGGLE"):
        python_code = "E-FW2-SMUGGLE"
        cgg_code = "E-CGG-FW2-TAINT"
    else:
        python_code = "E-FW2-VIOLATION"
        cgg_code = "E-CGG-FW2-TAINT"
    return {
        "code": cgg_code,
        "python_code": python_code,
        "message": text,
    }


def _contains_fw2_denial(expr: SemExpr) -> bool:
    """Detect whether ``expr`` contains a negated ``S1/S2 -> S3`` entailment."""
    def _is_dyn(node: SemExpr) -> bool:
        return node.taint.stratum in (Stratum.S1, Stratum.S2) and not node.taint.offers

    def _is_offer(node: SemExpr) -> bool:
        return (
            node.taint.stratum is Stratum.S3
            or bool(node.taint.offers)
            or node.kind is OperatorKind.FW2_OFFER
        )

    def _walk(node: SemExpr, is_neg: bool) -> bool:
        if node.kind is OperatorKind.NOT:
            return any(_walk(child, not is_neg) for child in node.args)
        if node.kind is OperatorKind.IMPLIES and len(node.args) >= 2:
            lhs, rhs = node.args[0], node.args[1]
            if is_neg and _is_dyn(lhs) and _is_offer(rhs):
                return True
            return _walk(lhs, not is_neg) or _walk(rhs, is_neg)
        return any(_walk(child, is_neg) for child in node.args)

    return _walk(expr, False)


def check_cgg_fw2(expr: SemExpr) -> dict[str, Any]:
    """Run polarity-aware Firewall 2 verification and map diagnostics to CGG codes.

    Anchor smuggling (``lean_anchors`` on ``S3`` / ``U`` / ``FW2_OFFER``) is
    reported as ``ok == False`` here; ``expr_to_cgg_wire(raise_on_fw2=True)``
    turns any reported error into a ``FirewallError``.
    """
    try:
        _enforce_no_forbidden_anchors(expr)
        fw_ok, raw_errors = polarity_check_fw2(expr)
    except FirewallError as exc:
        mapped = map_fw2_error(str(exc))
        return {
            "ok": False,
            "fw2_meta_denial": False,
            "errors": [mapped],
        }
    mapped_errors = [map_fw2_error(err) for err in raw_errors]
    meta_denial = bool(fw_ok and _contains_fw2_denial(expr))
    return {
        "ok": bool(fw_ok),
        "fw2_meta_denial": meta_denial,
        "errors": mapped_errors,
    }


def _serialize_taint(taint: Taint) -> dict[str, Any]:
    return {
        "stratum": taint.stratum.value,
        "offers": sorted(taint.offers),
        "eff_vars": sorted(taint.eff_vars),
    }


def _surface_hint(expr: SemExpr) -> str:
    """Produce a deterministic ASCII/surface hint aligned with ``daoli-cgg`` syntax."""
    if expr.kind is OperatorKind.UNMAPPED_YET:
        return f"unmapped_yet({expr.label})"
    if expr.kind is OperatorKind.FW2_OFFER:
        meta_map = dict(expr.meta)
        offer_id = meta_map.get("offer_id", expr.label)
        return f"offer[{offer_id}, {expr.label}]"
    if expr.kind is OperatorKind.FW1_WINDOW:
        meta_map = dict(expr.meta)
        horizon = meta_map.get("horizon", 0)
        return f"monitor[fw1, {horizon}](...)"
    if expr.kind is OperatorKind.META_QUOTE:
        return f"quote[U]({expr.label})"
    return expr.label


def _lower_node(expr: SemExpr) -> dict[str, Any]:
    spec = operator_to_combinator(expr.kind, meta=expr.meta)
    cgg_kind = _OPERATOR_TO_CGG_KIND[expr.kind]
    meta_clean = _reject_float(dict(expr.meta), f"SemExpr({expr.label!r}).meta")
    is_unmapped = expr.kind is OperatorKind.UNMAPPED_YET
    anchors = list(expr.lean_anchors)

    node: dict[str, Any] = {
        "cgg_kind": cgg_kind,
        "operator_kind": expr.kind.value,
        "label": expr.label,
        "combinator_symbol": spec.symbol,
        "kernel_decl": spec.kernel_decl,
        "const_id": spec.const_id,
        "wall3_generator": spec.group,
        "stratum": expr.taint.stratum.value,
        "taint": _serialize_taint(expr.taint),
        "lean_anchors": anchors,
        "unmapped_yet": is_unmapped,
        "epistemic_status": "依然未知" if is_unmapped else "mapped",
        "surface_hint": _surface_hint(expr),
        "meta": meta_clean,
        "args": [_lower_node(arg) for arg in expr.args],
        "roles": {
            role_name: {
                "cgg11_role": _ROLE_TO_CGG11.get(role_name, "body"),
                "kernel8_role": _CGG11_TO_KERNEL8[_ROLE_TO_CGG11.get(role_name, "body")],
                "expr": _lower_node(role_expr),
            }
            for role_name, role_expr in expr.roles
        },
        # JSON objects lose insertion order on the Rust side (`BTreeMap`); this list
        # lets `daoli-cgg` Op 12 walk roles in the same order as `polarity_check_fw2`.
        "role_order": [role_name for role_name, _ in expr.roles],
    }
    return node


def expr_to_cgg_wire(
    expr: SemExpr,
    *,
    raise_on_fw2: bool = False,
) -> dict[str, Any]:
    """Map a ``SemExpr`` tree into a ``daoli-cgg``-compatible JSON/dict IR payload.

    Enforces ``lean_anchors == ()`` on ``S3``/``U``, preserves ``UNMAPPED_YET``
    (``依然未知``) per Rule 2, preserves ``Stratum`` (``S1``/``S2``/``S3``/``U``),
    and attaches mapped Firewall 2 diagnostics. When ``raise_on_fw2=True``, any
    Firewall 2 or reading-import violation raises ``FirewallError``.
    """
    fw2 = check_cgg_fw2(expr)
    if raise_on_fw2 and not fw2["ok"]:
        first = fw2["errors"][0]
        raise FirewallError(first["code"], first["message"])

    ast_wire = _lower_node(expr)
    stratum = expr.taint.stratum
    return {
        "schema_version": "cgg-wall3-v1",
        "ok": fw2["ok"],
        "stratum": stratum.value,
        "taint": _serialize_taint(expr.taint),
        "kernel_admissible": bool(fw2["ok"] and stratum is not Stratum.U),
        "fw2_meta_denial": fw2["fw2_meta_denial"],
        "errors": fw2["errors"],
        "overall_certification": OVERALL_CERTIFICATION,
        "combinator_symbol": ast_wire["combinator_symbol"],
        "const_id": ast_wire["const_id"],
        "wall3_generator": ast_wire["wall3_generator"],
        "ast": ast_wire,
    }


def _serialize_precondition(pre: Precondition) -> dict[str, Any]:
    val = _reject_float(pre.target_or_value, f"Precondition({pre.key_or_rel!r}).target_or_value")
    return {
        "kind": pre.kind,
        "subject": pre.subject,
        "key_or_rel": pre.key_or_rel,
        "target_or_value": val,
        "negate": pre.negate,
    }


def _serialize_graph_op(op: GraphOp) -> dict[str, Any]:
    if isinstance(op, AddEntity):
        return {"op": "add_entity", "entity": op.entity, "kind": op.kind}
    if isinstance(op, RemoveEntity):
        return {"op": "remove_entity", "entity": op.entity}
    if isinstance(op, SplitEntity):
        return {
            "op": "split_entity",
            "source": op.source,
            "parts": list(op.parts),
            "part_rel": op.part_rel,
        }
    if isinstance(op, MergeEntities):
        return {
            "op": "merge_entities",
            "parts": list(op.parts),
            "target": op.target,
            "seam_attr": op.seam_attr,
        }
    if isinstance(op, AddEdge):
        return {"op": "add_edge", "rel": op.rel, "src": op.src, "dst": op.dst}
    if isinstance(op, RemoveEdge):
        return {"op": "remove_edge", "rel": op.rel, "src": op.src, "dst": op.dst}
    if isinstance(op, SetAttr):
        return {
            "op": "set_attr",
            "entity": op.entity,
            "key": op.key,
            "value": _reject_float(op.value, f"SetAttr({op.key!r}).value"),
        }
    if isinstance(op, DeltaAttr):
        return {
            "op": "delta_attr",
            "entity": op.entity,
            "key": op.key,
            "delta": _reject_float(op.delta, f"DeltaAttr({op.key!r}).delta"),
            "delta_role": op.delta_role,
        }
    if isinstance(op, SetView):
        return {
            "op": "set_view",
            "viewer": op.viewer,
            "target": op.target,
            "key": op.key,
            "value": _reject_float(op.value, f"SetView({op.key!r}).value"),
        }
    if isinstance(op, RestrictTransitions):
        return {
            "op": "restrict_transitions",
            "entity": op.entity,
            "blocked_actions": list(op.blocked_actions),
        }
    if isinstance(op, BindCoupling):
        return {
            "op": "bind_coupling",
            "observer": op.observer,
            "observed": op.observed,
            "key": op.key,
            "value": _reject_float(op.value, f"BindCoupling({op.key!r}).value"),
            "disturbance": [
                [str(dk), _reject_float(dv, f"BindCoupling.disturbance[{dk!r}]")]
                for dk, dv in op.disturbance
            ],
        }
    if isinstance(op, UpdateSupport):
        return {
            "op": "update_support",
            "source": op.source,
            "sink": op.sink,
            "channel": op.channel,
            "delta": _reject_float(op.delta, f"UpdateSupport({op.channel!r}).delta"),
        }
    return {
        "op": "allow_transitions",
        "entity": op.entity,
        "allowed_actions": list(op.allowed_actions),
    }


def _is_pure_observe_schema(schema: VerbSchema) -> bool:
    if not schema.effects:
        return False
    for op in schema.effects:
        if isinstance(op, SetView):
            continue
        if isinstance(op, BindCoupling) and len(op.disturbance) == 0:
            continue
        if isinstance(op, AddEdge) and op.rel == "observed_by":
            continue
        return False
    return True


def verb_schema_to_cgg_spec(
    schema: VerbSchema,
    *,
    stratum: Stratum = Stratum.S1,
) -> dict[str, Any]:
    """Map a ``VerbSchema`` into a ``daoli-cgg``-compatible specification dict.

    Enforces ``lean_anchors == ()`` when ``stratum`` is ``S3`` or ``U``,
    rejects ``float`` payloads (serializing ``Fraction`` exactly as ``"p/q"``),
    and emits ``daoli-cgg`` ``23 -> 11 -> 8`` role retraction mappings.
    """
    if stratum in (Stratum.S3, Stratum.U) and schema.lean_anchors:
        raise FirewallError(
            "E-FW2-SMUGGLE",
            f"Stratum {stratum.value} VerbSchema {schema.name!r} cannot declare lean_anchors",
        )
    return _build_verb_schema_spec(schema, stratum)


def _build_verb_schema_spec(schema: VerbSchema, stratum: Stratum) -> dict[str, Any]:
    """Unfiltered ``verb_schema_to_cgg_spec`` body (no Firewall 2 raise).

    ``daoli-cgg`` Op 13 receives this form so that Rust re-checks Firewall 2
    independently of Python, as Op 12 does for the unfiltered ``SemExpr`` wire.
    """
    is_observe = _is_pure_observe_schema(schema)
    op_kind = OperatorKind.OBSERVE if is_observe else OperatorKind.VERB_ACTION
    spec = operator_to_combinator(op_kind)

    role_bindings = [
        {
            "role": role,
            "cgg11_role": _ROLE_TO_CGG11.get(role, "body"),
            "kernel8_role": _CGG11_TO_KERNEL8[_ROLE_TO_CGG11.get(role, "body")],
        }
        for role in schema.roles
    ]

    return {
        "schema_version": "cgg-wall3-v1",
        "name": schema.name,
        "verb": schema.name,
        "source": schema.source,
        "stratum": stratum.value,
        "operator_kind": op_kind.value,
        "combinator_symbol": spec.symbol,
        "kernel_decl": spec.kernel_decl,
        "const_id": spec.const_id,
        "wall3_generator": spec.group,
        "roles": list(schema.roles),
        "role_retraction": role_bindings,
        "preconditions": [_serialize_precondition(p) for p in schema.preconditions],
        "effects": [_serialize_graph_op(op) for op in schema.effects],
        "summary_zh": schema.summary_zh,
        "lean_anchors": list(schema.lean_anchors),
        "kernel_admissible": stratum is not Stratum.U,
    }


# ---------------------------------------------------------------------------
# `daoli-cgg` WASM Op 12: SemExpr wire -> Rust FW2 re-check -> daoli-kernel DCERT
# ---------------------------------------------------------------------------

CGG_WIRE_OP: int = 12
CGG_WASM_RELPATH: tuple[str, ...] = (
    "daoli-wasm",
    "target",
    "wasm32-unknown-unknown",
    "release",
    "daoli_cgg_wasm.wasm",
)
_PINNED_NODE = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
_CGG_WASM_TIMEOUT_SECONDS: int = 120

# Statuses shared with `daoli-cgg/src/wire_v1.rs` and `daoli-cgg/src/unfolding_cert.rs`.
STATUS_SHAPE_AND_TAINT_CHECKED: str = "SHAPE_AND_TAINT_CHECKED"
STATUS_FINITE_MODEL_PROPERTY_PROVED: str = "FINITE_MODEL_PROPERTY_PROVED"
STATUS_NORMATIVE_OFFER_UNANCHORED: str = "NORMATIVE_OFFER_UNANCHORED"
STATUS_KERNEL_VERIFIED: str = "KERNEL_VERIFIED"
STATUS_UNMAPPED_YET: str = "UNDECIDED_UNMAPPED_YET"
STATUS_REJECTED_FW2: str = "REJECTED_FW2"
STATUS_REJECTED_READING_U: str = "REJECTED_READING_U"
STATUS_KERNEL_ADMISSIBLE: str = "KERNEL_ADMISSIBLE"
STATUS_WASM_UNAVAILABLE: str = "WASM_UNAVAILABLE"
STATUS_BRIDGE_ERROR: str = "BRIDGE_ERROR"
STATUS_WIRE_ERROR: str = "WIRE_ERROR"
ENVIRONMENT_STATUSES: frozenset[str] = frozenset({STATUS_WASM_UNAVAILABLE, STATUS_BRIDGE_ERROR})

# Inline Node 23 runner: user data stays opaque (base64) to JavaScript; the module
# must validate and declare zero imports before it is instantiated.
_CGG_OP_RUNNER = r"""
const fs = require('node:fs');
const req = JSON.parse(fs.readFileSync(0, 'utf8'));
const bytes = fs.readFileSync(req.wasm_path);
if (!WebAssembly.validate(bytes)) {
  console.error('daoli_cgg_wasm.wasm failed WebAssembly.validate');
  process.exit(4);
}
const mod = new WebAssembly.Module(bytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  console.error('daoli_cgg_wasm.wasm has forbidden imports: ' + imports.length);
  process.exit(4);
}
const inst = new WebAssembly.Instance(mod, {});
const e = inst.exports;
const data = Buffer.from(req.input_b64, 'base64');
const ptr = e.daoli_alloc(data.length) >>> 0;
new Uint8Array(e.memory.buffer, ptr, data.length).set(data);
const packed = BigInt.asUintN(64, BigInt(e.daoli_invoke(req.op, ptr, data.length)));
if (packed === 0n) {
  console.error('daoli_invoke rejected the input frame');
  process.exit(4);
}
const outPtr = Number(packed >> 32n);
const outLen = Number(packed & 0xffffffffn);
const out = Buffer.from(new Uint8Array(e.memory.buffer, outPtr, outLen));
process.stdout.write(JSON.stringify({
  imports: imports.length,
  byte_length: bytes.length,
  result_b64: out.toString('base64'),
}));
"""


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def cgg_wasm_path(repo_root: Path | None = None) -> Path:
    """Return ``<repo_root>/daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm``."""
    root = Path(repo_root) if repo_root is not None else _default_repo_root()
    return root.joinpath(*CGG_WASM_RELPATH)


def _resolve_node(node_bin: str | None) -> str:
    if node_bin:
        return node_bin
    if _PINNED_NODE.is_file() and os.access(_PINNED_NODE, os.X_OK):
        return str(_PINNED_NODE)
    found = shutil.which("node")
    if found is None:
        raise RuntimeError("daoli-cgg WASM verification requires Node 23 on PATH")
    return found


def _reject_nonfinite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def invoke_cgg_wasm_op(
    op: int,
    payload: Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Run one ``daoli_cgg_wasm.wasm`` op (zero imports enforced) and parse its JSON exactly.

    Raises ``FileNotFoundError`` when the WASM is not built, ``RuntimeError`` when Node
    or the module refuses the request, and ``ValueError`` on a malformed response.
    """
    wasm = cgg_wasm_path(repo_root)
    if not wasm.is_file():
        raise FileNotFoundError(f"daoli-cgg WASM not built at {wasm}")
    body = json.dumps(
        _reject_float(dict(payload), "cgg_payload"),
        ensure_ascii=False,
        allow_nan=False,
        separators=(",", ":"),
    ).encode("utf-8")
    request = {
        "wasm_path": str(wasm),
        "op": int(op),
        "input_b64": base64.b64encode(body).decode("ascii"),
    }
    proc = subprocess.run(
        [_resolve_node(node_bin), "-e", _CGG_OP_RUNNER],
        input=json.dumps(request).encode("utf-8"),
        capture_output=True,
        timeout=_CGG_WASM_TIMEOUT_SECONDS,
    )
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", "replace").strip()
        raise RuntimeError(detail or f"daoli-cgg WASM runner exited with status {proc.returncode}")
    envelope = json.loads(proc.stdout.decode("utf-8"))
    if not isinstance(envelope, dict) or envelope.get("imports") != 0:
        raise RuntimeError("daoli-cgg WASM runner did not confirm zero imports")
    raw = base64.b64decode(str(envelope.get("result_b64", "")), validate=True)
    result = json.loads(
        raw.decode("utf-8"),
        parse_float=Fraction,
        parse_constant=_reject_nonfinite_constant,
    )
    if not isinstance(result, dict):
        raise ValueError("daoli-cgg WASM returned a non-object JSON value")
    return result


def _bridge_failure(status: str, code: str, message: str) -> dict[str, Any]:
    return {
        "ok": False,
        "schema_version": "cgg-wall3-v1",
        "status": status,
        "kernel_verified": False,
        "error": {"code": code, "message": message},
        "error_codes": [code],
        "overall_certification": OVERALL_CERTIFICATION,
    }


def verify_expr_via_cgg_wasm(
    expr_or_wire: SemExpr | Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    export_lean: bool = False,
    node_bin: str | None = None,
    raise_on_fw2: bool = False,
) -> dict[str, Any]:
    """Verify a ``SemExpr`` (or a ``cgg-wall3-v1`` wire dict) through ``daoli-cgg`` WASM Op 12.

    By default the unfiltered wire (``raise_on_fw2=False``) is sent, so Rust re-checks
    Firewall 2 independently of Python; ``raise_on_fw2=True`` raises ``FirewallError``
    on a Python-side FW2 failure before any WASM call. The returned dict is the parsed
    Op 12 JSON (``parse_float=Fraction``) with ``status`` one of ``KERNEL_VERIFIED``,
    ``UNDECIDED_UNMAPPED_YET``, ``REJECTED_FW2``, ``REJECTED_READING_U``,
    ``KERNEL_REJECTED``, ``WIRE_ERROR``, or an environment status
    (``WASM_UNAVAILABLE`` / ``BRIDGE_ERROR``).
    """
    if isinstance(expr_or_wire, SemExpr):
        wire = expr_to_cgg_wire(expr_or_wire, raise_on_fw2=raise_on_fw2)
    elif isinstance(expr_or_wire, Mapping):
        wire = dict(expr_or_wire)
        if raise_on_fw2 and wire.get("ok") is False:
            errors = wire.get("errors") or [{}]
            first = errors[0] if isinstance(errors[0], Mapping) else {}
            raise FirewallError(
                str(first.get("code", "E-CGG-FW2-TAINT")),
                str(first.get("message", "wire reports a Firewall 2 violation")),
            )
    else:
        raise TypeError("verify_expr_via_cgg_wasm expects a SemExpr or a cgg-wall3-v1 mapping")

    payload = dict(wire)
    payload["export_lean"] = bool(export_lean)
    try:
        result = invoke_cgg_wasm_op(
            CGG_WIRE_OP,
            payload,
            repo_root=repo_root,
            node_bin=node_bin,
        )
    except FileNotFoundError as exc:
        return _bridge_failure(STATUS_WASM_UNAVAILABLE, "E-CGG-WASM-UNAVAILABLE", str(exc))
    except (OSError, RuntimeError, ValueError, TypeError, subprocess.SubprocessError) as exc:
        return _bridge_failure(STATUS_BRIDGE_ERROR, "E-CGG-BRIDGE", str(exc))

    if "status" not in result:
        # Malformed wire: Op 12 answers `{"ok": false, "error": {...}}`.
        err = result.get("error")
        code = str(err.get("code")) if isinstance(err, Mapping) and err.get("code") else "E-CGG-SYNTAX"
        result["status"] = STATUS_WIRE_ERROR
        result.setdefault("error_codes", [code])
        result.setdefault("kernel_verified", False)
    result.setdefault("overall_certification", OVERALL_CERTIFICATION)
    result["engine"] = "daoli-cgg-wasm op 12"
    result["python_wire_ok"] = wire.get("ok")
    return result


def _is_unmapped_node(node: SemExpr) -> bool:
    if node.kind is OperatorKind.UNMAPPED_YET:
        return True
    meta = dict(node.meta)
    if meta.get("unmapped") is True:
        return True
    if meta.get("epistemic_status") in ("unmapped_yet", "依然未知"):
        return True
    return node.label == "依然未知"


def collect_unmapped_glyphs(expr: SemExpr) -> list[str]:
    """Unmapped (``依然未知``) glyphs in preorder (``args`` then ``roles``), first occurrence kept."""
    glyphs: list[str] = []
    seen: set[int] = set()
    stack: list[SemExpr] = [expr]
    while stack:
        node = stack.pop()
        nid = id(node)
        if nid in seen:
            continue
        seen.add(nid)
        if _is_unmapped_node(node):
            raw_glyph = dict(node.meta).get("glyph")
            glyph = raw_glyph if isinstance(raw_glyph, str) else node.label
            if glyph not in glyphs:
                glyphs.append(glyph)
        ordered = [*node.args, *(role_val for _, role_val in node.roles)]
        stack.extend(reversed(ordered))
    return glyphs


def python_cgg_verdict(expr: SemExpr) -> dict[str, Any]:
    """Python-side Op 12 verdict: FW2 first, then Rule 2, then ``[U]`` isolation."""
    fw2 = check_cgg_fw2(expr)
    glyphs = collect_unmapped_glyphs(expr)
    stratum = expr.taint.stratum
    codes = sorted({str(err["code"]) for err in fw2["errors"]})
    if not fw2["ok"]:
        ok, status, expected = False, STATUS_REJECTED_FW2, STATUS_REJECTED_FW2
    elif glyphs:
        ok, status, expected = True, STATUS_UNMAPPED_YET, STATUS_UNMAPPED_YET
    elif stratum is Stratum.U:
        ok, status, expected = False, STATUS_REJECTED_READING_U, STATUS_REJECTED_READING_U
        codes = ["E-CGG-FW2-TAINT"]
    else:
        ok, status, expected = True, STATUS_KERNEL_ADMISSIBLE, STATUS_SHAPE_AND_TAINT_CHECKED
    return {
        "ok": ok,
        "status": status,
        "expected_wasm_status": expected,
        "error_codes": codes,
        "errors": fw2["errors"],
        "fw2_meta_denial": bool(fw2["fw2_meta_denial"]),
        "unmapped_glyphs": glyphs,
        "stratum": stratum.value,
    }


def differential_check_cgg_wasm(
    expr: SemExpr,
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    export_lean: bool = False,
) -> dict[str, Any]:
    """Compare the Python verdict with ``daoli-cgg`` WASM Op 12 on the unfiltered wire.

    ``agree`` requires the same ``ok``, the expected status (Python's
    ``KERNEL_ADMISSIBLE`` must become ``KERNEL_VERIFIED`` in the kernel), the same set
    of CGG error codes, the same ``fw2_meta_denial`` when Firewall 2 passes, and the
    same unmapped glyphs when Rule 2 holds the expression open.
    """
    py = python_cgg_verdict(expr)
    wasm = verify_expr_via_cgg_wasm(
        expr,
        repo_root=repo_root,
        export_lean=export_lean,
        node_bin=node_bin,
        raise_on_fw2=False,
    )
    wasm_status = str(wasm.get("status", ""))
    raw_codes = wasm.get("error_codes")
    wasm_codes = sorted({str(c) for c in raw_codes}) if isinstance(raw_codes, list) else []
    checks: dict[str, bool] = {
        "status": wasm_status == py["expected_wasm_status"],
        "ok": bool(wasm.get("ok")) == py["ok"],
        "error_codes": wasm_codes == py["error_codes"],
    }
    if py["status"] != STATUS_REJECTED_FW2:
        checks["fw2_meta_denial"] = bool(wasm.get("fw2_meta_denial")) == py["fw2_meta_denial"]
    if py["status"] == STATUS_UNMAPPED_YET:
        raw_glyphs = wasm.get("unmapped_glyphs")
        wasm_glyphs = [str(g) for g in raw_glyphs] if isinstance(raw_glyphs, list) else []
        checks["unmapped_glyphs"] = wasm_glyphs == py["unmapped_glyphs"]
    mismatches = sorted(name for name, passed in checks.items() if not passed)
    return {
        "agree": not mismatches,
        "checks": checks,
        "mismatches": mismatches,
        "wasm_available": wasm_status not in ENVIRONMENT_STATUSES,
        "python_verdict": py,
        "wasm_result": wasm,
        "overall_certification": OVERALL_CERTIFICATION,
    }


# ---------------------------------------------------------------------------
# `daoli-cgg` WASM Op 13: VerbSchema spec -> Rust FW2 / Rule 2 / [U] -> daoli-kernel
# ---------------------------------------------------------------------------

CGG_VERB_SCHEMA_OP: int = 13

# Markers that keep a schema or slot open under Rule 2 (mirror of
# `daoli-cgg/src/wire_v1.rs::UNMAPPED_MARKERS`).
_UNMAPPED_MARKERS: frozenset[str] = frozenset({"依然未知", "unmapped_yet", "UNMAPPED_YET"})

# Field tables of the 11 `GraphOp`s in `_serialize_graph_op` order (mirror of
# `wire_v1.rs::effect_fields`): `slot` = entity slot, `name` = relation / key /
# action name, `datum` = exact value, `rational` = int or `"p/q"`.
_VERB_SCHEMA_EFFECT_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "add_entity": (("entity", "slot"), ("kind", "name")),
    "remove_entity": (("entity", "slot"),),
    "split_entity": (("source", "slot"), ("parts", "slot_list"), ("part_rel", "name")),
    "merge_entities": (("parts", "slot_list"), ("target", "slot"), ("seam_attr", "name")),
    "add_edge": (("rel", "name"), ("src", "slot"), ("dst", "slot")),
    "remove_edge": (("rel", "name"), ("src", "slot"), ("dst", "slot")),
    "set_attr": (("entity", "slot"), ("key", "name"), ("value", "datum")),
    "delta_attr": (
        ("entity", "slot"),
        ("key", "name"),
        ("delta", "rational"),
        ("delta_role", "name_opt"),
    ),
    "set_view": (("viewer", "slot"), ("target", "slot"), ("key", "name"), ("value", "datum")),
    "restrict_transitions": (("entity", "slot"), ("blocked_actions", "name_list")),
    "allow_transitions": (("entity", "slot"), ("allowed_actions", "name_list")),
}
_VERB_SCHEMA_PRECONDITION_FIELDS: tuple[tuple[str, str], ...] = (
    ("subject", "slot"),
    ("key_or_rel", "name"),
    ("target_or_value", "datum"),
)


def _is_unmapped_marker(value: Any) -> bool:
    return isinstance(value, str) and value in _UNMAPPED_MARKERS


def _is_open_token(value: Any) -> bool:
    """An identifier stays open (Rule 2) when it is empty or carries an unknown marker."""
    return isinstance(value, str) and (not value or value in _UNMAPPED_MARKERS)


def _spec_marked_unmapped(item: Mapping[str, Any]) -> bool:
    return (
        item.get("unmapped_yet") is True
        or _is_unmapped_marker(item.get("status"))
        or _is_unmapped_marker(item.get("epistemic_status"))
    )


def _spec_items(spec: Mapping[str, Any], key: str) -> list[Any]:
    raw = spec.get(key)
    return list(raw) if isinstance(raw, (list, tuple)) else []


def _scan_spec_item(
    item: Any,
    path: str,
    fields: tuple[tuple[str, str], ...],
    paths: list[str],
) -> None:
    if not isinstance(item, Mapping):
        return
    if _spec_marked_unmapped(item):
        paths.append(path)
    for field, kind in fields:
        value = item.get(field)
        fpath = f"{path}.{field}"
        if kind in ("slot", "name", "name_opt"):
            if _is_open_token(value):
                paths.append(fpath)
        elif kind in ("slot_list", "name_list"):
            if isinstance(value, (list, tuple)):
                for j, entry in enumerate(value):
                    if _is_open_token(entry):
                        paths.append(f"{fpath}[{j}]")
        elif kind == "datum" and _is_unmapped_marker(value):
            paths.append(fpath)


def collect_verb_schema_unmapped_slots(spec: Mapping[str, Any]) -> list[str]:
    """Rule 2 paths of a ``verb_schema_to_cgg_spec`` dict, in Rust Op 13 order.

    ``status`` (spec marked unknown), ``verb``, ``roles`` (no role mapped) and each
    open ``roles[i]``, ``effects`` (no precondition and no effect mapped), then each
    precondition and each effect, field by field (empty or ``依然未知`` identifiers).
    """
    paths: list[str] = []
    if _spec_marked_unmapped(spec):
        paths.append("status")
    if _is_unmapped_marker(spec.get("verb", spec.get("name"))):
        paths.append("verb")
    roles = _spec_items(spec, "roles")
    if not roles:
        paths.append("roles")
    for i, role in enumerate(roles):
        if _is_open_token(role):
            paths.append(f"roles[{i}]")
    preconditions = _spec_items(spec, "preconditions")
    effects = _spec_items(spec, "effects")
    if not preconditions and not effects:
        paths.append("effects")
    for i, pre in enumerate(preconditions):
        _scan_spec_item(pre, f"preconditions[{i}]", _VERB_SCHEMA_PRECONDITION_FIELDS, paths)
    for i, eff in enumerate(effects):
        op_name = str(eff.get("op")) if isinstance(eff, Mapping) else ""
        _scan_spec_item(eff, f"effects[{i}]", _VERB_SCHEMA_EFFECT_FIELDS.get(op_name, ()), paths)
    return paths


def python_verb_schema_verdict(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Python-side Op 13 verdict: Firewall 2 first, then Rule 2, then ``[U]`` isolation."""
    stratum = str(spec.get("stratum", ""))
    verb = str(spec.get("verb", spec.get("name", "")))
    anchors = [str(a) for a in _spec_items(spec, "lean_anchors")]
    slots = collect_verb_schema_unmapped_slots(spec)
    errors: list[dict[str, str]] = []
    if stratum in (Stratum.S3.value, Stratum.U.value) and anchors:
        errors = [
            map_fw2_error(
                f"E-FW2-SMUGGLE: Stratum {stratum} VerbSchema {verb!r} cannot declare lean_anchors"
            )
        ]
        ok, status, expected = False, STATUS_REJECTED_FW2, STATUS_REJECTED_FW2
        codes = [errors[0]["code"]]
    elif slots:
        ok, status, expected, codes = True, STATUS_UNMAPPED_YET, STATUS_UNMAPPED_YET, []
    elif stratum == Stratum.U.value:
        ok, status, expected = False, STATUS_REJECTED_READING_U, STATUS_REJECTED_READING_U
        codes = ["E-CGG-FW2-TAINT"]
    else:
        ok, status, expected, codes = True, STATUS_KERNEL_ADMISSIBLE, STATUS_SHAPE_AND_TAINT_CHECKED, []
    return {
        "ok": ok,
        "status": status,
        "expected_wasm_status": expected,
        "error_codes": codes,
        "errors": errors,
        "unmapped_slots": slots,
        "stratum": stratum,
        "verb": verb,
    }


def _verb_schema_spec_for_wasm(
    schema_or_spec: VerbSchema | Mapping[str, Any],
    stratum: Stratum,
) -> dict[str, Any]:
    if isinstance(schema_or_spec, VerbSchema):
        spec: dict[str, Any] = _build_verb_schema_spec(schema_or_spec, stratum)
    elif isinstance(schema_or_spec, Mapping):
        inner = schema_or_spec.get("spec")
        spec = dict(inner) if isinstance(inner, Mapping) else dict(schema_or_spec)
    else:
        raise TypeError(
            "verify_verb_schema_via_cgg_wasm expects a VerbSchema or a cgg-wall3-v1 spec mapping"
        )
    # Exact values only: `Fraction` -> "p/q", `float` raises TypeError before any WASM call.
    normalized = _reject_float(spec, "verb_schema_spec")
    if not isinstance(normalized, dict):
        raise TypeError("verb schema spec must normalize to a JSON object")
    return normalized


def verify_verb_schema_via_cgg_wasm(
    schema_or_spec: VerbSchema | Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    export_lean: bool = False,
    node_bin: str | None = None,
    stratum: Stratum = Stratum.S1,
) -> dict[str, Any]:
    """Verify a ``VerbSchema`` (or its ``cgg-wall3-v1`` spec) through ``daoli-cgg`` WASM Op 13.

    A ``VerbSchema`` is sent as the unfiltered spec at ``stratum`` (no Python
    Firewall 2 raise), so Rust re-checks Firewall 2 itself. A mapping is sent as
    given (raw spec or ``{"spec": {...}}``); a ``float`` anywhere raises
    ``TypeError`` before the call. The returned dict is the parsed Op 13 JSON
    (``parse_float=Fraction``) with ``status`` one of ``KERNEL_VERIFIED``,
    ``UNDECIDED_UNMAPPED_YET``, ``REJECTED_FW2``, ``REJECTED_READING_U``,
    ``KERNEL_REJECTED``, ``WIRE_ERROR``, or an environment status
    (``WASM_UNAVAILABLE`` / ``BRIDGE_ERROR``).
    """
    spec = _verb_schema_spec_for_wasm(schema_or_spec, stratum)
    payload = {"spec": spec, "export_lean": bool(export_lean)}
    try:
        result = invoke_cgg_wasm_op(
            CGG_VERB_SCHEMA_OP,
            payload,
            repo_root=repo_root,
            node_bin=node_bin,
        )
    except FileNotFoundError as exc:
        return _bridge_failure(STATUS_WASM_UNAVAILABLE, "E-CGG-WASM-UNAVAILABLE", str(exc))
    except (OSError, RuntimeError, ValueError, TypeError, subprocess.SubprocessError) as exc:
        return _bridge_failure(STATUS_BRIDGE_ERROR, "E-CGG-BRIDGE", str(exc))

    if "status" not in result:
        # Malformed spec: Op 13 answers `{"ok": false, "error": {...}}`.
        err = result.get("error")
        code = str(err.get("code")) if isinstance(err, Mapping) and err.get("code") else "E-CGG-SYNTAX"
        result["status"] = STATUS_WIRE_ERROR
        result.setdefault("error_codes", [code])
        result.setdefault("kernel_verified", False)
    result.setdefault("overall_certification", OVERALL_CERTIFICATION)
    result["engine"] = "daoli-cgg-wasm op 13"
    result["python_spec"] = spec
    return result


def differential_check_verb_schema_wasm(
    schema: VerbSchema | Mapping[str, Any],
    *,
    repo_root: Path | None = None,
    stratum: Stratum = Stratum.S1,
    node_bin: str | None = None,
    export_lean: bool = False,
) -> dict[str, Any]:
    """Compare the Python verdict with ``daoli-cgg`` WASM Op 13 on the unfiltered spec.

    ``agree`` requires the same ``ok``, the expected status (``KERNEL_ADMISSIBLE``
    must become ``KERNEL_VERIFIED``), the same CGG error codes, the same Firewall 2
    messages when it rejects, the same Rule 2 paths when the schema stays open, and,
    whenever Rust read the spec, the same verb, operator kind, and item counts.
    """
    spec = _verb_schema_spec_for_wasm(schema, stratum)
    py = python_verb_schema_verdict(spec)
    wasm = verify_verb_schema_via_cgg_wasm(
        spec,
        repo_root=repo_root,
        export_lean=export_lean,
        node_bin=node_bin,
    )
    wasm_status = str(wasm.get("status", ""))
    raw_codes = wasm.get("error_codes")
    wasm_codes = sorted({str(c) for c in raw_codes}) if isinstance(raw_codes, list) else []
    checks: dict[str, bool] = {
        "status": wasm_status == py["expected_wasm_status"],
        "ok": bool(wasm.get("ok")) == py["ok"],
        "error_codes": wasm_codes == sorted(set(py["error_codes"])),
    }
    if py["status"] == STATUS_REJECTED_FW2:
        raw_errors = wasm.get("errors")
        wasm_messages = (
            [str(e.get("message")) for e in raw_errors if isinstance(e, Mapping)]
            if isinstance(raw_errors, list)
            else []
        )
        checks["fw2_messages"] = wasm_messages == [e["message"] for e in py["errors"]]
    if py["status"] == STATUS_UNMAPPED_YET:
        raw_slots = wasm.get("unmapped_slots")
        wasm_slots = [str(s) for s in raw_slots] if isinstance(raw_slots, list) else []
        checks["unmapped_slots"] = wasm_slots == py["unmapped_slots"]
    if wasm_status not in ENVIRONMENT_STATUSES and wasm_status != STATUS_WIRE_ERROR:
        checks["verb"] = wasm.get("verb") == py["verb"]
        checks["effect_count"] = wasm.get("effect_count") == len(_spec_items(spec, "effects"))
        checks["precondition_count"] = wasm.get("precondition_count") == len(
            _spec_items(spec, "preconditions")
        )
        if "operator_kind" in spec:
            checks["operator_kind"] = wasm.get("operator_kind") == spec["operator_kind"]
    mismatches = sorted(name for name, passed in checks.items() if not passed)
    return {
        "agree": not mismatches,
        "checks": checks,
        "mismatches": mismatches,
        "wasm_available": wasm_status not in ENVIRONMENT_STATUSES,
        "python_verdict": py,
        "wasm_result": wasm,
        "spec": spec,
        "overall_certification": OVERALL_CERTIFICATION,
    }


# ---------------------------------------------------------------------------
# `daoli-cgg` WASM Op 14: UnfoldingState / Coupling / Trajectory -> daoli-kernel
# ---------------------------------------------------------------------------

CGG_VERB_TRANSITION_OP: int = 14
MAX_CGG_UNFOLDING_NODES: int = 64
MAX_CGG_COUPLINGS: int = 128
MAX_CGG_TRAJECTORY_EDGES: int = 256

STATUS_WALL_UNDECIDABLE: str = "WALL_UNDECIDABLE_DELEGATE"
STATUS_REJECTED_COUPLED_LOCUS: str = "REJECTED_COUPLED_LOCUS"
STATUS_REJECTED_BACKACTION: str = "REJECTED_BACKACTION_PRESENT"
STATUS_KERNEL_REJECTED: str = "KERNEL_REJECTED"

OP14_THEOREM_TARGETS: tuple[str, ...] = (
    "thm_unfolding_step",
    "thm_uncoupled_invariance",
    "thm_conditional_non_disturbance",
    "thm_open_future_or_capture",
)

_OP14_LEGACY_ELEVEN_OPS: frozenset[str] = frozenset(_VERB_SCHEMA_EFFECT_FIELDS.keys())


def _normalize_stratum(stratum: Stratum | str) -> Stratum:
    if isinstance(stratum, Stratum):
        return stratum
    return Stratum(str(stratum))


def _serialize_coupling(coupling: Coupling) -> dict[str, Any]:
    return {
        "observer": coupling.observer_locus,
        "observed": coupling.observed_locus,
        "fiber_map": [
            [str(k), _reject_float(v, f"Coupling.fiber_map[{k!r}]")]
            for k, v in coupling.fiber_map
        ],
        "disturbance": [
            [str(k), _reject_float(v, f"Coupling.disturbance[{k!r}]")]
            for k, v in coupling.disturbance
        ],
    }


def _default_trajectory_from_situation(
    situation: Situation | None,
    u_state: UnfoldingState,
) -> dict[str, Any]:
    if situation is not None and situation.states:
        nodes = [st.state_id for st in situation.states]
        node_set = set(nodes)
        initial = nodes[0]
        transitions = [
            [src, dst]
            for src, _, dst in situation.state_transitions
            if src in node_set and dst in node_set
        ]
        if not transitions:
            transitions = [[initial, initial]]
        q_ent = situation.quotient_entity
        g_attr = situation.ground_attr
        viable_nodes = [
            st.state_id
            for st in situation.states
            if bool(st.get_attr(q_ent, g_attr, True))
            and bool(st.get_attr(q_ent, "revocable", True))
            and not st.is_transition_blocked(q_ent, "free_move")
        ]
        return {
            "nodes": nodes,
            "initial": initial,
            "transitions": transitions,
            "viable_nodes": viable_nodes,
            "captured_basin": [],
        }
    sid = u_state.state_id or "q0"
    return {
        "nodes": [sid],
        "initial": sid,
        "transitions": [[sid, sid]],
        "viable_nodes": [sid],
        "captured_basin": [],
    }


def unfolding_trajectory_to_cgg_spec(
    state_or_situation: UnfoldingState | RelationalState | Situation,
    *,
    couplings: Sequence[Coupling] | None = None,
    verb_schema: VerbSchema | Mapping[str, Any] | None = None,
    trajectory: Mapping[str, Any] | None = None,
    situation: Situation | None = None,
    unfolding_step: Mapping[str, Any] | None = None,
    stratum: Stratum | str = Stratum.S1,
    theorem_targets: Sequence[str] | None = None,
    claim_non_disturbance: bool = False,
    unmapped_slots: Sequence[str] | None = None,
    lean_anchors: Sequence[str] | None = None,
    unbounded: bool = False,
    quantifier: str | None = None,
    export_lean: bool = False,
    raise_on_fw2: bool = False,
) -> dict[str, Any]:
    """Compile ``UnfoldingState`` + ``Coupling``s + ``VerbSchema`` + trajectory into ``Op 14`` ``cgg-wall3-v1`` spec."""
    stratum_enum = _normalize_stratum(stratum)
    eff_situation = situation
    if isinstance(state_or_situation, Situation):
        if eff_situation is None:
            eff_situation = state_or_situation
        init_st = state_or_situation.initial_state()
        u_state = (
            init_st
            if isinstance(init_st, UnfoldingState)
            else UnfoldingState.from_relational_state(init_st)
        )
    elif isinstance(state_or_situation, UnfoldingState):
        u_state = state_or_situation
    elif isinstance(state_or_situation, RelationalState):
        u_state = UnfoldingState.from_relational_state(state_or_situation)
    else:
        raise TypeError(
            "unfolding_trajectory_to_cgg_spec expects an UnfoldingState, RelationalState, or Situation"
        )

    eff_couplings = tuple(couplings) if couplings is not None else u_state.couplings
    loci_wire = [
        {
            "id": locus.locus_id,
            "kind": locus.kind,
            "attrs": {
                str(k): _reject_float(v, f"Locus({locus.locus_id!r}).attrs[{k!r}]")
                for k, v in locus.attrs
            },
            "allowed": list(locus.allowed_transitions),
            "blocked": list(locus.blocked_transitions),
        }
        for _, locus in u_state.loci
    ]
    couplings_wire = [_serialize_coupling(c) for c in eff_couplings]

    vs_wire: dict[str, Any] | None = None
    inferred_anchors: list[str] = []
    if isinstance(verb_schema, VerbSchema):
        if raise_on_fw2:
            vs_wire = verb_schema_to_cgg_spec(verb_schema, stratum=stratum_enum)
        else:
            vs_wire = _build_verb_schema_spec(verb_schema, stratum_enum)
        inferred_anchors = list(verb_schema.lean_anchors)
    elif isinstance(verb_schema, Mapping):
        raw_vs = _reject_float(dict(verb_schema), "verb_schema")
        if not isinstance(raw_vs, dict):
            raise TypeError("verb_schema must normalize to a JSON object")
        vs_wire = raw_vs
        raw_vs_anchors = vs_wire.get("lean_anchors")
        if isinstance(raw_vs_anchors, (list, tuple)):
            inferred_anchors = [str(a) for a in raw_vs_anchors]
    elif verb_schema is not None:
        raise TypeError("verb_schema must be a VerbSchema, mapping, or None")

    anchors_wire = (
        [str(a) for a in lean_anchors]
        if lean_anchors is not None
        else inferred_anchors
    )
    if raise_on_fw2 and stratum_enum in (Stratum.S3, Stratum.U) and anchors_wire:
        raise FirewallError(
            "E-FW2-SMUGGLE",
            f"Stratum {stratum_enum.value} Op 14 bundle cannot declare lean_anchors",
        )

    if unfolding_step is not None:
        raw_step = _reject_float(dict(unfolding_step), "unfolding_step")
        if not isinstance(raw_step, dict):
            raise TypeError("unfolding_step must normalize to a JSON object")
        step_wire = raw_step
    else:
        step_wire = {}

    if "verb" not in step_wire:
        if isinstance(verb_schema, VerbSchema):
            step_wire["verb"] = verb_schema.name
        elif vs_wire is not None and isinstance(vs_wire.get("verb"), str):
            step_wire["verb"] = vs_wire["verb"]
        elif u_state.step_relation:
            step_wire["verb"] = u_state.step_relation[-1].verb
        else:
            step_wire["verb"] = "step"

    if "preconditions_hold" not in step_wire:
        if u_state.step_relation:
            step_wire["preconditions_hold"] = (
                u_state.step_relation[-1].outcome_status != "BLOCKED_PRECONDITION"
            )
        else:
            step_wire["preconditions_hold"] = True

    if "expected_step_admissible" not in step_wire:
        step_wire["expected_step_admissible"] = bool(step_wire["preconditions_hold"])

    if "mutated_loci" not in step_wire:
        step_wire["mutated_loci"] = []

    if "causal_edges" not in step_wire and u_state.edges:
        step_wire["causal_edges"] = [[src, dst] for _, src, dst in sorted(u_state.edges)]

    if trajectory is not None:
        raw_traj = _reject_float(dict(trajectory), "trajectory")
        if not isinstance(raw_traj, dict):
            raise TypeError("trajectory must normalize to a JSON object")
        traj_wire = raw_traj
    else:
        traj_wire = _default_trajectory_from_situation(eff_situation, u_state)

    targets_wire = (
        [str(t) for t in theorem_targets]
        if theorem_targets is not None
        else list(OP14_THEOREM_TARGETS)
    )

    spec: dict[str, Any] = {
        "schema_version": "cgg-wall3-v1",
        "stratum": stratum_enum.value,
        "lean_anchors": anchors_wire,
        "unmapped_slots": [str(s) for s in (unmapped_slots or ())],
        "export_lean": bool(export_lean),
        "claim_non_disturbance": bool(claim_non_disturbance),
        "theorem_targets": targets_wire,
        "loci": loci_wire,
        "couplings": couplings_wire,
        "unfolding_step": step_wire,
        "trajectory": traj_wire,
    }
    if vs_wire is not None:
        spec["verb_schema"] = vs_wire
    if unbounded:
        spec["unbounded"] = True
    if quantifier is not None:
        spec["quantifier"] = str(quantifier)
    return spec


def _op14_syntax_error(message: str) -> dict[str, Any]:
    return {
        "ok": False,
        "schema_version": "cgg-wall3-v1",
        "status": STATUS_WIRE_ERROR,
        "kernel_verified": False,
        "error": {"code": "E-CGG-SYNTAX", "message": message},
        "error_codes": ["E-CGG-SYNTAX"],
        "overall_certification": OVERALL_CERTIFICATION,
    }


def _op14_is_exact_rational_str(text: str) -> bool:
    if "/" not in text:
        return False
    num, _, den = text.partition("/")
    if "/" in den:
        return False
    num_digits = num[1:] if num.startswith("-") else num
    if not num_digits or not den:
        return False
    if len(num_digits) > 4096 or len(den) > 4096:
        return False
    return num_digits.isdigit() and den.isdigit() and any(ch != "0" for ch in den)


def _op14_looks_rational(text: str) -> bool:
    return (
        "/" in text
        and any(ch.isdigit() for ch in text)
        and all(ch.isdigit() or ch in "-/" for ch in text)
    )


def _op14_push_unique(items: list[str], item: str) -> None:
    if item not in items:
        items.append(item)


def _op14_validate_datum(val: Any, path: str, unmapped: list[str]) -> str | None:
    if isinstance(val, float):
        return f"{path} must not contain float"
    if isinstance(val, Fraction):
        return None
    if val is None or isinstance(val, (bool, int)):
        return None
    if isinstance(val, str):
        if _op14_looks_rational(val) and not _op14_is_exact_rational_str(val):
            return f"`{path}` = `{val}` is not an exact \"p/q\" rational (q > 0)"
        if _is_unmapped_marker(val):
            _op14_push_unique(unmapped, path)
        return None
    if isinstance(val, (list, tuple)):
        for i, item in enumerate(val):
            err = _op14_validate_datum(item, f"{path}[{i}]", unmapped)
            if err is not None:
                return err
        return None
    if isinstance(val, Mapping):
        for k, item in val.items():
            ks = str(k)
            if _is_unmapped_marker(ks):
                _op14_push_unique(unmapped, f"{path}.{ks}")
            err = _op14_validate_datum(item, f"{path}.{ks}", unmapped)
            if err is not None:
                return err
        return None
    return f"`{path}` has unsupported JSON type {type(val).__name__}"


def _op14_validate_kv_or_obj(val: Any, path: str, unmapped: list[str]) -> tuple[int, str | None]:
    if val is None:
        return 0, None
    if isinstance(val, Mapping):
        for k, item in val.items():
            ks = str(k)
            if _is_unmapped_marker(ks):
                _op14_push_unique(unmapped, f"{path}.{ks}")
            err = _op14_validate_datum(item, f"{path}.{ks}", unmapped)
            if err is not None:
                return 0, err
        return len(val), None
    if isinstance(val, (list, tuple)):
        for i, item in enumerate(val):
            if not isinstance(item, (list, tuple)) or len(item) != 2:
                return 0, f"`{path}[{i}]` must be a [key, value] pair of length 2"
            if not isinstance(item[0], str):
                return 0, f"`{path}[{i}][0]` key must be a string"
            k = item[0]
            if _is_unmapped_marker(k):
                _op14_push_unique(unmapped, f"{path}[{i}].{k}")
            err = _op14_validate_datum(item[1], f"{path}[{i}].{k}", unmapped)
            if err is not None:
                return 0, err
        return len(val), None
    return 0, f"`{path}` must be an object or array of pairs"


def _op14_parse_str_list(obj: Mapping[str, Any], key: str) -> tuple[list[str], str | None]:
    raw = obj.get(key)
    if raw is None:
        return [], None
    if not isinstance(raw, (list, tuple)):
        return [], f"`{key}` must be an array of strings"
    out: list[str] = []
    for i, item in enumerate(raw):
        if not isinstance(item, str):
            return [], f"`{key}[{i}]` must be a string"
        out.append(item)
    return out, None


def oracle_verify_verb_transition_op14(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Pure-Python oracle mirroring ``daoli-cgg/src/unfolding_cert.rs`` (``Op 14``).

    Enforces exact syntax/rationals, Firewall 2 (``REJECTED_FW2``), Rule 2
    (``UNDECIDED_UNMAPPED_YET``), Wall 4 (``WALL_UNDECIDABLE_DELEGATE``),
    ``[U]`` isolation (``REJECTED_READING_U``), coupled-locus rejection
    (``REJECTED_COUPLED_LOCUS``), backaction rejection
    (``REJECTED_BACKACTION_PRESENT``), and finite ``thm_open_future_or_capture``
    classification (``open_future`` vs ``post_fixed_capture``).
    """
    if not isinstance(spec, Mapping):
        return _op14_syntax_error("Op 14 input must be a JSON object")
    raw_bundle = spec.get("bundle")
    if "bundle" in spec:
        if not isinstance(raw_bundle, Mapping):
            return _op14_syntax_error("`bundle` must be a JSON object")
        bundle: Mapping[str, Any] = raw_bundle
    else:
        bundle = spec

    sv = bundle.get("schema_version")
    if sv != "cgg-wall3-v1":
        return _op14_syntax_error(f"unsupported or missing schema_version {sv!r} (expected 'cgg-wall3-v1')")

    stratum = bundle.get("stratum")
    if not isinstance(stratum, str) or stratum not in ("S1", "S2", "S3", "U"):
        return _op14_syntax_error("`stratum` must be one of S1/S2/S3/U")

    lean_anchors, err = _op14_parse_str_list(bundle, "lean_anchors")
    if err is not None:
        return _op14_syntax_error(err)
    unmapped_slots, err = _op14_parse_str_list(bundle, "unmapped_slots")
    if err is not None:
        return _op14_syntax_error(err)
    if bundle.get("unmapped_yet") is True or _is_unmapped_marker(bundle.get("epistemic_status")):
        _op14_push_unique(unmapped_slots, "status")

    raw_unbounded = bundle.get("unbounded")
    if raw_unbounded is not None and not isinstance(raw_unbounded, bool):
        return _op14_syntax_error("`unbounded` must be a boolean")
    raw_quantifier = bundle.get("quantifier")
    if raw_quantifier is not None and not isinstance(raw_quantifier, str):
        return _op14_syntax_error("`quantifier` must be a string")
    unbounded = bool(raw_unbounded) or (raw_quantifier == "unbounded")

    raw_claim_nd = bundle.get("claim_non_disturbance")
    if raw_claim_nd is not None and not isinstance(raw_claim_nd, bool):
        return _op14_syntax_error("`claim_non_disturbance` must be a boolean")
    claim_non_disturbance = bool(raw_claim_nd)

    if "theorem_targets" in bundle and bundle.get("theorem_targets") is not None:
        theorem_targets, err = _op14_parse_str_list(bundle, "theorem_targets")
        if err is not None:
            return _op14_syntax_error(err)
        for t in theorem_targets:
            if t not in OP14_THEOREM_TARGETS:
                return _op14_syntax_error(f"unknown theorem target `{t}`")
    else:
        theorem_targets = list(OP14_THEOREM_TARGETS)

    # Optional `verb_schema`
    vs_forbidden: tuple[str, str] | None = None
    vs_raw = bundle.get("verb_schema")
    if vs_raw is not None:
        if not isinstance(vs_raw, Mapping):
            return _op14_syntax_error("`verb_schema` must be an object")
        if _spec_marked_unmapped(vs_raw):
            _op14_push_unique(unmapped_slots, "verb_schema.status")
        if "schema_version" in vs_raw and vs_raw.get("schema_version") != "cgg-wall3-v1":
            return _op14_syntax_error("`verb_schema.schema_version` must be `cgg-wall3-v1`")
        vs_st = vs_raw.get("stratum", stratum)
        if vs_st is None:
            vs_st = stratum
        if not isinstance(vs_st, str) or vs_st not in ("S1", "S2", "S3", "U"):
            return _op14_syntax_error("`verb_schema.stratum` must be S1/S2/S3/U")
        vs_name = str(vs_raw.get("verb") or vs_raw.get("name") or "verb_schema")
        vs_anchors, err = _op14_parse_str_list(vs_raw, "lean_anchors")
        if err is not None:
            return _op14_syntax_error(err)
        if vs_st in ("S3", "U") and vs_anchors:
            vs_forbidden = (vs_st, vs_name)
        datum_err = _op14_validate_datum(vs_raw, "verb_schema", unmapped_slots)
        if datum_err is not None:
            return _op14_syntax_error(datum_err)

    # `loci`
    loci_ids: list[str] = []
    raw_loci = bundle.get("loci")
    if raw_loci is not None:
        if not isinstance(raw_loci, (list, tuple)):
            return _op14_syntax_error("`loci` must be an array")
        for i, item in enumerate(raw_loci):
            if not isinstance(item, Mapping):
                return _op14_syntax_error(f"`loci[{i}]` must be an object")
            lid = item.get("id") if item.get("id") is not None else item.get("locus_id")
            if not isinstance(lid, str) or not lid:
                return _op14_syntax_error(f"`loci[{i}].id` must be a non-empty string")
            if _is_unmapped_marker(lid):
                _op14_push_unique(unmapped_slots, f"loci[{i}].id")
            lkind = item.get("kind", "entity")
            if not isinstance(lkind, str):
                return _op14_syntax_error(f"`loci[{i}].kind` must be a string")
            if _is_unmapped_marker(lkind):
                _op14_push_unique(unmapped_slots, f"loci[{i}].kind")
            if item.get("unmapped_yet") is True:
                _op14_push_unique(unmapped_slots, f"loci[{i}]")
            _, kv_err = _op14_validate_kv_or_obj(item.get("attrs"), f"loci[{i}].attrs", unmapped_slots)
            if kv_err is not None:
                return _op14_syntax_error(kv_err)
            allowed, err = _op14_parse_str_list(item, "allowed")
            if err is not None:
                return _op14_syntax_error(err)
            for act in allowed:
                if _is_unmapped_marker(act):
                    _op14_push_unique(unmapped_slots, f"loci[{i}].allowed")
            blocked, err = _op14_parse_str_list(item, "blocked")
            if err is not None:
                return _op14_syntax_error(err)
            for act in blocked:
                if _is_unmapped_marker(act):
                    _op14_push_unique(unmapped_slots, f"loci[{i}].blocked")
            loci_ids.append(lid)

    # `couplings`
    parsed_couplings: list[tuple[str, str, bool]] = []
    raw_couplings = bundle.get("couplings")
    if raw_couplings is not None:
        if not isinstance(raw_couplings, (list, tuple)):
            return _op14_syntax_error("`couplings` must be an array")
        for i, item in enumerate(raw_couplings):
            if not isinstance(item, Mapping):
                return _op14_syntax_error(f"`couplings[{i}]` must be an object")
            obs = item.get("observer") if item.get("observer") is not None else item.get("observer_locus")
            tgt = item.get("observed") if item.get("observed") is not None else item.get("observed_locus")
            if not isinstance(obs, str) or not obs or not isinstance(tgt, str) or not tgt:
                return _op14_syntax_error(f"`couplings[{i}]` observer and observed must be non-empty strings")
            if _is_unmapped_marker(obs):
                _op14_push_unique(unmapped_slots, f"couplings[{i}].observer")
            if _is_unmapped_marker(tgt):
                _op14_push_unique(unmapped_slots, f"couplings[{i}].observed")
            _, fm_err = _op14_validate_kv_or_obj(item.get("fiber_map"), f"couplings[{i}].fiber_map", unmapped_slots)
            if fm_err is not None:
                return _op14_syntax_error(fm_err)
            dist_len, d_err = _op14_validate_kv_or_obj(
                item.get("disturbance"), f"couplings[{i}].disturbance", unmapped_slots
            )
            if d_err is not None:
                return _op14_syntax_error(d_err)
            parsed_couplings.append((obs, tgt, dist_len > 0))

    # `unfolding_step`
    raw_step = bundle.get("unfolding_step")
    if raw_step is not None and not isinstance(raw_step, Mapping):
        return _op14_syntax_error("`unfolding_step` must be an object")
    step_map = raw_step if isinstance(raw_step, Mapping) else {}
    step_verb = step_map.get("verb", "step")
    if step_verb is None:
        step_verb = "step"
    if not isinstance(step_verb, str):
        return _op14_syntax_error("`unfolding_step.verb` must be a string")
    if _is_unmapped_marker(step_verb):
        _op14_push_unique(unmapped_slots, "unfolding_step.verb")

    pre_hold_raw = step_map.get("preconditions_hold")
    if pre_hold_raw is not None and not isinstance(pre_hold_raw, bool):
        return _op14_syntax_error("`unfolding_step.preconditions_hold` must be a boolean")
    preconditions_hold = True if pre_hold_raw is None else pre_hold_raw

    exp_adm_raw = step_map.get("expected_step_admissible")
    if exp_adm_raw is not None and not isinstance(exp_adm_raw, bool):
        return _op14_syntax_error("`unfolding_step.expected_step_admissible` must be a boolean")
    expected_step_admissible = preconditions_hold if exp_adm_raw is None else exp_adm_raw

    mutated_loci, err = _op14_parse_str_list(step_map, "mutated_loci")
    if err is not None:
        return _op14_syntax_error(err)
    for i, m in enumerate(mutated_loci):
        if _is_unmapped_marker(m):
            _op14_push_unique(unmapped_slots, f"unfolding_step.mutated_loci[{i}]")

    raw_obs_locus = step_map.get("observed_locus")
    if raw_obs_locus is None:
        observed_locus = parsed_couplings[0][1] if parsed_couplings else "_obs_locus"
    elif isinstance(raw_obs_locus, str) and raw_obs_locus:
        if _is_unmapped_marker(raw_obs_locus):
            _op14_push_unique(unmapped_slots, "unfolding_step.observed_locus")
        observed_locus = raw_obs_locus
    else:
        return _op14_syntax_error("`unfolding_step.observed_locus` must be a non-empty string")

    coupled_loci, err = _op14_parse_str_list(step_map, "coupled_loci")
    if err is not None:
        return _op14_syntax_error(err)
    for i, cl in enumerate(coupled_loci):
        if _is_unmapped_marker(cl):
            _op14_push_unique(unmapped_slots, f"unfolding_step.coupled_loci[{i}]")

    causal_edges: list[tuple[str, str]] = []
    raw_ce = step_map.get("causal_edges")
    if raw_ce is not None:
        if not isinstance(raw_ce, (list, tuple)):
            return _op14_syntax_error("`unfolding_step.causal_edges` must be an array")
        for i, edge in enumerate(raw_ce):
            if not isinstance(edge, (list, tuple)) or len(edge) != 2:
                return _op14_syntax_error(f"`unfolding_step.causal_edges[{i}]` must be [src, dst]")
            if not isinstance(edge[0], str) or not isinstance(edge[1], str):
                return _op14_syntax_error(f"`unfolding_step.causal_edges[{i}]` entries must be strings")
            if _is_unmapped_marker(edge[0]) or _is_unmapped_marker(edge[1]):
                _op14_push_unique(unmapped_slots, f"unfolding_step.causal_edges[{i}]")
            causal_edges.append((edge[0], edge[1]))

    # `trajectory`
    raw_traj = bundle.get("trajectory")
    if raw_traj is not None and not isinstance(raw_traj, Mapping):
        return _op14_syntax_error("`trajectory` must be an object")
    traj_map = raw_traj if isinstance(raw_traj, Mapping) else {}
    traj_nodes, err = _op14_parse_str_list(traj_map, "nodes")
    if err is not None:
        return _op14_syntax_error(err)
    node_set: set[str] = set()
    for i, n in enumerate(traj_nodes):
        if not n:
            return _op14_syntax_error(f"`trajectory.nodes[{i}]` must be non-empty")
        if _is_unmapped_marker(n):
            _op14_push_unique(unmapped_slots, f"trajectory.nodes[{i}]")
        if n in node_set:
            return _op14_syntax_error(f"duplicate trajectory node `{n}`")
        node_set.add(n)

    raw_init = traj_map.get("initial")
    if raw_init is None:
        traj_initial = traj_nodes[0] if traj_nodes else None
    elif isinstance(raw_init, str):
        if _is_unmapped_marker(raw_init):
            _op14_push_unique(unmapped_slots, "trajectory.initial")
        if traj_nodes and raw_init not in node_set and not _is_unmapped_marker(raw_init):
            return _op14_syntax_error(f"`trajectory.initial` `{raw_init}` is not in `trajectory.nodes`")
        traj_initial = raw_init
    else:
        return _op14_syntax_error("`trajectory.initial` must be a string")

    traj_transitions: list[tuple[str, str]] = []
    raw_trans = traj_map.get("transitions")
    if raw_trans is not None:
        if not isinstance(raw_trans, (list, tuple)):
            return _op14_syntax_error("`trajectory.transitions` must be an array")
        for i, edge in enumerate(raw_trans):
            if not isinstance(edge, (list, tuple)) or len(edge) != 2:
                return _op14_syntax_error(f"`trajectory.transitions[{i}]` must be [src, dst]")
            if not isinstance(edge[0], str) or not isinstance(edge[1], str):
                return _op14_syntax_error(f"`trajectory.transitions[{i}]` entries must be strings")
            u, v = edge[0], edge[1]
            if _is_unmapped_marker(u) or _is_unmapped_marker(v):
                _op14_push_unique(unmapped_slots, f"trajectory.transitions[{i}]")
            elif traj_nodes and (u not in node_set or v not in node_set):
                return _op14_syntax_error(f"`trajectory.transitions[{i}]` ({u} -> {v}) references unknown node")
            traj_transitions.append((u, v))

    viable_nodes, err = _op14_parse_str_list(traj_map, "viable_nodes")
    if err is not None:
        return _op14_syntax_error(err)
    for i, vn in enumerate(viable_nodes):
        if _is_unmapped_marker(vn):
            _op14_push_unique(unmapped_slots, f"trajectory.viable_nodes[{i}]")
        elif traj_nodes and vn not in node_set:
            return _op14_syntax_error(f"`trajectory.viable_nodes[{i}]` `{vn}` is not in `trajectory.nodes`")

    captured_basin, err = _op14_parse_str_list(traj_map, "captured_basin")
    if err is not None:
        return _op14_syntax_error(err)
    for i, cn in enumerate(captured_basin):
        if _is_unmapped_marker(cn):
            _op14_push_unique(unmapped_slots, f"trajectory.captured_basin[{i}]")
        elif traj_nodes and cn not in node_set:
            return _op14_syntax_error(f"`trajectory.captured_basin[{i}]` `{cn}` is not in `trajectory.nodes`")

    # Gate 2: Firewall 2 (`REJECTED_FW2`)
    if stratum != "S1" and lean_anchors:
        msg = f"E-FW2-SMUGGLE: Stratum {stratum} Op 14 bundle cannot declare lean_anchors"
        return {
            "ok": False,
            "schema_version": "cgg-wall3-v1",
            "status": STATUS_REJECTED_FW2,
            "kernel_verified": False,
            "stratum": stratum,
            "error": {"code": "E-CGG-FW2-SMUGGLE", "message": msg},
            "errors": [{"code": "E-CGG-FW2-SMUGGLE", "python_code": "E-FW2-SMUGGLE", "message": msg}],
            "error_codes": ["E-CGG-FW2-SMUGGLE"],
            "overall_certification": OVERALL_CERTIFICATION,
        }
    if vs_forbidden is not None:
        vs_st, vs_name = vs_forbidden
        msg = f"E-FW2-SMUGGLE: Stratum {vs_st} VerbSchema '{vs_name}' cannot declare lean_anchors"
        return {
            "ok": False,
            "schema_version": "cgg-wall3-v1",
            "status": STATUS_REJECTED_FW2,
            "kernel_verified": False,
            "stratum": stratum,
            "error": {"code": "E-CGG-FW2-SMUGGLE", "message": msg},
            "errors": [{"code": "E-CGG-FW2-SMUGGLE", "python_code": "E-FW2-SMUGGLE", "message": msg}],
            "error_codes": ["E-CGG-FW2-SMUGGLE"],
            "overall_certification": OVERALL_CERTIFICATION,
        }

    # Gate 3: Rule 2 (`UNDECIDED_UNMAPPED_YET`)
    if unmapped_slots:
        return {
            "ok": True,
            "schema_version": "cgg-wall3-v1",
            "status": STATUS_UNMAPPED_YET,
            "kernel_verified": False,
            "stratum": stratum,
            "unmapped_slots": unmapped_slots,
            "error_codes": [],
            "overall_certification": OVERALL_CERTIFICATION,
        }

    # Gate 4: Wall 4 (`WALL_UNDECIDABLE_DELEGATE`)
    if (
        unbounded
        or len(loci_ids) > MAX_CGG_UNFOLDING_NODES
        or len(traj_nodes) > MAX_CGG_UNFOLDING_NODES
        or len(parsed_couplings) > MAX_CGG_COUPLINGS
        or len(traj_transitions) > MAX_CGG_TRAJECTORY_EDGES
    ):
        return {
            "ok": False,
            "schema_version": "cgg-wall3-v1",
            "status": STATUS_WALL_UNDECIDABLE,
            "kernel_verified": False,
            "stratum": stratum,
            "delegate_to": "host_lean_only",
            "error_codes": ["E-CGG-WALL4-UNBOUNDED"],
            "overall_certification": OVERALL_CERTIFICATION,
        }

    # Gate 5: Isolated reading `[U]` (`REJECTED_READING_U`) and unanchored `[S3]` (`NORMATIVE_OFFER_UNANCHORED`)
    if stratum == "U":
        return {
            "ok": False,
            "schema_version": "cgg-wall3-v1",
            "status": STATUS_REJECTED_READING_U,
            "kernel_verified": False,
            "stratum": stratum,
            "error_codes": ["E-CGG-FW2-TAINT"],
            "overall_certification": OVERALL_CERTIFICATION,
        }
    if stratum == "S3":
        return {
            "ok": False,
            "schema_version": "cgg-wall3-v1",
            "status": STATUS_NORMATIVE_OFFER_UNANCHORED,
            "kernel_verified": False,
            "stratum": stratum,
            "error_codes": ["E-CGG-FW2-TAINT"],
            "overall_certification": OVERALL_CERTIFICATION,
        }

    # Gate 6: Theorem proofs
    theorems: list[dict[str, Any]] = []
    open_future_branch = "none"
    disturbance_branch = "none"

    for target in theorem_targets:
        if target == "thm_unfolding_step":
            if not preconditions_hold and expected_step_admissible:
                return {
                    "ok": False,
                    "schema_version": "cgg-wall3-v1",
                    "status": STATUS_KERNEL_REJECTED,
                    "kernel_verified": False,
                    "stratum": stratum,
                    "error_codes": ["E-CGG-PRECONDITION-BLOCKED"],
                    "refutation_witness": {
                        "name": "thm_unfolding_step",
                        "branch": "precondition_blocked",
                        "becoming_anchor": "Becoming.Kernel.Modal",
                    },
                    "overall_certification": OVERALL_CERTIFICATION,
                }
            theorems.append({
                "name": "thm_unfolding_step",
                "branch": "admissible" if preconditions_hold else "precondition_blocked",
                "becoming_anchor": "Becoming.Kernel.Modal" if stratum == "S1" else None,
            })

        elif target == "thm_uncoupled_invariance":
            universe: list[str] = []
            u_index: dict[str, int] = {}

            def _add_locus(name: str) -> None:
                if name and name not in u_index:
                    u_index[name] = len(universe)
                    universe.append(name)

            for lid in loci_ids:
                _add_locus(lid)
            for m in mutated_loci:
                _add_locus(m)
            _add_locus(observed_locus)
            for obs, tgt, _ in parsed_couplings:
                _add_locus(obs)
                _add_locus(tgt)
            for cl in coupled_loci:
                _add_locus(cl)
            for u, v in causal_edges:
                _add_locus(u)
                _add_locus(v)
            if not universe:
                _add_locus("_locus_0")
            if len(universe) > MAX_CGG_UNFOLDING_NODES:
                return {
                    "ok": False,
                    "schema_version": "cgg-wall3-v1",
                    "status": STATUS_WIRE_ERROR,
                    "kernel_verified": False,
                    "error": {"code": "E-CGG-LIMIT", "message": "combined loci exceed 64"},
                    "error_codes": ["E-CGG-LIMIT"],
                    "overall_certification": OVERALL_CERTIFICATION,
                }

            obs_idx = u_index[observed_locus]
            mut_set = {u_index[m] for m in mutated_loci if m in u_index}
            adj: list[list[int]] = [[] for _ in universe]
            for u, v in causal_edges:
                if u in u_index and v in u_index:
                    adj[u_index[u]].append(u_index[v])
            for obs, tgt, has_dist in parsed_couplings:
                if has_dist and obs in u_index and tgt in u_index:
                    oi, di = u_index[obs], u_index[tgt]
                    adj[oi].append(di)
                    adj[di].append(oi)

            coupled_set: set[int] = set()
            q_bfs: deque[int] = deque()
            for cl in coupled_loci:
                if cl in u_index:
                    ci = u_index[cl]
                    if ci not in coupled_set:
                        coupled_set.add(ci)
                        q_bfs.append(ci)
            for mi in mut_set:
                for nxt in adj[mi]:
                    if nxt not in coupled_set:
                        coupled_set.add(nxt)
                        q_bfs.append(nxt)
            while q_bfs:
                cur = q_bfs.popleft()
                for nxt in adj[cur]:
                    if nxt not in coupled_set:
                        coupled_set.add(nxt)
                        q_bfs.append(nxt)

            if obs_idx in mut_set or obs_idx in coupled_set:
                return {
                    "ok": False,
                    "schema_version": "cgg-wall3-v1",
                    "status": STATUS_REJECTED_COUPLED_LOCUS,
                    "kernel_verified": False,
                    "stratum": stratum,
                    "error_codes": ["E-CGG-COUPLED-LOCUS"],
                    "overall_certification": OVERALL_CERTIFICATION,
                }
            theorems.append({
                "name": "thm_uncoupled_invariance",
                "branch": "uncoupled_invariant",
                "becoming_anchor": "OperationalSpace" if stratum == "S1" else None,
            })

        elif target == "thm_conditional_non_disturbance":
            has_dist = any(has_d for _, _, has_d in parsed_couplings)
            if has_dist and claim_non_disturbance:
                return {
                    "ok": False,
                    "schema_version": "cgg-wall3-v1",
                    "status": STATUS_REJECTED_BACKACTION,
                    "kernel_verified": False,
                    "stratum": stratum,
                    "disturbance_branch": "backaction_refuted",
                    "error_codes": ["E-CGG-BACKACTION"],
                    "refutation_witness": {
                        "name": "thm_conditional_non_disturbance",
                        "branch": "backaction_refuted",
                        "becoming_anchor": "OperationalSpace",
                    },
                    "overall_certification": OVERALL_CERTIFICATION,
                }
            disturbance_branch = "performative_backaction" if has_dist else "zero_disturbance"
            theorems.append({
                "name": "thm_conditional_non_disturbance",
                "branch": disturbance_branch,
                "becoming_anchor": "OperationalSpace" if stratum == "S1" else None,
            })

        elif target == "thm_open_future_or_capture":
            n_nodes = len(traj_nodes)
            if n_nodes == 0:
                return _op14_syntax_error("`trajectory.nodes` must be non-empty")
            t_idx = {name: i for i, name in enumerate(traj_nodes)}
            q0_idx = t_idx[traj_initial] if traj_initial is not None else 0
            t_adj: list[list[int]] = [[] for _ in range(n_nodes)]
            t_radj: list[list[int]] = [[] for _ in range(n_nodes)]
            t_edges = [(t_idx[u], t_idx[v]) for u, v in traj_transitions]
            for ui, vi in t_edges:
                t_adj[ui].append(vi)
                t_radj[vi].append(ui)
            viable_set = {t_idx[vn] for vn in viable_nodes}

            reachable_q0: set[int] = {q0_idx}
            fq: deque[int] = deque([q0_idx])
            while fq:
                u = fq.popleft()
                for v in t_adj[u]:
                    if v not in reachable_q0:
                        reachable_q0.add(v)
                        fq.append(v)

            can_reach_viable: set[int] = set(viable_set)
            rq: deque[int] = deque(viable_set)
            while rq:
                v = rq.popleft()
                for u in t_radj[v]:
                    if u not in can_reach_viable:
                        can_reach_viable.add(u)
                        rq.append(u)

            open_future_holds = bool(viable_set) and all(
                r in can_reach_viable for r in reachable_q0
            )
            explicit_basin = bool(captured_basin)
            if explicit_basin:
                basin = {t_idx[cn] for cn in captured_basin}
            elif not open_future_holds and q0_idx not in can_reach_viable:
                basin = set(reachable_q0)
            else:
                basin = set()

            basin_has_q0 = q0_idx in basin
            basin_closed = all((u not in basin) or (v in basin) for u, v in t_edges)
            basin_disjoint = not any((i in basin) and (i in viable_set) for i in range(n_nodes))
            capture_holds = (
                (explicit_basin or (not open_future_holds and q0_idx not in can_reach_viable))
                and basin_has_q0
                and basin_closed
                and basin_disjoint
            )

            if explicit_basin and not capture_holds:
                return {
                    "ok": False,
                    "schema_version": "cgg-wall3-v1",
                    "status": STATUS_KERNEL_REJECTED,
                    "kernel_verified": False,
                    "stratum": stratum,
                    "error_codes": ["E-CGG-TRAJECTORY-REJECTED"],
                    "overall_certification": OVERALL_CERTIFICATION,
                }
            if not open_future_holds and not capture_holds:
                return {
                    "ok": False,
                    "schema_version": "cgg-wall3-v1",
                    "status": STATUS_KERNEL_REJECTED,
                    "kernel_verified": False,
                    "stratum": stratum,
                    "error_codes": ["E-CGG-TRAJECTORY-REJECTED"],
                    "overall_certification": OVERALL_CERTIFICATION,
                }

            if open_future_holds and not explicit_basin:
                open_future_branch = "open_future"
                anchor = "ConstructiveSynthesis" if stratum == "S1" else None
            else:
                open_future_branch = "post_fixed_capture"
                anchor = "Becoming.Kernel.Modal" if stratum == "S1" else None
            theorems.append({
                "name": "thm_open_future_or_capture",
                "branch": open_future_branch,
                "becoming_anchor": anchor,
            })

    return {
        "ok": True,
        "schema_version": "cgg-wall3-v1",
        "status": STATUS_FINITE_MODEL_PROPERTY_PROVED,
        "kernel_verified": False,
        "kernel_admissible": True,
        "stratum": stratum,
        "theorem_targets": theorem_targets,
        "open_future_branch": open_future_branch,
        "disturbance_branch": disturbance_branch,
        "theorems": theorems,
        "error_codes": [],
        "overall_certification": OVERALL_CERTIFICATION,
    }


def _op14_spec_for_wasm(
    spec_or_state: Mapping[str, Any] | UnfoldingState | RelationalState | Situation,
    kwargs: Mapping[str, Any],
) -> dict[str, Any]:
    if isinstance(spec_or_state, Mapping):
        if kwargs:
            raise TypeError(
                "verify_verb_transition_via_cgg_wasm does not accept builder kwargs when given a raw spec mapping"
            )
        spec_dict = dict(spec_or_state)
        normalized = _reject_float(spec_dict, "op14_spec")
        if not isinstance(normalized, dict):
            raise TypeError("Op 14 spec must normalize to a JSON object")
        return normalized
    return unfolding_trajectory_to_cgg_spec(spec_or_state, **kwargs)


def verify_verb_transition_via_cgg_wasm(
    spec_or_state: Mapping[str, Any] | UnfoldingState | RelationalState | Situation,
    *,
    repo_root: Path | None = None,
    export_lean: bool = False,
    node_bin: str | None = None,
    **builder_kwargs: Any,
) -> dict[str, Any]:
    """Verify an ``Op 14`` unfolding/transition bundle through ``daoli-cgg`` WASM Op 14."""
    spec = _op14_spec_for_wasm(spec_or_state, builder_kwargs)
    payload = dict(spec)
    if export_lean:
        payload["export_lean"] = True
    elif "export_lean" not in payload:
        payload["export_lean"] = False

    try:
        result = invoke_cgg_wasm_op(
            CGG_VERB_TRANSITION_OP,
            payload,
            repo_root=repo_root,
            node_bin=node_bin,
        )
    except FileNotFoundError as exc:
        return _bridge_failure(STATUS_WASM_UNAVAILABLE, "E-CGG-WASM-UNAVAILABLE", str(exc))
    except (OSError, RuntimeError, ValueError, TypeError, subprocess.SubprocessError) as exc:
        return _bridge_failure(STATUS_BRIDGE_ERROR, "E-CGG-BRIDGE", str(exc))

    if "status" not in result:
        err = result.get("error")
        code = str(err.get("code")) if isinstance(err, Mapping) and err.get("code") else "E-CGG-SYNTAX"
        result["status"] = STATUS_WIRE_ERROR
        result.setdefault("error_codes", [code])
        result.setdefault("kernel_verified", False)
    result.setdefault("overall_certification", OVERALL_CERTIFICATION)
    result["engine"] = "daoli-cgg-wasm op 14"
    result["python_spec"] = spec
    return result


def differential_check_verb_transition_wasm(
    spec_or_state: Mapping[str, Any] | UnfoldingState | RelationalState | Situation,
    *,
    repo_root: Path | None = None,
    export_lean: bool = False,
    node_bin: str | None = None,
    **builder_kwargs: Any,
) -> dict[str, Any]:
    """Compare the pure-Python ``Op 14`` oracle against ``daoli-cgg`` WASM Op 14."""
    spec = _op14_spec_for_wasm(spec_or_state, builder_kwargs)
    py = oracle_verify_verb_transition_op14(spec)
    wasm = verify_verb_transition_via_cgg_wasm(
        spec,
        repo_root=repo_root,
        export_lean=export_lean,
        node_bin=node_bin,
    )
    wasm_status = str(wasm.get("status", ""))
    raw_codes = wasm.get("error_codes")
    wasm_codes = sorted({str(c) for c in raw_codes}) if isinstance(raw_codes, list) else []
    py_codes = sorted({str(c) for c in py.get("error_codes", ())})

    checks: dict[str, bool] = {
        "status": wasm_status == py["status"],
        "ok": bool(wasm.get("ok")) == bool(py["ok"]),
        "error_codes": wasm_codes == py_codes,
    }
    if py["status"] == STATUS_UNMAPPED_YET:
        raw_slots = wasm.get("unmapped_slots")
        wasm_slots = [str(s) for s in raw_slots] if isinstance(raw_slots, list) else []
        checks["unmapped_slots"] = wasm_slots == list(py.get("unmapped_slots", ()))
    if py["status"] == STATUS_WALL_UNDECIDABLE:
        checks["delegate_to"] = wasm.get("delegate_to") == py.get("delegate_to")
    if py["status"] == STATUS_REJECTED_BACKACTION:
        checks["disturbance_branch"] = wasm.get("disturbance_branch") == "backaction_refuted"
        ref_wit = wasm.get("refutation_witness")
        checks["refutation_witness_branch"] = (
            isinstance(ref_wit, Mapping) and ref_wit.get("branch") == "backaction_refuted"
        )
    if py["status"] == STATUS_FINITE_MODEL_PROPERTY_PROVED:
        checks["kernel_verified"] = wasm.get("kernel_verified") is True
        checks["open_future_branch"] = wasm.get("open_future_branch") == py.get("open_future_branch")
        checks["disturbance_branch"] = wasm.get("disturbance_branch") == py.get("disturbance_branch")
        raw_thms = wasm.get("theorems")
        wasm_thms = (
            [
                (str(t.get("name")), str(t.get("branch")), str(t.get("becoming_anchor")))
                for t in raw_thms
                if isinstance(t, Mapping)
            ]
            if isinstance(raw_thms, list)
            else []
        )
        py_thms = [
            (str(t["name"]), str(t["branch"]), str(t["becoming_anchor"]))
            for t in py.get("theorems", ())
        ]
        checks["theorems"] = wasm_thms == py_thms

    mismatches = sorted(name for name, passed in checks.items() if not passed)
    return {
        "agree": not mismatches,
        "checks": checks,
        "mismatches": mismatches,
        "wasm_available": wasm_status not in ENVIRONMENT_STATUSES,
        "python_oracle": py,
        "wasm_result": wasm,
        "spec": spec,
        "overall_certification": OVERALL_CERTIFICATION,
    }


__all__ = [
    "CGG_WIRE_OP",
    "CGG_VERB_SCHEMA_OP",
    "CGG_VERB_TRANSITION_OP",
    "MAX_CGG_UNFOLDING_NODES",
    "MAX_CGG_COUPLINGS",
    "MAX_CGG_TRAJECTORY_EDGES",
    "OP14_THEOREM_TARGETS",
    "STATUS_SHAPE_AND_TAINT_CHECKED",
    "STATUS_FINITE_MODEL_PROPERTY_PROVED",
    "STATUS_NORMATIVE_OFFER_UNANCHORED",
    "STATUS_KERNEL_VERIFIED",
    "STATUS_UNMAPPED_YET",
    "STATUS_REJECTED_FW2",
    "STATUS_REJECTED_READING_U",
    "STATUS_WALL_UNDECIDABLE",
    "STATUS_REJECTED_COUPLED_LOCUS",
    "STATUS_REJECTED_BACKACTION",
    "STATUS_KERNEL_REJECTED",
    "CombinatorSpec",
    "operator_to_combinator",
    "map_fw2_error",
    "check_cgg_fw2",
    "expr_to_cgg_wire",
    "verb_schema_to_cgg_spec",
    "unfolding_trajectory_to_cgg_spec",
    "oracle_verify_verb_transition_op14",
    "cgg_wasm_path",
    "invoke_cgg_wasm_op",
    "verify_expr_via_cgg_wasm",
    "collect_unmapped_glyphs",
    "python_cgg_verdict",
    "differential_check_cgg_wasm",
    "collect_verb_schema_unmapped_slots",
    "python_verb_schema_verdict",
    "verify_verb_schema_via_cgg_wasm",
    "differential_check_verb_schema_wasm",
    "verify_verb_transition_via_cgg_wasm",
    "differential_check_verb_transition_wasm",
]
