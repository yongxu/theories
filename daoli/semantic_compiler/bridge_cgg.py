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

Pure Python 3.11+ standard library only; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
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
from .verb_schemas import (
    AddEdge,
    AddEntity,
    AllowTransitions,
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


__all__ = [
    "CombinatorSpec",
    "operator_to_combinator",
    "map_fw2_error",
    "check_cgg_fw2",
    "expr_to_cgg_wire",
    "verb_schema_to_cgg_spec",
]
