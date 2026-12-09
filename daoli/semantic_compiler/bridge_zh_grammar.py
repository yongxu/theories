"""One-way adapter bridging ``daoli.zh_grammar`` into ``daoli.semantic_compiler``.

Maps ``daoli.zh_grammar``'s strict coordinate parser types (``RoleKind``,
``RoleSlot``, ``CggRoleSlot``, ``KernelRoleSlot``, ``ConstructionKind``,
``ConceptDecl``, ``Apply``, ``ElaboratedResult``) onto
``daoli.semantic_compiler``'s ``SemExpr.roles``, ``OperatorKind``, and
``VerbSchema`` alignment checks without mutating or duplicating ``zh_grammar``.

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import asdict
from fractions import Fraction
from typing import Any

from .. import canonical_lexicon as _cl
from .. import zh_grammar as zg
from ..canonical_lexicon import (
    CGG11_TO_SEMANTIC_ROLE,
    CHANG_THREE_WAY_SPLIT,
    CLASSICAL_REDUCTIONS_WALL3,
    F5_TEMPORAL_LEXICON,
    IDIOM_DRIFT_LEXICON,
    PositionalShiftMode,
    UNMAPPED_YET_FRAMES,
    UNMAPPED_YET_GLYPHS,
    UnfoldingMode,
    normalize_school_name,
)
from ..zh_grammar import (
    Apply,
    Binding,
    Bound,
    CggRoleSlot,
    ConceptDecl,
    ConstructionKind,
    Expr,
    FnTy,
    Global,
    Param,
    Prop,
    Quant,
    Rat,
    RoleKind,
    RoleSlot,
    Scope,
    Telescope,
    Term,
)
from .algebra import (
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    make_and,
    make_carrier,
    make_implies,
    make_not,
    make_or,
    make_pred,
    make_unmapped,
)
from .parser import ParseResult, compile_chinese_sentence
from .verb_schemas import VerbRegistry, VerbSchema, default_verb_registry, get_verb_schema

ROLE_KIND_TO_OPERATOR_KIND: dict[RoleKind, OperatorKind] = {
    RoleKind.ENTITY: OperatorKind.CARRIER,
    RoleKind.COUNT_MEASURE: OperatorKind.CARRIER,
    RoleKind.SCALE_MEASURE: OperatorKind.CARRIER,
    RoleKind.STATE: OperatorKind.PRED,
    RoleKind.RESULT_STATE: OperatorKind.PRED,
    RoleKind.ACTION: OperatorKind.VERB_ACTION,
    RoleKind.RELATION: OperatorKind.REL,
    RoleKind.PROPOSITION: OperatorKind.PRED,
    RoleKind.OTHER: OperatorKind.UNMAPPED_YET,
}

ROLE_KIND_TO_SEMANTIC_SLOT: dict[RoleKind, str] = {
    RoleKind(k.value): v for k, v in _cl.ROLE_KIND_TO_SEMANTIC_SLOT.items()
}

_FINE_ROLE_SLOT_OVERRIDES: dict[RoleSlot, str] = {
    RoleSlot(k.value): v for k, v in _cl.FINE_ROLE_SLOT_OVERRIDES.items()
}

CONSTRUCTION_KIND_TO_OPERATOR_KIND: dict[ConstructionKind, OperatorKind] = {
    ConstructionKind.MODIFY: OperatorKind.RESTRICT,
    ConstructionKind.OBJECT: OperatorKind.VERB_ACTION,
    ConstructionKind.SUBJECT_PRED: OperatorKind.PRED,
    ConstructionKind.RESULTATIVE: OperatorKind.DO_INTERVENE,
    ConstructionKind.COORDINATE: OperatorKind.AND,
}

_CORE_OP_TO_OPERATOR_KIND: dict[str, OperatorKind] = {
    "core.not": OperatorKind.NOT,
    "core.not_pred": OperatorKind.NOT,
    "core.and": OperatorKind.AND,
    "core.coord": OperatorKind.AND,
    "core.or": OperatorKind.OR,
    "core.imp": OperatorKind.IMPLIES,
    "core.iff": OperatorKind.IFF,
    "core.eq": OperatorKind.COMPARE,
    "core.le": OperatorKind.COMPARE,
    "core.lt": OperatorKind.COMPARE,
    "core.gt": OperatorKind.COMPARE,
    "core.exact_summary": OperatorKind.QUOTIENT,
    "core.agree": OperatorKind.QUOTIENT,
    "core.ctx_eq": OperatorKind.QUOTIENT,
    "core.closed": OperatorKind.FIXPOINT,
    "core.box": OperatorKind.FIXPOINT,
    "core.gfp": OperatorKind.FIXPOINT,
    "core.nominalize": OperatorKind.UNFOLD,
    "core.object": OperatorKind.VERB_ACTION,
}


def _coerce_role_kind(kind: RoleKind | str) -> RoleKind:
    if isinstance(kind, RoleKind):
        return kind
    return RoleKind(kind)


def _coerce_construction_kind(kind: ConstructionKind | str) -> ConstructionKind:
    if isinstance(kind, ConstructionKind):
        return kind
    return ConstructionKind(kind)


def role_kind_to_operator_kind(kind: RoleKind | str) -> OperatorKind:
    """Map a ``zh_grammar.RoleKind`` onto ``semantic_compiler.OperatorKind``."""
    return ROLE_KIND_TO_OPERATOR_KIND[_coerce_role_kind(kind)]


def role_kind_to_semantic_slot(kind: RoleKind | str) -> str:
    """Map a ``zh_grammar.RoleKind`` onto its default semantic role slot name."""
    return ROLE_KIND_TO_SEMANTIC_SLOT[_coerce_role_kind(kind)]


def construction_kind_to_operator_kind(kind: ConstructionKind | str) -> OperatorKind:
    """Map a ``zh_grammar.ConstructionKind`` onto ``semantic_compiler.OperatorKind``."""
    return CONSTRUCTION_KIND_TO_OPERATOR_KIND[_coerce_construction_kind(kind)]


def role_slot_to_semantic_role(slot: RoleSlot | CggRoleSlot | str) -> str:
    """Project a 23-slot ``RoleSlot`` or 11-slot ``CggRoleSlot`` onto ``SemExpr`` roles."""
    if isinstance(slot, CggRoleSlot):
        return CGG11_TO_SEMANTIC_ROLE[slot]
    if isinstance(slot, RoleSlot):
        if slot in _FINE_ROLE_SLOT_OVERRIDES:
            return _FINE_ROLE_SLOT_OVERRIDES[slot]
        return CGG11_TO_SEMANTIC_ROLE[zg.project_zh23_to_cgg11(slot)]
    try:
        zh_slot = RoleSlot(slot)
        if zh_slot in _FINE_ROLE_SLOT_OVERRIDES:
            return _FINE_ROLE_SLOT_OVERRIDES[zh_slot]
        return CGG11_TO_SEMANTIC_ROLE[zg.project_zh23_to_cgg11(zh_slot)]
    except ValueError:
        cgg_slot = CggRoleSlot(slot)
        return CGG11_TO_SEMANTIC_ROLE[cgg_slot]


def _extract_role_items(
    source: (
        Sequence[Binding | Param | RoleSlot | CggRoleSlot | tuple[RoleSlot | CggRoleSlot | str, Any] | str]
        | Apply
        | ConceptDecl
        | FnTy
    ),
) -> list[tuple[RoleSlot | CggRoleSlot | str, Any]]:
    if isinstance(source, Apply):
        return [(b.role, b.value) for b in source.bindings]
    if isinstance(source, FnTy):
        return [(p.role, p.ty) for p in source.params]
    if isinstance(source, ConceptDecl):
        items: list[tuple[RoleSlot | CggRoleSlot | str, Any]] = []
        if isinstance(source.ty, FnTy):
            items.extend((p.role, p.ty) for p in source.ty.params)
        if source.theme is not None and all(r != source.theme for r, _ in items):
            items.append((source.theme, source.kind.value))
        for sv in source.subject_views:
            if all(r != sv for r, _ in items):
                items.append((sv, "subject_view"))
        return items
    out: list[tuple[RoleSlot | CggRoleSlot | str, Any]] = []
    for item in source:
        if isinstance(item, Binding):
            out.append((item.role, item.value))
        elif isinstance(item, Param):
            out.append((item.role, item.ty))
        elif isinstance(item, tuple) and len(item) == 2:
            out.append((item[0], item[1]))
        else:
            out.append((item, None))
    return out


def _describe_zh_value(val: Any) -> Any:
    if val is None or isinstance(val, (str, int, bool)):
        return val
    if isinstance(val, Fraction):
        return int(val) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"
    if isinstance(val, (Term, Prop)):
        return zg.expr_to_dict(val)
    if isinstance(val, (zg.NamedTy, zg.IndexTy, FnTy)):
        return zg.ty_to_dict(val)
    return str(val)


def map_zh_grammar_roles(
    source: (
        Sequence[Binding | Param | RoleSlot | CggRoleSlot | tuple[RoleSlot | CggRoleSlot | str, Any] | str]
        | Apply
        | ConceptDecl
        | FnTy
    ),
) -> dict[str, Any]:
    """Align ``zh_grammar`` role bindings/params onto ``semantic_compiler`` role slots."""
    items = _extract_role_items(source)
    semantic_roles: dict[str, Any] = {}
    projections: list[dict[str, str]] = []
    verb_slots: list[str] = []

    for raw_slot, val in items:
        sem_slot = role_slot_to_semantic_role(raw_slot)
        if isinstance(raw_slot, RoleSlot):
            cgg_slot = zg.project_zh23_to_cgg11(raw_slot)
            k8_slot = zg.project_zh23_to_kernel8(raw_slot)
            zh23_name = raw_slot.value
        elif isinstance(raw_slot, CggRoleSlot):
            cgg_slot = raw_slot
            k8_slot = zg.project_cgg11_to_kernel8(raw_slot)
            zh23_name = raw_slot.value
        else:
            try:
                zh_enum = RoleSlot(raw_slot)
                cgg_slot = zg.project_zh23_to_cgg11(zh_enum)
                k8_slot = zg.project_zh23_to_kernel8(zh_enum)
                zh23_name = zh_enum.value
            except ValueError:
                cgg_slot = CggRoleSlot(raw_slot)
                k8_slot = zg.project_cgg11_to_kernel8(cgg_slot)
                zh23_name = cgg_slot.value

        projections.append({
            "zh23": zh23_name,
            "cgg11": cgg_slot.value,
            "kernel8": k8_slot.value,
            "semantic_slot": sem_slot,
        })
        if sem_slot not in semantic_roles:
            semantic_roles[sem_slot] = _describe_zh_value(val)
        if sem_slot not in verb_slots:
            verb_slots.append(sem_slot)

    return {
        "semantic_roles": semantic_roles,
        "role_projections": tuple(projections),
        "verb_schema_slots": tuple(verb_slots),
    }


def check_verb_schema_role_alignment(
    schema: VerbSchema,
    target: (
        ConceptDecl
        | FnTy
        | Apply
        | Sequence[Param | Binding | RoleSlot | CggRoleSlot | tuple[RoleSlot | CggRoleSlot | str, Any] | str]
    ),
) -> dict[str, Any]:
    """Check role-slot compatibility between a ``VerbSchema`` and a ``zh_grammar`` signature."""
    mapped = map_zh_grammar_roles(target)
    zh_slots = mapped["verb_schema_slots"]
    schema_set = set(schema.roles)
    zh_set = set(zh_slots)
    shared = tuple(slot for slot in schema.roles if slot in zh_set)
    missing_in_zh = tuple(slot for slot in schema.roles if slot not in zh_set)
    extra_in_zh = tuple(slot for slot in zh_slots if slot not in schema_set)
    return {
        "verb": schema.name,
        "schema_roles": schema.roles,
        "zh_semantic_roles": zh_slots,
        "shared_roles": shared,
        "missing_in_zh": missing_in_zh,
        "extra_in_zh": extra_in_zh,
        "compatible": len(missing_in_zh) == 0,
    }


def _scope_decl_map(scope: Scope | None) -> dict[str, ConceptDecl]:
    if scope is None:
        return {}
    return {decl.id: decl for decl in scope.declarations}


def zh_expr_to_sem_expr(expr: Expr, *, scope: Scope | None = None) -> SemExpr:
    """Convert a compiled ``daoli.zh_grammar.Expr`` into a ``SemExpr``."""
    decls = _scope_decl_map(scope)

    def convert(node_expr: Expr) -> SemExpr:
        node = node_expr.node
        gen = zg.classify_wall3_generator(node_expr).value
        if isinstance(node, Global):
            decl = decls.get(node.id)
            if decl is not None:
                op_kind = role_kind_to_operator_kind(decl.kind)
                if op_kind is OperatorKind.UNMAPPED_YET:
                    return make_unmapped(node.id)
                return SemExpr(
                    kind=op_kind,
                    label=node.id,
                    taint=Taint.clean_s1(),
                    meta=(
                        ("source", "zh_grammar"),
                        ("role_kind", decl.kind.value),
                        ("wall3_generator", gen),
                    ),
                )
            return make_carrier(
                node.id,
                meta=(("source", "zh_grammar"), ("wall3_generator", gen)),
            )

        if isinstance(node, Bound):
            return make_carrier(
                f"bound#{node.index}",
                meta=(("source", "zh_grammar"), ("bound_index", node.index), ("wall3_generator", gen)),
            )

        if isinstance(node, Rat):
            frac = Fraction(int(node.num), int(node.den))
            return make_carrier(
                f"{node.num}/{node.den}" if node.den != "1" else node.num,
                meta=(
                    ("source", "zh_grammar"),
                    ("rat_num", node.num),
                    ("rat_den", node.den),
                    ("rat_value", frac),
                    ("wall3_generator", gen),
                ),
            )

        if isinstance(node, Quant):
            body_sem = convert(node.body)
            return SemExpr(
                kind=OperatorKind.QUANT,
                label="forall" if node.universal else "exists",
                args=(body_sem,),
                roles=(("body", body_sem),),
                taint=body_sem.taint,
                meta=(
                    ("source", "zh_grammar"),
                    ("universal", node.universal),
                    ("domain", zg.ty_to_dict(node.domain)),
                    ("wall3_generator", gen),
                ),
            )

        if isinstance(node, Telescope):
            prem_exprs = tuple(convert(h.proposition) for h in node.premises)
            concl_expr = convert(node.conclusion)
            if not prem_exprs:
                return concl_expr
            ant = prem_exprs[0] if len(prem_exprs) == 1 else make_and(prem_exprs, label="premises")
            return make_implies(ant, concl_expr, label="telescope")

        if isinstance(node, Apply):
            fn_node = node.fn.node
            op_id = fn_node.id if isinstance(fn_node, Global) else "apply"
            role_pairs: list[tuple[str, SemExpr]] = []
            args_list: list[SemExpr] = []
            for binding in node.bindings:
                sem_role = role_slot_to_semantic_role(binding.role)
                sem_val = convert(binding.value)
                role_pairs.append((sem_role, sem_val))
                args_list.append(sem_val)

            if op_id in ("core.not", "core.not_pred") and args_list:
                return make_not(args_list[0], label=op_id)
            if op_id in ("core.and", "core.coord") and len(args_list) >= 2:
                return make_and(tuple(args_list), label=op_id)
            if op_id == "core.or" and len(args_list) >= 2:
                return make_or(tuple(args_list), label=op_id)
            if op_id == "core.imp" and len(args_list) >= 2:
                return make_implies(args_list[0], args_list[1], label=op_id)

            op_kind = _CORE_OP_TO_OPERATOR_KIND.get(op_id)
            if op_kind is None:
                decl = decls.get(op_id)
                op_kind = role_kind_to_operator_kind(decl.kind) if decl is not None else OperatorKind.VERB_ACTION

            taint = Taint.clean_s1()
            for child in args_list:
                taint = taint.join_checked(child.taint)

            if op_kind is OperatorKind.PRED:
                return make_pred(
                    op_id,
                    args=tuple(args_list),
                    roles=tuple(role_pairs),
                    taint=taint,
                    meta=(("source", "zh_grammar"), ("wall3_generator", gen)),
                )
            return SemExpr(
                kind=op_kind,
                label=op_id,
                args=tuple(args_list),
                roles=tuple(role_pairs),
                taint=taint,
                meta=(("source", "zh_grammar"), ("wall3_generator", gen)),
            )

        return make_unmapped(type(node).__name__)

    return convert(expr)


def _collect_sem_tree_info(expr: SemExpr | None) -> tuple[list[str], list[str], list[str]]:
    if expr is None:
        return [], [], []
    ops: list[str] = []
    roles: list[str] = []
    verbs: list[str] = []
    seen: set[int] = set()

    def walk(node: SemExpr) -> None:
        nid = id(node)
        if nid in seen:
            return
        seen.add(nid)
        if node.kind.value not in ops:
            ops.append(node.kind.value)
        for rname, rval in node.roles:
            if rname not in roles:
                roles.append(rname)
            walk(rval)
        if node.kind in (OperatorKind.VERB_ACTION, OperatorKind.OBSERVE) and node.label not in verbs:
            verbs.append(node.label)
        for child in node.args:
            walk(child)

    walk(expr)
    return ops, roles, verbs


def _extract_rule2_candidates(text: str) -> list[str]:
    candidates: list[str] = []
    for tok in UNMAPPED_YET_FRAMES:
        if tok in text and tok not in candidates:
            candidates.append(tok)
    for tok in IDIOM_DRIFT_LEXICON:
        if tok in text and tok not in candidates:
            candidates.append(tok)
    for tok in CLASSICAL_REDUCTIONS_WALL3:
        if tok in text and tok not in candidates:
            candidates.append(tok)
    for ch in text:
        if ch in UNMAPPED_YET_GLYPHS and ch not in candidates:
            candidates.append(ch)
    for lk in _cl.detect_bare_homograph_leaks(text):
        tok = str(lk.get("token") or "")
        if tok and tok not in candidates:
            candidates.append(tok)
    return candidates


def compare_zh_grammar_and_semantic_compiler(
    text: str,
    *,
    scope: Scope | None = None,
    context_school: str | None = None,
    custom_lexicon: dict[str, Any] | None = None,
    registry: VerbRegistry | None = None,
) -> dict[str, Any]:
    """Compare ``zh_grammar`` and ``semantic_compiler`` analyses on the same Chinese input."""
    eff_reg = registry if registry is not None else default_verb_registry()
    sem_res: ParseResult = compile_chinese_sentence(
        text,
        context_school=context_school,
        custom_lexicon=custom_lexicon,
        registry=eff_reg,
    )
    ops, sem_roles, verb_labels = _collect_sem_tree_info(sem_res.expr)

    verb_schemas_summary: list[dict[str, Any]] = []
    for vname in verb_labels:
        schema = get_verb_schema(vname, eff_reg)
        if schema is not None:
            verb_schemas_summary.append({"verb": schema.name, "roles": list(schema.roles), "source": schema.source})

    temporal_audit = zg.audit_everyday_temporal_mix(text)
    rule2_hits = [zg.classify_surface_token_rule2(tok) for tok in _extract_rule2_candidates(text)]

    zh_elab_payload: dict[str, Any] | None = None
    mapped_roles_payload: dict[str, Any] | None = None
    schema_alignments: list[dict[str, Any]] = []
    converted_sem: dict[str, Any] | None = None

    if scope is not None:
        elab, diag = zg.elaborate(text, scope)
        if diag is not None:
            zh_elab_payload = {
                "ok": False,
                "diagnostic": zg.diagnostic_to_dict(diag),
            }
        elif elab is not None:
            wall3_gen = zg.classify_wall3_generator(elab.ast).value
            if isinstance(elab.ast.node, Apply):
                mapped_roles_payload = map_zh_grammar_roles(elab.ast.node)
                for vname in verb_labels:
                    schema = get_verb_schema(vname, eff_reg)
                    if schema is not None:
                        schema_alignments.append(check_verb_schema_role_alignment(schema, elab.ast.node))
            converted_sem = zh_expr_to_sem_expr(elab.ast, scope=scope).to_dict()
            zh_elab_payload = {
                "ok": True,
                "math": elab.math,
                "zh": elab.zh,
                "ascii": elab.ascii,
                "wall3_generator": wall3_gen,
                "advisories": [asdict(a) for a in elab.advisories],
            }

    sem_fw2_codes = {d.code for d in sem_res.diagnostics if d.code.startswith("E-FW2")}
    sem_multi_fiber_codes = {
        d.code for d in sem_res.diagnostics if d.code == "OPEN-LOCUS-MULTI-FIBER"
    }
    zg_fw2_blocked = bool(temporal_audit.get("fw2_leap_detected"))
    zg_homograph_leaks = list(temporal_audit.get("homograph_leaks", ()))
    discrepancies: list[str] = []
    if bool(sem_fw2_codes) != zg_fw2_blocked:
        discrepancies.append(
            f"fw2_detection_diff(sem={sorted(sem_fw2_codes)}, zh_grammar={zg_fw2_blocked})"
        )
    if bool(sem_multi_fiber_codes) != bool(zg_homograph_leaks):
        discrepancies.append(
            f"multi_fiber_diff(sem={sorted(sem_multi_fiber_codes)}, zh_grammar={len(zg_homograph_leaks)})"
        )

    zg_unmapped = {
        item["token"]
        for item in rule2_hits
        if item.get("rule2_tag") in ("unmapped_yet", "unmapped_yet_frame")
    }
    sem_unmapped = set(sem_res.unmapped_glyphs)
    if ("如" in zg_unmapped or any("如" in t for t in zg_unmapped)) and "如" not in sem_unmapped:
        discrepancies.append("rule2_unmapped_ru_not_in_sem_unmapped")

    return {
        "text": text,
        "semantic_compiler": {
            "ok": sem_res.ok,
            "root_kind": sem_res.expr.kind.value if sem_res.expr is not None else None,
            "stratum": sem_res.expr.taint.stratum.value if sem_res.expr is not None else None,
            "operators": ops,
            "roles": sem_roles,
            "verb_schemas": verb_schemas_summary,
            "unmapped_glyphs": list(sem_res.unmapped_glyphs),
            "clause_structure": sem_res.clause_structure,
            "diagnostics": [
                {"code": d.code, "message": d.message, "span": list(d.span)}
                for d in sem_res.diagnostics
            ],
        },
        "zh_grammar": {
            "temporal_audit": temporal_audit,
            "rule2_classifications": rule2_hits,
            "elaborated": zh_elab_payload,
            "mapped_roles": mapped_roles_payload,
            "converted_sem_expr": converted_sem,
            "verb_schema_alignments": schema_alignments,
        },
        "alignment": {
            "fw2_agreed": bool(sem_fw2_codes) == zg_fw2_blocked,
            "multi_fiber_agreed": bool(sem_multi_fiber_codes) == bool(zg_homograph_leaks),
            "rule2_unmapped_shared": sorted(sem_unmapped | zg_unmapped),
            "discrepancies": discrepancies,
        },
    }


__all__ = [
    "CGG11_TO_SEMANTIC_ROLE",
    "CHANG_THREE_WAY_SPLIT",
    "CLASSICAL_REDUCTIONS_WALL3",
    "CONSTRUCTION_KIND_TO_OPERATOR_KIND",
    "F5_TEMPORAL_LEXICON",
    "PositionalShiftMode",
    "ROLE_KIND_TO_OPERATOR_KIND",
    "ROLE_KIND_TO_SEMANTIC_SLOT",
    "UnfoldingMode",
    "check_verb_schema_role_alignment",
    "compare_zh_grammar_and_semantic_compiler",
    "construction_kind_to_operator_kind",
    "map_zh_grammar_roles",
    "normalize_school_name",
    "role_kind_to_operator_kind",
    "role_kind_to_semantic_slot",
    "role_slot_to_semantic_role",
    "zh_expr_to_sem_expr",
]
