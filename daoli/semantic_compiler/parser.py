"""Stateless Op-15 WASM client & AST hydrator for the Classical Chinese Semantic Compiler.

All tokenization, CGG fiber analysis, dynamic lexicon lookup, Firewall-1/2
screening, and parse-chart disambiguation run inside the verified Rust kernel
(`daoli_cgg_wasm.wasm`, Op 15). This module serializes the overlay arguments,
hydrates the returned JSON AST into immutable `SemExpr` values with exact
branch taint provenance, and renders ASTs back into bracket-free Chinese.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
import json
from typing import Any

from .algebra import (
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    _anchors_if_dynamical,
    _join_branch_exprs,
    check_fw1_promotion,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from .lexicon import LexEntry
from .verb_schemas import VerbRegistry
from ..wasm_client import invoke_module


@dataclass(frozen=True, slots=True)
class ParseDiagnostic:
    """Structured parse or firewall diagnostic emitted during compilation."""

    code: str
    message: str
    span: tuple[int, int] = (0, 0)


@dataclass(frozen=True, slots=True)
class ParseResult:
    """Typed output returned by `compile_chinese_sentence`."""

    ok: bool
    expr: SemExpr | None
    natural_zh: str
    ambiguities: tuple[dict[str, Any], ...]
    unmapped_glyphs: tuple[str, ...]
    diagnostics: tuple[ParseDiagnostic, ...]
    clause_structure: str
    status: str = "KERNEL_ADMISSIBLE"
    kernel_admissible: bool = True
    has_open_locus: bool = False
    projected_triggered: bool = False
    severed_present: bool = False
    parse_count: int = 1
    parse_count_saturated: bool = False
    open_locus_prompts: tuple[dict[str, Any], ...] = ()
    pinned_ast_hash: str | None = None


def _serialize_lex_entry(entry: LexEntry) -> dict[str, Any]:
    stratum = entry.stratum.value if isinstance(entry.stratum, Stratum) else str(entry.stratum)
    return {
        "glyph": entry.glyph,
        "category": entry.category,
        "fiber": entry.fiber,
        "erlangen": entry.erlangen,
        "stratum": stratum,
        "unfolding_mode": entry.unfolding_mode,
        "supported_shifts": list(entry.supported_shifts),
    }


def _convert_meta_value(key: str, val: Any) -> tuple[str, Any]:
    if key == "exact_rat":
        if isinstance(val, str) and "/" in val:
            num, den = val.split("/", 1)
            return "value", Fraction(int(num), int(den))
        if isinstance(val, int) and not isinstance(val, bool):
            return "value", val
        if isinstance(val, str):
            try:
                return "value", int(val)
            except ValueError:
                return key, val
    if key == "cmp_op":
        return "op", val
    return key, val


def _hydrate_sem_expr(node: dict[str, Any]) -> SemExpr:
    """Hydrate an Op 15 wire JSON AST node into a Python `SemExpr`."""
    op_kind_name = str(node.get("operator_kind") or node.get("kind") or "CARRIER")
    kind = OperatorKind(op_kind_name)
    label = str(node.get("label", ""))

    args = tuple(_hydrate_sem_expr(a) for a in node.get("args", ()) if isinstance(a, dict))

    roles_map = node.get("roles") or {}
    role_order = node.get("role_order") or list(roles_map.keys())
    roles_list: list[tuple[str, SemExpr]] = []
    for rk in role_order:
        rv = roles_map.get(rk)
        if isinstance(rv, dict):
            roles_list.append((str(rk), _hydrate_sem_expr(rv)))
    roles = tuple(roles_list)

    raw_meta = node.get("meta") or {}
    meta_map: dict[str, Any] = {}
    for mk, mv in raw_meta.items():
        ck, cv = _convert_meta_value(str(mk), mv)
        meta_map[ck] = cv
    if node.get("unmapped_yet") and "glyph" not in meta_map and label:
        meta_map["glyph"] = label
    if kind is OperatorKind.FW1_WINDOW and "fw1_monitor" not in meta_map:
        meta_map["fw1_monitor"] = True
    meta = tuple(sorted(meta_map.items()))

    raw_taint = node.get("taint") or {}
    raw_stratum = str(raw_taint.get("stratum") or node.get("stratum") or "S1")
    stratum = Stratum(raw_stratum)
    offers = frozenset(str(o) for o in raw_taint.get("offers", ()))
    eff_vars = frozenset(str(v) for v in raw_taint.get("eff_vars", ()))
    own_taint = Taint(stratum=stratum, offers=offers, eff_vars=eff_vars)

    if kind is OperatorKind.U if hasattr(OperatorKind, "U") else False:
        eff_taint = own_taint
    elif args or roles:
        named: list[tuple[str, SemExpr, str]] = []
        seen_ids: set[int] = set()
        for idx, child in enumerate(args):
            seen_ids.add(id(child))
            pol = "negative" if (
                kind is OperatorKind.NOT
                or (kind is OperatorKind.IMPLIES and idx == 0)
            ) else "positive"
            named.append((f"args[{idx}]", child, pol))
        for rk, child in roles:
            if id(child) not in seen_ids:
                named.append((f"roles.{rk}", child, "positive"))
        if stratum is Stratum.U:
            eff_taint = own_taint
        else:
            eff_taint = _join_branch_exprs(tuple(named), extra=own_taint)
    else:
        eff_taint = own_taint

    raw_anchors = tuple(str(a) for a in node.get("lean_anchors", ()))
    if not raw_anchors and eff_taint.stratum in (Stratum.S1, Stratum.S2) and not eff_taint.offers:
        if kind is OperatorKind.FIXPOINT and str(meta_map.get("frame", "")) == "yin_guo":
            raw_anchors = ("Becoming.Gfp",)
    lean_anchors = _anchors_if_dynamical(eff_taint, raw_anchors)

    return SemExpr(
        kind=kind,
        label=label,
        args=args,
        roles=roles,
        taint=eff_taint,
        meta=meta,
        lean_anchors=lean_anchors,
    )


def _describe_structure(expr: SemExpr) -> str:
    md = meta_dict(expr)
    if expr.kind == OperatorKind.QUANT:
        inner = _describe_structure(expr.args[0]) if expr.args else ""
        return f"QUANT({md.get('quantifier', expr.label)}) -> {inner}"
    if expr.kind == OperatorKind.FW1_WINDOW:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"FW1_WINDOW({parts})"
    if expr.kind == OperatorKind.FIXPOINT:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"FIXPOINT({md.get('frame', expr.label)}: {parts})"
    if expr.kind == OperatorKind.COMPARE:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"COMPARE({expr.label}: {parts})"
    if expr.kind == OperatorKind.DEF_EQ:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"DEF_EQ({parts})"
    if expr.kind == OperatorKind.IMPLIES:
        parts = " -> ".join(_describe_structure(a) for a in expr.args)
        return f"IMPLIES({parts})"
    if expr.kind == OperatorKind.IFF:
        parts = " <-> ".join(_describe_structure(a) for a in expr.args)
        return f"IFF({parts})"
    if expr.kind == OperatorKind.AND:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"AND({parts})"
    if expr.kind == OperatorKind.OR:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"OR({parts})"
    if expr.kind == OperatorKind.NOT:
        parts = ", ".join(_describe_structure(a) for a in expr.args)
        return f"NOT({expr.label}: {parts})"
    if expr.kind == OperatorKind.UNMAPPED_YET:
        return f"UNMAPPED_YET({md.get('glyph', expr.label)})"
    return f"{expr.kind.name}({expr.label})"


def _render_post_relators(
    rd: Mapping[str, SemExpr],
    md: Mapping[str, Any],
    *,
    include_means: bool = False,
) -> str:
    """Render post-verbal / post-nominal structural relators (`从/由/自/缘`, `至`, `于/在`, `以`)."""
    post_relator = str(md.get("post_relator") or "")
    parts: list[str] = []
    src = rd.get("src")
    if src is not None:
        rel = post_relator if post_relator in ("从", "由", "自", "缘") else "从"
        parts.append(f"{rel}{render_natural_zh(src)}")
    dst = rd.get("dst")
    if dst is not None:
        rel = post_relator if post_relator == "至" else "至"
        parts.append(f"{rel}{render_natural_zh(dst)}")
    domain = rd.get("domain") or rd.get("context")
    if domain is not None:
        rel = post_relator if post_relator in ("于", "在", "在@境") else "于"
        parts.append(f"{rel}{render_natural_zh(domain)}")
    if include_means:
        means = rd.get("means")
        if means is not None:
            parts.append(f"以{render_natural_zh(means)}")
    return "".join(parts)


def _particle_end(md: Mapping[str, Any]) -> str:
    return str(md.get("particle_end") or "")


def render_natural_zh(expr: SemExpr) -> str:
    """Render any `SemExpr` AST back into natural, bracket-free Chinese."""
    md = meta_dict(expr)
    rd = role_dict(expr)
    k = expr.kind
    end_part = _particle_end(md)

    if k == OperatorKind.CARRIER:
        poss = str(md.get("possessive") or "")
        base = f"{poss}{expr.label}" if poss else expr.label
        post_relator = str(md.get("post_relator") or "")
        means = rd.get("means")
        cop = str(md.get("copula") or "")
        deontic = str(md.get("deontic") or "")
        assess = str(md.get("assess_particle") or "")
        parts: list[str] = []
        if assess and not cop:
            parts.append(assess)
        if means is not None and post_relator != "以":
            parts.append(f"以{render_natural_zh(means)}")
        if cop and means is not None:
            parts.append(cop)
        if deontic and not base.startswith(deontic):
            parts.append(deontic)
        parts.append(base)
        post = _render_post_relators(rd, md, include_means=(post_relator == "以"))
        if post:
            parts.append(post)
        parts.append(end_part)
        return "".join(parts)
    if k == OperatorKind.PRED:
        if md.get("expanded_from") == "dist_cross":
            subj, pred = rd.get("subject"), rd.get("predicate")
            if subj is not None and pred is not None:
                return f"以{render_natural_zh(subj)}{render_natural_zh(pred)}{end_part}"
        if "subject" in rd and "target" in rd:
            return f"{render_natural_zh(rd['subject'])}{expr.label}{render_natural_zh(rd['target'])}{end_part}"
        if expr.args and expr.label == "常":
            return f"常{render_natural_zh(expr.args[0])}{end_part}"
        poss = str(md.get("possessive") or "")
        base = f"{poss}{expr.label}" if poss else expr.label
        post_relator = str(md.get("post_relator") or "")
        parts = []
        agent = rd.get("agent")
        if agent is not None:
            parts.append(render_natural_zh(agent))
        means = rd.get("means")
        if means is not None and post_relator != "以":
            parts.append(f"以{render_natural_zh(means)}")
        if md.get("assess_particle"):
            parts.append(str(md["assess_particle"]))
        if md.get("temporal_aspect"):
            parts.append(str(md["temporal_aspect"]))
        if md.get("aspect"):
            parts.append(str(md["aspect"]))
        if md.get("deontic"):
            parts.append(str(md["deontic"]))
        if md.get("modal"):
            parts.append(str(md["modal"]))
        parts.append(base)
        target = rd.get("target")
        if target is not None:
            parts.append(render_natural_zh(target))
        post = _render_post_relators(rd, md, include_means=(post_relator == "以"))
        if post:
            parts.append(post)
        parts.append(end_part)
        return "".join(parts)
    if k == OperatorKind.UNMAPPED_YET:
        base = str(md.get("glyph", expr.label))
        post_relator = str(md.get("post_relator") or "")
        post = _render_post_relators(rd, md, include_means=(post_relator == "以"))
        return f"{base}{post}{end_part}"
    if k == OperatorKind.REL:
        if md.get("particle") == "之" and len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[0])}之{render_natural_zh(expr.args[1])}{end_part}"
        if md.get("particle") == "自…至…" and len(expr.args) == 2:
            return f"自{render_natural_zh(expr.args[0])}至{render_natural_zh(expr.args[1])}{end_part}"
        if len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[0])}{render_natural_zh(expr.args[1])}{end_part}"
        return f"{expr.label}{end_part}"
    if k == OperatorKind.REIFY:
        nom = md.get("nominalizer")
        if nom == "所" and expr.args:
            return f"所{render_natural_zh(expr.args[0])}{end_part}"
        if nom == "者" and expr.args:
            return f"{render_natural_zh(expr.args[0])}者{end_part}"
        return f"{expr.label}{end_part}"
    if k == OperatorKind.RESTRICT:
        if md.get("temporal") == "now" and expr.args:
            return f"今{render_natural_zh(expr.args[0])}{end_part}"
        if md.get("restrict_only") and expr.args:
            return f"仅{render_natural_zh(expr.args[0])}{end_part}"
        if md.get("particle") == "以" and expr.args:
            return f"以{render_natural_zh(expr.args[0])}{end_part}"
        if len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[1])}{render_natural_zh(expr.args[0])}{end_part}"
        return f"{expr.label}{end_part}"
    if k in (OperatorKind.VERB_ACTION, OperatorKind.OBSERVE, OperatorKind.DO_INTERVENE):
        if md.get("transformation") == "causative":
            verb = str(md.get("verb", "使"))
            agent, target, effect = rd.get("agent"), rd.get("target"), rd.get("effect")
            prefix = ""
            if agent is not None and agent.label not in ("主体", "自"):
                prefix = render_natural_zh(agent)
            if md.get("strong_force"):
                prefix = f"{prefix}强"
            if md.get("restrict_only"):
                prefix = f"{prefix}仅"
            tgt_zh = render_natural_zh(target) if target is not None else ""
            if verb in ("使", "令"):
                eff_zh = render_natural_zh(effect) if effect is not None else ""
                return f"{prefix}{verb}{tgt_zh}{eff_zh}{end_part}"
            return f"{prefix}{verb}{tgt_zh}{end_part}"
        parts = []
        if md.get("restrict_only"):
            parts.append("仅")
        if md.get("strong_force"):
            parts.append("强")
        agent, means = rd.get("agent"), rd.get("means")
        recipient, target = rd.get("recipient"), rd.get("target")
        direction = rd.get("direction")
        post_relator = str(md.get("post_relator") or "")
        if agent is not None and agent.label != "自":
            parts.append(render_natural_zh(agent))
        if means is not None and post_relator != "以":
            parts.append(f"以{render_natural_zh(means)}")
        if agent is not None and agent.label == "自":
            parts.append("自")
        verb = str(md.get("verb", expr.label))
        if md.get("assess_particle"):
            parts.append(str(md["assess_particle"]))
        if md.get("adverb"):
            parts.append(str(md["adverb"]))
        if md.get("aspect"):
            parts.append(str(md["aspect"]))
        if md.get("deontic"):
            parts.append(str(md["deontic"]))
        if md.get("modal"):
            parts.append(str(md["modal"]))
        parts.append(verb)
        if recipient is not None:
            parts.append(render_natural_zh(recipient))
        if target is not None and not (agent is not None and agent.label == "自" and target.label == "自"):
            parts.append(render_natural_zh(target))
        if direction is not None:
            parts.append(f"而{render_natural_zh(direction)}")
        post = _render_post_relators(rd, md, include_means=(post_relator == "以"))
        if post:
            parts.append(post)
        parts.append(end_part)
        return "".join(parts)
    if k == OperatorKind.QUOTIENT:
        if len(expr.args) >= 2:
            body = "".join(render_natural_zh(a) for a in expr.args)
        elif len(expr.args) == 1:
            body = f"{expr.label}{render_natural_zh(expr.args[0])}"
        else:
            body = expr.label
        return f"{body}{end_part}"
    if k == OperatorKind.UNFOLD:
        if md.get("transformation") == "noun_unfold":
            rn, sub = rd.get("role_norm"), rd.get("subject")
            if rn is not None and sub is not None:
                return f"{render_natural_zh(rn)}{render_natural_zh(sub)}{end_part}"
        if md.get("modal") == "可" and expr.args:
            return f"{render_natural_zh(expr.args[0])}可{md.get('verb', expr.args[0].label)}{end_part}"
        return f"{expr.label}{end_part}"
    if k == OperatorKind.PERSPECTIVE:
        if md.get("transformation") == "putative":
            verb = str(md.get("verb", "以为"))
            target, view = rd.get("target"), rd.get("view")
            if verb == "以为":
                if target is not None and target.label != "此" and view is not None:
                    return f"以{render_natural_zh(target)}为{render_natural_zh(view)}{end_part}"
                if view is not None:
                    return f"以为{render_natural_zh(view)}{end_part}"
            if target is not None:
                return f"{verb}{render_natural_zh(target)}{end_part}"
        if len(expr.args) >= 2:
            return f"以{render_natural_zh(expr.args[0])}为{render_natural_zh(expr.args[1])}{end_part}"
        return f"{expr.label}{end_part}"
    if k == OperatorKind.QUANT:
        if md.get("transformation") == "reduplication" and ("generator" in rd or "domain" in rd):
            base_node = rd.get("domain") or rd.get("generator")
            if base_node is not None:
                b_zh = render_natural_zh(base_node)
                return f"{b_zh}{b_zh}{end_part}"
        if md.get("quantifier") == "凡" and expr.args:
            return f"凡{render_natural_zh(expr.args[0])}{end_part}"
        if expr.args:
            return f"{render_natural_zh(expr.args[0])}{end_part}"
        return f"{expr.label}{end_part}"
    if k == OperatorKind.NOT:
        if expr.label == "非常" and expr.args:
            inner = expr.args[0]
            if inner.args:
                return f"非常{render_natural_zh(inner.args[0])}{end_part}"
            return f"非常{end_part}"
        if expr.label == "不推" and expr.args and expr.args[0].kind == OperatorKind.IMPLIES:
            imp = expr.args[0]
            if len(imp.args) >= 2:
                return f"{render_natural_zh(imp.args[0])}不推{render_natural_zh(imp.args[1])}{end_part}"
        if expr.args:
            inner_zh = render_natural_zh(expr.args[0])
            if expr.label in ("无", "靡", "罔", "蔑"):
                return f"无{inner_zh}{end_part}"
            if expr.label == "未":
                return f"未{inner_zh}{end_part}"
            if expr.label == "非":
                inner_node = expr.args[0]
                if inner_node.kind == OperatorKind.PRED and inner_node.args:
                    return f"{render_natural_zh(inner_node.args[0])}非{inner_node.label}{end_part}"
                return f"非{inner_zh}{end_part}"
            return f"不{inner_zh}{end_part}"
        return f"{expr.label}{end_part}"
    if k == OperatorKind.IMPLIES and len(expr.args) >= 2:
        lhs, rhs = render_natural_zh(expr.args[0]), render_natural_zh(expr.args[1])
        if md.get("frame") == "precondition_branches":
            return f"{lhs}，{rhs}{end_part}"
        if expr.label == "推":
            return f"{lhs}推{rhs}{end_part}"
        if expr.label == "若则":
            return f"若{lhs}，则{rhs}{end_part}"
        if md.get("implicit_conseq"):
            return f"{lhs}，{rhs}{end_part}"
        return f"{lhs}，{md.get('connective', '则')}{rhs}{end_part}"
    if k == OperatorKind.IFF and len(expr.args) >= 2:
        return f"{render_natural_zh(expr.args[0])}当且仅当{render_natural_zh(expr.args[1])}{end_part}"
    if k == OperatorKind.DEF_EQ and len(expr.args) >= 2:
        lhs = render_natural_zh(expr.args[0])
        rhs = render_natural_zh(expr.args[1])
        cop = md.get("copula")
        if cop:
            return f"{lhs}{cop}{rhs}{end_part}"
        return f"{lhs}，{rhs}{md.get('particle_end', '也')}"
    if k == OperatorKind.COMPARE and len(expr.args) >= 2:
        if md.get("surface") == "不如":
            return f"{render_natural_zh(expr.args[1])}，不如{render_natural_zh(expr.args[0])}{end_part}"
        surf = str(md.get("surface") or md.get("op", ">"))
        if surf == "过半":
            return f"{render_natural_zh(expr.args[0])}过半{end_part}"
        return f"{render_natural_zh(expr.args[0])}{surf}{render_natural_zh(expr.args[1])}{end_part}"
    if k == OperatorKind.FIXPOINT:
        if md.get("transformation") == "reduplication":
            base_node = rd.get("generator") or (expr.args[0] if expr.args else None)
            if base_node is not None:
                b_zh = render_natural_zh(base_node)
                return f"{b_zh}{b_zh}{end_part}"
        if len(expr.args) >= 2:
            return f"愈{render_natural_zh(expr.args[0])}愈{render_natural_zh(expr.args[1])}{end_part}"
    if k == OperatorKind.FW1_WINDOW and expr.args:
        return f"{'，'.join(render_natural_zh(a) for a in expr.args)}{end_part}"
    if k == OperatorKind.FW2_OFFER and expr.args:
        inner_zh = render_natural_zh(expr.args[0])
        if expr.label == "勿" and inner_zh.startswith("不"):
            return f"勿{inner_zh[1:]}{end_part}"
        return f"{expr.label}{inner_zh}{end_part}"
    if k == OperatorKind.AND:
        if md.get("serial_neg"):
            return f"{''.join(render_natural_zh(a) for a in expr.args)}{end_part}"
        if md.get("contains_unmapped"):
            post_relator = str(md.get("post_relator") or "")
            if post_relator and "domain" in rd and len(expr.args) >= 2:
                head = "".join(render_natural_zh(a) for a in expr.args[:-1])
                return f"{head}{post_relator}{render_natural_zh(rd['domain'])}{end_part}"
            return f"{''.join(render_natural_zh(a) for a in expr.args)}{end_part}"
        conn = md.get("connective")
        if conn == "以及" and len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[0])}，以及{render_natural_zh(expr.args[1])}{end_part}"
        if conn == "而" or (not conn and expr.label == "而"):
            return f"{'而'.join(render_natural_zh(a) for a in expr.args)}{end_part}"
        return f"{'，'.join(render_natural_zh(a) for a in expr.args)}{end_part}"
    if k == OperatorKind.OR:
        if md.get("connective") == "非即" and len(expr.args) == 2:
            return f"非{render_natural_zh(expr.args[0])}即{render_natural_zh(expr.args[1])}{end_part}"
        return f"{'或'.join(render_natural_zh(a) for a in expr.args)}{end_part}"
    if k == OperatorKind.PRODUCT:
        return f"{''.join(render_natural_zh(a) for a in expr.args)}{end_part}"
    if expr.args:
        return f"{''.join(render_natural_zh(a) for a in expr.args)}{end_part}"
    return f"{expr.label}{end_part}"


def _normalize_diag_code(raw_code: str, msg: str) -> str:
    if "E-FW2-DUAL-BARE" in msg or raw_code == "E-CGG-FW2-DUAL-BARE":
        return "E-FW2-DUAL-BARE"
    if raw_code.startswith("E-CGG-FW2"):
        return "E-FW2-SMUGGLE"
    if raw_code.startswith("E-CGG-FW1"):
        return "E-FW1-ETERNAL-PROMOTION"
    if raw_code.startswith("E-CGG-READING-U"):
        return "E-READ-IMPORT"
    if raw_code:
        return raw_code
    if ":" in msg:
        return msg.split(":", 1)[0].strip()
    return "E-PARSE-ERROR"


def compile_chinese_sentence(
    text: str,
    *,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
    registry: VerbRegistry | None = None,
    disambiguation_pin: str | None = None,
    lexicon_overlay: Mapping[str, Any] | None = None,
) -> ParseResult:
    """Compile a Classical Chinese sentence via Rust WASM Op 15 into a `SemExpr` AST."""
    if not text or not text.strip():
        return ParseResult(
            ok=False,
            expr=None,
            natural_zh="",
            ambiguities=(),
            unmapped_glyphs=(),
            diagnostics=(ParseDiagnostic("E-EMPTY-INPUT", "Empty input text"),),
            clause_structure="",
            status="REJECTED_EMPTY",
            kernel_admissible=False,
            has_open_locus=False,
            projected_triggered=False,
            severed_present=False,
            parse_count=0,
            parse_count_saturated=False,
            open_locus_prompts=(),
            pinned_ast_hash=None,
        )

    overlay: dict[str, Any] = dict(lexicon_overlay) if lexicon_overlay else {}
    if custom_lexicon:
        existing_entries = list(overlay.get("custom_entries") or ())
        existing_entries.extend(_serialize_lex_entry(e) for e in custom_lexicon.values())
        overlay["custom_entries"] = existing_entries
        existing_keys = list(overlay.get("custom_lexicon_keys") or ())
        overlay["custom_lexicon_keys"] = sorted(set(existing_keys) | set(custom_lexicon.keys()))
    if registry is not None:
        existing_verbs = list(overlay.get("verb_registry_overlay") or ())
        overlay["verb_registry_overlay"] = sorted(set(existing_verbs) | set(registry.names()))

    req: dict[str, Any] = {"text": text}
    if context_school:
        req["context_school"] = context_school
    if overlay:
        req["lexicon_overlay"] = overlay
    if disambiguation_pin is not None and str(disambiguation_pin).strip():
        req["disambiguation_pin"] = {"ast_hash": str(disambiguation_pin).strip()}

    resp = invoke_module(
        "daoli_cgg_wasm",
        15,
        json.dumps(req, ensure_ascii=False).encode("utf-8"),
        parse_float_as_fraction=True,
    )

    ast_raw = resp.get("ast")
    expr = _hydrate_sem_expr(ast_raw) if isinstance(ast_raw, dict) else None

    diags: list[ParseDiagnostic] = []
    seen_msgs: set[str] = set()
    raw_errors = list(resp.get("errors") or ())
    if not raw_errors and isinstance(resp.get("error"), Mapping):
        raw_errors = [resp["error"]]
    for item in raw_errors:
        if isinstance(item, Mapping):
            raw_code = str(item.get("code") or "")
            msg = str(item.get("message") or item.get("msg") or "")
        else:
            raw_code = ""
            msg = str(item)
        code = _normalize_diag_code(raw_code, msg)
        if not msg:
            msg = code
        if msg not in seen_msgs:
            seen_msgs.add(msg)
            diags.append(ParseDiagnostic(code=code, message=msg))

    if expr is not None:
        fw2_ok, fw2_errs = polarity_check_fw2(expr)
        if not fw2_ok:
            for msg in fw2_errs:
                code = _normalize_diag_code("", msg)
                if msg not in seen_msgs:
                    seen_msgs.add(msg)
                    diags.append(ParseDiagnostic(code=code, message=msg))
        fw1_ok, fw1_errs = check_fw1_promotion(expr)
        if not fw1_ok:
            for msg in fw1_errs:
                code = _normalize_diag_code("", msg)
                if msg not in seen_msgs:
                    seen_msgs.add(msg)
                    diags.append(ParseDiagnostic(code=code, message=msg))

    if resp.get("status") == "UNDECIDED_BUDGET_OVERFLOW":
        msg = "UNDECIDED_BUDGET_OVERFLOW: SPPF parse chart exceeded span state limit"
        if msg not in seen_msgs:
            seen_msgs.add(msg)
            diags.append(ParseDiagnostic(code="E-SPPF-SPAN-LIMIT", message=msg))

    alternatives = list(resp.get("alternatives") or ())
    raw_status = str(resp.get("status") or ("UNDECIDED_BUDGET_OVERFLOW" if resp.get("budget_overflow") else ""))
    raw_fate = str(resp.get("fate") or "")
    unmapped = tuple(str(g) for g in (resp.get("unmapped_glyphs") or ()))

    has_open_locus = (
        bool(resp.get("has_open_locus"))
        or bool(unmapped)
        or raw_fate == "OPEN_LOCUS"
        or raw_status == "UNDECIDED_UNMAPPED_YET"
        or any(isinstance(alt, Mapping) and str(alt.get("fate") or "") == "OPEN_LOCUS" for alt in alternatives)
    )
    projected_triggered = (
        bool(resp.get("projected_triggered"))
        or raw_fate == "PROJECTED"
        or any(isinstance(alt, Mapping) and str(alt.get("fate") or "") == "PROJECTED" for alt in alternatives)
    )
    severed_present = (
        bool(resp.get("severed_present"))
        or raw_fate == "SEVERED"
        or any(isinstance(alt, Mapping) and str(alt.get("fate") or "") == "SEVERED" for alt in alternatives)
    )
    raw_parse_count = resp.get("parse_count")
    if isinstance(raw_parse_count, int) and not isinstance(raw_parse_count, bool):
        parse_count = raw_parse_count
    elif raw_status == "UNDECIDED_BUDGET_OVERFLOW" or expr is None:
        parse_count = 0
    else:
        parse_count = max(1, len(alternatives))
    parse_count_saturated = bool(resp.get("parse_count_saturated"))

    ambig: list[dict[str, Any]] = []
    if resp.get("ambiguous_multi_parse") or len(alternatives) > 1 or parse_count >= 2 or parse_count_saturated:
        for idx, alt in enumerate(alternatives):
            if not isinstance(alt, Mapping):
                continue
            alt_ast = alt.get("ast")
            ambig.append({
                "index": idx,
                "rank": int(alt.get("rank", idx + 1)),
                "ast_hash": str(alt.get("ast_hash", "")),
                "status": str(alt.get("status") or raw_status),
                "fate": str(alt.get("fate") or raw_fate),
                "quotient_sig": str(alt.get("quotient_sig", "")),
                "clause_structure": _describe_structure(_hydrate_sem_expr(alt_ast)) if isinstance(alt_ast, dict) else "",
            })

    raw_prompts = resp.get("open_locus_prompts")
    open_locus_prompts: tuple[dict[str, Any], ...] = tuple(
        dict(p) for p in (raw_prompts or ()) if isinstance(p, Mapping)
    )
    raw_pinned = resp.get("pinned_ast_hash")
    pinned_ast_hash: str | None = (
        str(raw_pinned) if isinstance(raw_pinned, str) and raw_pinned.strip() else None
    )

    has_blocking_diag = any(
        d.code.startswith(("E-FW1", "E-FW2", "E-READ", "E-SPPF", "E-PARSE", "E-EMPTY", "E-CGG"))
        for d in diags
    )
    ok = bool(resp.get("ok")) and (expr is not None) and not has_blocking_diag
    if not raw_status:
        if has_open_locus:
            status = "UNDECIDED_UNMAPPED_YET"
        elif ok:
            status = "KERNEL_ADMISSIBLE"
        elif any(d.code.startswith("E-FW2") for d in diags):
            status = "REJECTED_FW2"
        elif any(d.code.startswith("E-READ") for d in diags):
            status = "REJECTED_READING_U"
        else:
            status = "REJECTED_PARSE"
    else:
        status = raw_status
    if status == "KERNEL_ADMISSIBLE" and not ok:
        status = "REJECTED_FW2" if any(d.code.startswith("E-FW2") for d in diags) else "REJECTED_PARSE"

    resp_ka = resp.get("kernel_admissible")
    kernel_admissible = (
        (bool(resp_ka) if resp_ka is not None else ok)
        and ok
        and (not has_open_locus)
        and (status != "UNDECIDED_BUDGET_OVERFLOW")
    )

    natural_zh = render_natural_zh(expr) if expr is not None else ""
    clause_structure = _describe_structure(expr) if expr is not None else ""
    return ParseResult(
        ok=ok,
        expr=expr,
        natural_zh=natural_zh,
        ambiguities=tuple(ambig),
        unmapped_glyphs=unmapped,
        diagnostics=tuple(diags),
        clause_structure=clause_structure,
        status=status,
        kernel_admissible=kernel_admissible,
        has_open_locus=has_open_locus,
        projected_triggered=projected_triggered,
        severed_present=severed_present,
        parse_count=parse_count,
        parse_count_saturated=parse_count_saturated,
        open_locus_prompts=open_locus_prompts,
        pinned_ast_hash=pinned_ast_hash,
    )


__all__ = [
    "ParseDiagnostic",
    "ParseResult",
    "compile_chinese_sentence",
    "render_natural_zh",
]
