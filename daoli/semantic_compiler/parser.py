"""Compositional Full-Sentence Chinese Semantic Parser for Seeing the Way (见道).

Pure Python 3.11+ stdlib (`-B -O`-safe: zero `assert`, zero `float`).
Implements a genuine multi-stage compositional compiler pipeline without
whole-sentence lookup tables:
  1. Segmentation: longest-match greedy forward tokenizer with `@tag` sense
     annotations, `UNMAPPED_YET` preservation (Rule 2), and `当` FW2 guard.
  2. Clause & Frame Recognizer: splits multi-sentence / multi-clause Chinese
     punctuation and recognizes universal quantifiers (`凡…必…`), conditionals
     (`若…则…` / `…即…`), definitions (`…者，…也` / `…矣`), escalation (`愈A愈B`),
     preference (`X，不如Y`), FW1 expressibility bounds (`道可道，非常道`), and
     symmetric `互文` parallel clauses (`不以物喜，不以己悲`).
  3. Intra-clause Role & Particle Grammar: resolves `之`, `以`, `于`, `自`, `至`,
     `从`, `所`, `者`, `能`, `可`, `仅`, `强`, `不/非/无`, and attaches structured
     roles (`agent`, `target`, `means`, `domain`) and evaluator metadata.
  4. Classical Transformation Reducer: lowers `名动` (`AA` noun unfold),
     `意动` (`老吾老` / `小天下` / `以A为B`), `使动` (`使XV` / `断其源` / `绝外源`),
     `互文` (`expand_dist_cross`), and `叠词` (`生生` / `步步` / `层层`).
  5. Firewall 2 & Rule 2 Checker: enforces `polarity_check_fw2`, guards bare
     `当`, and preserves unknown Hanzi and `如` as `OperatorKind.UNMAPPED_YET`.
"""
from __future__ import annotations

import inspect
import re
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Any

from . import algebra
from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    check_fw1_promotion,
    expand_dist_cross,
    make_causative,
    make_noun_unfold,
    make_putative,
    make_redup,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from .verb_schemas import (
    BUILTIN_VERB_SCHEMAS,
    VerbRegistry,
    default_verb_registry,
    get_verb_schema,
    make_verb_expr,
)
from .lexicon import (
    CAUSATIVE_CHANGE_VERBS,
    CHANG_THREE_WAY_SPLIT,
    CLASSICAL_REDUCTIONS_WALL3,
    F5_TEMPORAL_LEXICON,
    GRADABLE_PUTATIVE_ADJS,
    LEXICON,
    LexEntry,
    MULTI_WORD_LEXEMES,
    PAIRED_POLES,
    POSITIONAL_SHIFT_SPECS,
    PositionalShiftMode,
    ROLE_NOUNS,
    UnfoldingMode,
    disambiguate_with_context,
    lookup_lex,
    specialize_positional_unfolding,
)


# ---------------------------------------------------------------------------
# Public Diagnostic & Result Types
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class ParseDiagnostic:
    """Structured compiler diagnostic with byte/char span."""

    code: str
    message: str
    span: tuple[int, int] = (0, 0)


@dataclass(frozen=True, slots=True)
class ParseResult:
    """Result of compiling a Chinese sentence into a compositional SemExpr AST."""

    ok: bool
    expr: SemExpr | None
    natural_zh: str
    ambiguities: tuple[dict[str, Any], ...]
    unmapped_glyphs: tuple[str, ...]
    diagnostics: tuple[ParseDiagnostic, ...]
    clause_structure: str


# ---------------------------------------------------------------------------
# Internal Token Representation & Helpers
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class _Tok:
    raw: str
    entry: LexEntry
    span: tuple[int, int]
    is_bare_dang: bool = False
    is_unmapped: bool = False


_SENTENCE_SPLIT_RE = re.compile(r"[。；;！？!\?\n]+")
_CLAUSE_SPLIT_CHARS = frozenset({"，", ",", "、"})
_IGNORED_CHARS = frozenset({" ", "\t", "\r", "「", "」", "『", "』", "“", "”", "‘", "’", "：", ":"})
_HANZI_RE = re.compile(r"[\u4e00-\u9fff]")
_TAG_SUFFIX_RE = re.compile(r"@(墨子|左传|古文字|孟子|法家|生生|[A-Za-z0-9_]+|[\u4e00-\u9fff])")
_ITERATIVE_REDUP_GLYPHS = frozenset({"生", "步", "层", "环", "代", "久", "常", "永", "缓", "渐"})

_VERB_EFFECT_KINDS: dict[str, str] = {
    "断": "sever_inflow",
    "绝": "sever_inflow",
    "盲": "blind_external",
    "锁": "lock",
    "闭": "lock",
    "抓": "lock",
    "束": "lock",
    "控": "lock",
    "开": "open_interface",
}

_SCOPE_FROM_GLYPH: dict[str, str] = {
    "表": "surface",
    "表面": "surface",
    "底": "deep",
    "底层": "deep",
    "外": "external",
    "外察": "external",
    "外源": "external",
    "外补": "external",
    "自": "self",
    "旧绩": "self",
    "己": "self",
    "内": "self",
    "内储": "self",
    "自盲": "self",
    "盲区": "self",
}

_POSSESSIVE_PRONOUNS = frozenset({"吾", "其", "己", "我", "他", "此", "彼", "厥"})
_DIRECTION_GLYPHS = frozenset({"向外", "向内"})
_ASPECT_ADVERBS = frozenset({"复", "渐", "仍"})
_RECIPIENT_CANDIDATES = frozenset({"甲", "乙", "人", "民", "彼", "他", "我", "己", "君", "臣", "父", "子"})
_NEG_GLYPHS = frozenset({"不", "非", "未", "莫", "匪"})

_CMP_OP_BY_SURFACE: dict[str, str] = {
    "高于": ">",
    "大于": ">",
    "胜于": ">",
    "逾": ">",
    "过半": ">",
    "不低于": ">=",
    "不小于": ">=",
    "不少于": ">=",
    "低于": "<",
    "小于": "<",
    "不及": "<",
    "不高于": "<=",
    "不大于": "<=",
    "不超过": "<=",
    "不逾": "<=",
    "等于": "==",
    "同于": "==",
    "不等于": "!=",
    "异于": "!=",
}

_CN_DIGITS: dict[str, int] = {
    "零": 0,
    "〇": 0,
    "一": 1,
    "二": 2,
    "两": 2,
    "三": 3,
    "四": 4,
    "五": 5,
    "六": 6,
    "七": 7,
    "八": 8,
    "九": 9,
}
_CN_UNITS: dict[str, int] = {"十": 10, "百": 100, "千": 1000, "万": 10000}
_CN_FRAC_RE = re.compile(r"([零〇一二两三四五六七八九十百千万]+)分之([零〇一二两三四五六七八九十百千万]+)")
_CN_INT_RE = re.compile(r"[零〇一二两三四五六七八九十百千万]+")
_ASCII_NUM_RE = re.compile(r"\d+(?:/\d+)?")


def _parse_cn_int(text: str) -> int | None:
    """Parse an exact Chinese integer string into ``int`` (zero floats)."""
    if not text:
        return None
    if len(text) == 1 and text in _CN_DIGITS:
        return _CN_DIGITS[text]
    total = 0
    current = 0
    saw_token = False
    for ch in text:
        if ch in _CN_DIGITS:
            current = _CN_DIGITS[ch]
            saw_token = True
        elif ch in _CN_UNITS:
            unit = _CN_UNITS[ch]
            saw_token = True
            if unit == 10000:
                total = (total + current) * unit
                current = 0
            else:
                if current == 0:
                    current = 1
                total += current * unit
                current = 0
        else:
            return None
    if not saw_token:
        return None
    return total + current


def _parse_exact_num_from_entry(entry: LexEntry) -> int | Fraction | None:
    """Extract an exact ``int`` or ``Fraction`` value from a numeral/comparator entry."""
    if entry.senses:
        val = entry.senses[0].get("value")
        if isinstance(val, (int, Fraction)) and not isinstance(val, bool):
            return val
    g = entry.glyph
    if g == "半":
        return Fraction(1, 2)
    m_frac = _CN_FRAC_RE.fullmatch(g)
    if m_frac:
        den = _parse_cn_int(m_frac.group(1))
        num = _parse_cn_int(m_frac.group(2))
        if num is not None and den is not None and den != 0:
            return Fraction(num, den)
    if _ASCII_NUM_RE.fullmatch(g):
        if "/" in g:
            num_s, den_s = g.split("/", 1)
            den_i = int(den_s)
            if den_i != 0:
                return Fraction(int(num_s), den_i)
        return int(g)
    return _parse_cn_int(g)


def _f5_lex_entry(token: str) -> LexEntry | None:
    """Materialize an ``ASPECT_TIME`` ``LexEntry`` from ``F5_TEMPORAL_LEXICON``."""
    spec = F5_TEMPORAL_LEXICON.get(token)
    if spec is None:
        return None
    stratum = Stratum(spec["stratum"])
    erl = "G5_FW2" if stratum is Stratum.S3 else ("G1_PROJ" if stratum is Stratum.S2 else "G0_LOGIC")
    return LexEntry(
        glyph=token,
        category="ASPECT_TIME",
        fiber="TemporalAnchor",
        erlangen=erl,
        stratum=stratum,
        senses=(
            {
                "sense": spec["role"],
                "gloss": f"{token} ({spec['role']})",
                "time_atom": spec["time_atom"],
                "f5_role": spec["role"],
                "f5_stratum": spec["stratum"],
            },
        ),
        unfolding_mode=UnfoldingMode.FEEDBACK_FIXPOINT,
        supported_shifts=(PositionalShiftMode.NONE,),
    )


def _parser_builtin_entry(token: str) -> LexEntry | None:
    """Resolve parser-level comparators, Wall 3 connectives, and measure carriers."""
    if token in _CMP_OP_BY_SURFACE:
        op = _CMP_OP_BY_SURFACE[token]
        sense: dict[str, Any] = {"sense": f"cmp_{op}", "gloss": token, "cmp_op": op}
        if token == "过半":
            sense["value"] = Fraction(1, 2)
        return LexEntry(
            glyph=token,
            category="PARTICLE_COMP",
            fiber="LogicCombinator",
            erlangen="G2_INV",
            stratum=Stratum.S1,
            senses=(sense,),
        )
    if token == "否则":
        return LexEntry(
            glyph="否则",
            category="PARTICLE_ELSE",
            fiber="LogicCombinator",
            erlangen="G0_LOGIC",
            stratum=Stratum.S1,
            senses=({"sense": "else_not_then", "gloss": "不·然·则", "expansion": CLASSICAL_REDUCTIONS_WALL3["否则"]},),
        )
    if token == "抑或":
        return LexEntry(
            glyph="抑或",
            category="PARTICLE_DISJ",
            fiber="LogicCombinator",
            erlangen="G0_LOGIC",
            stratum=Stratum.S1,
            senses=({"sense": "disj", "gloss": "抑或 (or)"},),
        )
    if token in ("稳度", "值", "度"):
        return LexEntry(
            glyph=token,
            category="CARRIER",
            fiber="DomainCarrier",
            erlangen="G1_PROJ",
            stratum=Stratum.S1,
            senses=({"sense": "measure_carrier", "gloss": token},),
        )
    if token == "半":
        return LexEntry(
            glyph="半",
            category="NUMERAL",
            fiber="LogicCombinator",
            erlangen="G0_LOGIC",
            stratum=Stratum.S1,
            senses=({"sense": "half", "gloss": "1/2", "value": Fraction(1, 2)},),
        )
    return None


_PARSER_MULTI_LEXEMES: frozenset[str] = frozenset(
    k for k in (*_CMP_OP_BY_SURFACE.keys(), "否则", "抑或", "稳度") if len(k) > 1
)


def _is_direction_tok(tok: _Tok) -> bool:
    """Return True if ``tok`` is a built-in or custom-lexicon directional token."""
    if tok.entry.glyph in _DIRECTION_GLYPHS:
        return True
    return bool(tok.entry.senses and tok.entry.senses[0].get("direction"))


def _join_taint(a: Taint, b: Taint) -> Taint:
    """Join two taints compatibly regardless of whether join_checked is method/staticmethod/fn."""
    mod_fn = getattr(algebra, "join_checked", None)
    if callable(mod_fn):
        return mod_fn(a, b)
    static_attr = inspect.getattr_static(Taint, "join_checked", None)
    if isinstance(static_attr, staticmethod):
        return getattr(Taint, "join_checked")(a, b)
    meth = getattr(a, "join_checked", None)
    if callable(meth):
        return meth(b)
    return a


def _join_many_taints(exprs: tuple[SemExpr, ...] | list[SemExpr]) -> Taint:
    if not exprs:
        return Taint.clean_s1()
    acc = exprs[0].taint
    for item in exprs[1:]:
        acc = _join_taint(acc, item.taint)
    return acc


def _taint_for_entry(entry: LexEntry) -> Taint:
    if entry.stratum == Stratum.S3:
        return Taint.s3(f"lex:{entry.glyph}")
    if entry.stratum == Stratum.S2:
        return Taint.s2()
    if entry.stratum == Stratum.U:
        return Taint.reading_u()
    return Taint.clean_s1()


def _merge_meta(
    existing: tuple[tuple[str, Any], ...],
    extra: tuple[tuple[str, Any], ...],
) -> tuple[tuple[str, Any], ...]:
    seen = {k: v for k, v in existing}
    out = list(existing)
    for k, v in extra:
        if k not in seen:
            seen[k] = v
            out.append((k, v))
        elif seen[k] != v:
            # Replace existing key value cleanly
            out = [(ok, v if ok == k else ov) for ok, ov in out]
            seen[k] = v
    return tuple(out)


def _infer_scope_from_expr(expr: SemExpr | None) -> str | None:
    if expr is None:
        return None
    md = meta_dict(expr)
    if "scope" in md:
        return str(md["scope"])
    if expr.label in _SCOPE_FROM_GLYPH:
        return _SCOPE_FROM_GLYPH[expr.label]
    for ch in expr.label:
        if ch in _SCOPE_FROM_GLYPH:
            return _SCOPE_FROM_GLYPH[ch]
    for child in expr.args:
        sc = _infer_scope_from_expr(child)
        if sc is not None:
            return sc
    for _, rv in expr.roles:
        sc = _infer_scope_from_expr(rv)
        if sc is not None:
            return sc
    return None


def _expr_contains_stratum(expr: SemExpr, target: Stratum) -> bool:
    if expr.taint.stratum == target:
        return True
    for child in expr.args:
        if _expr_contains_stratum(child, target):
            return True
    for _, rv in expr.roles:
        if _expr_contains_stratum(rv, target):
            return True
    return False


# ---------------------------------------------------------------------------
# Stage 1: Segmentation & Lexicon Resolution
# ---------------------------------------------------------------------------

def _registry_verb_entry(token: str, registry: VerbRegistry | None) -> LexEntry | None:
    """Synthesize a LexEntry for a verb registered in ``registry`` but absent from LEXICON."""
    if registry is None:
        return None
    schema = get_verb_schema(token, registry=registry)
    if schema is None:
        return None
    return LexEntry(
        glyph=token,
        category="VERB_ACTION",
        fiber="EmbodiedVerb",
        erlangen="G3_DYN",
        stratum=Stratum.S1,
        senses=({"sense": "registered_verb", "gloss": schema.summary_zh or token},),
    )


def _segment_clause(
    clause_text: str,
    base_offset: int,
    *,
    full_text: str,
    context_school: str | None,
    custom_lexicon: dict[str, LexEntry] | None,
    registry: VerbRegistry | None,
    ambiguities: list[dict[str, Any]],
    seen_amb_keys: set[tuple[str, str]],
    unmapped_glyphs: list[str],
    diagnostics: list[ParseDiagnostic],
) -> list[_Tok]:
    extra_multi: list[str] = []
    if custom_lexicon:
        extra_multi.extend(k for k in custom_lexicon if len(k) > 1)
    if registry is not None:
        extra_multi.extend(k for k in registry.names() if len(k) > 1 and k not in extra_multi)
    extra_multi_set = set(extra_multi)
    multi_candidates = tuple(
        sorted(
            extra_multi_set | set(MULTI_WORD_LEXEMES) | _PARSER_MULTI_LEXEMES,
            key=lambda s: (len(s), s in extra_multi_set),
            reverse=True,
        )
    )

    tokens: list[_Tok] = []
    i = 0
    n = len(clause_text)

    while i < n:
        ch = clause_text[i]
        if ch in _IGNORED_CHARS:
            i += 1
            continue

        # 1. Explicit `@tag` annotation (e.g. `当@即`, `常@频`, `止@mozi`, `已@f5`)
        if i + 1 < n and clause_text[i + 1] == "@":
            m = _TAG_SUFFIX_RE.match(clause_text, i + 1)
            if m:
                tok_str = clause_text[i:m.end()]
                tag_part = m.group(1)
                if tag_part.lower() == "f5" and ch in F5_TEMPORAL_LEXICON:
                    entry = _f5_lex_entry(ch) or lookup_lex(
                        tok_str,
                        context_school=context_school,
                        custom_lexicon=custom_lexicon,
                    )
                else:
                    entry = lookup_lex(
                        tok_str,
                        context_school=context_school,
                        custom_lexicon=custom_lexicon,
                    )
                span = (base_offset + i, base_offset + m.end())
                is_unmapped = entry.category == "UNMAPPED_YET"
                if is_unmapped and ch not in unmapped_glyphs:
                    unmapped_glyphs.append(ch)
                tokens.append(_Tok(tok_str, entry, span, is_unmapped=is_unmapped))
                i = m.end()
                continue

        # 1b. Exact Chinese rational phrase (`二分之一`, `四分之三`, ...) or ASCII int/rational (`3`, `1/2`)
        m_frac = _CN_FRAC_RE.match(clause_text, i)
        if m_frac:
            tok_str = m_frac.group(0)
            den = _parse_cn_int(m_frac.group(1))
            num = _parse_cn_int(m_frac.group(2))
            if num is not None and den is not None and den != 0:
                val = Fraction(num, den)
                entry = LexEntry(
                    glyph=tok_str,
                    category="NUMERAL",
                    fiber="LogicCombinator",
                    erlangen="G0_LOGIC",
                    stratum=Stratum.S1,
                    senses=({"sense": "fraction", "gloss": str(val), "value": val},),
                )
                tokens.append(_Tok(tok_str, entry, (base_offset + i, base_offset + m_frac.end())))
                i = m_frac.end()
                continue

        m_ascii = _ASCII_NUM_RE.match(clause_text, i)
        if m_ascii:
            tok_str = m_ascii.group(0)
            if "/" in tok_str:
                num_s, den_s = tok_str.split("/", 1)
                den_i = int(den_s)
                val_num: int | Fraction = Fraction(int(num_s), den_i) if den_i != 0 else int(num_s)
            else:
                val_num = int(tok_str)
            entry = LexEntry(
                glyph=tok_str,
                category="NUMERAL",
                fiber="LogicCombinator",
                erlangen="G0_LOGIC",
                stratum=Stratum.S1,
                senses=({"sense": "numeral", "gloss": str(val_num), "value": val_num},),
            )
            tokens.append(_Tok(tok_str, entry, (base_offset + i, base_offset + m_ascii.end())))
            i = m_ascii.end()
            continue

        # 2. Longest-match multi-character lexeme
        matched_multi: str | None = None
        for cand in multi_candidates:
            if clause_text.startswith(cand, i):
                # Do not swallow `@` if followed by explicit tag on last char
                after_idx = i + len(cand)
                if after_idx < n and clause_text[after_idx] == "@":
                    continue
                matched_multi = cand
                break

        if matched_multi is not None:
            entry = lookup_lex(
                matched_multi,
                context_school=context_school,
                custom_lexicon=custom_lexicon,
            )
            if entry.category == "UNMAPPED_YET":
                reg_entry = _registry_verb_entry(matched_multi, registry)
                if reg_entry is not None:
                    entry = reg_entry
                else:
                    builtin_entry = _parser_builtin_entry(matched_multi)
                    if builtin_entry is not None:
                        entry = builtin_entry
            entry, amb = disambiguate_with_context(
                entry, context_text=full_text, context_school=context_school
            )
            if amb is not None:
                key = (amb["glyph"], str(amb["selected"]))
                if key not in seen_amb_keys:
                    seen_amb_keys.add(key)
                    ambiguities.append(amb)
            span = (base_offset + i, base_offset + i + len(matched_multi))
            is_unmapped = entry.category == "UNMAPPED_YET"
            if is_unmapped and matched_multi not in unmapped_glyphs:
                unmapped_glyphs.append(matched_multi)
            tokens.append(_Tok(matched_multi, entry, span, is_unmapped=is_unmapped))
            i += len(matched_multi)
            continue

        # 2b. Multi-char Chinese integer (`二十五`, `十二`, ...) when not in LEXICON
        if ch in _CN_DIGITS or ch in _CN_UNITS:
            m_cint = _CN_INT_RE.match(clause_text, i)
            if m_cint and len(m_cint.group(0)) > 1:
                cand_int = m_cint.group(0)
                parsed_ci = _parse_cn_int(cand_int)
                if parsed_ci is not None and not any(cand_int.startswith(m_w) for m_w in MULTI_WORD_LEXEMES):
                    entry = LexEntry(
                        glyph=cand_int,
                        category="NUMERAL",
                        fiber="LogicCombinator",
                        erlangen="G0_LOGIC",
                        stratum=Stratum.S1,
                        senses=({"sense": "integer", "gloss": str(parsed_ci), "value": parsed_ci},),
                    )
                    tokens.append(_Tok(cand_int, entry, (base_offset + i, base_offset + m_cint.end())))
                    i = m_cint.end()
                    continue

        # 3. Single character
        entry = lookup_lex(
            ch,
            context_school=context_school,
            custom_lexicon=custom_lexicon,
        )
        if entry.category == "UNMAPPED_YET":
            reg_entry = _registry_verb_entry(ch, registry)
            if reg_entry is not None:
                entry = reg_entry
            else:
                f5_entry = _f5_lex_entry(ch)
                if f5_entry is not None:
                    entry = f5_entry
                else:
                    builtin_entry = _parser_builtin_entry(ch)
                    if builtin_entry is not None:
                        entry = builtin_entry
                    elif ch in _CN_DIGITS or ch in _CN_UNITS:
                        ci = _parse_cn_int(ch)
                        if ci is not None:
                            entry = LexEntry(
                                glyph=ch,
                                category="NUMERAL",
                                fiber="LogicCombinator",
                                erlangen="G0_LOGIC",
                                stratum=Stratum.S1,
                                senses=({"sense": "integer", "gloss": str(ci), "value": ci},),
                            )
        span = (base_offset + i, base_offset + i + 1)

        # Bare `当` FW2 dual-position check
        if ch == "当" and entry.category == "FW2_DUAL_GUARD":
            diagnostics.append(
                ParseDiagnostic(
                    code="E-FW2-DUAL-BARE",
                    message=(
                        "Bare `当` is guarded by Firewall 2 dual-position split; "
                        "disambiguate as `当@即` (↔), `当@今` (now), or `当@应` (deontic O)."
                    ),
                    span=span,
                )
            )
            tokens.append(_Tok(ch, entry, span, is_bare_dang=True))
            i += 1
            continue

        entry, amb = disambiguate_with_context(
            entry, context_text=full_text, context_school=context_school
        )
        if amb is not None:
            key = (amb["glyph"], str(amb["selected"]))
            if key not in seen_amb_keys:
                seen_amb_keys.add(key)
                ambiguities.append(amb)

        is_unmapped = entry.category == "UNMAPPED_YET"
        if is_unmapped and (_HANZI_RE.match(ch) or ch == "如"):
            if ch not in unmapped_glyphs:
                unmapped_glyphs.append(ch)
        tokens.append(_Tok(ch, entry, span, is_unmapped=is_unmapped))
        i += 1

    return tokens


def _split_comma_clauses(
    sent_text: str,
    sent_offset: int,
) -> list[tuple[str, int]]:
    clauses: list[tuple[str, int]] = []
    start = 0
    for idx, ch in enumerate(sent_text):
        if ch in _CLAUSE_SPLIT_CHARS:
            piece = sent_text[start:idx].strip()
            if piece:
                lead_ws = len(sent_text[start:idx]) - len(sent_text[start:idx].lstrip())
                clauses.append((piece, sent_offset + start + lead_ws))
            start = idx + 1
    tail = sent_text[start:].strip()
    if tail:
        lead_ws = len(sent_text[start:]) - len(sent_text[start:].lstrip())
        clauses.append((tail, sent_offset + start + lead_ws))
    return clauses


# ---------------------------------------------------------------------------
# Stage 3 & 4: Intra-clause AST Builders & Transformations
# ---------------------------------------------------------------------------

def _atom_from_tok(tok: _Tok) -> SemExpr:
    e = tok.entry
    taint = _taint_for_entry(e)
    if tok.is_unmapped or e.category == "UNMAPPED_YET":
        return SemExpr(
            kind=OperatorKind.UNMAPPED_YET,
            label=tok.raw,
            taint=taint,
            meta=(("glyph", tok.raw), ("unmapped", tok.raw), ("status", "依然未知")),
        )

    scope = e.senses[0].get("scope") if e.senses else None
    if scope is None:
        scope = _SCOPE_FROM_GLYPH.get(e.glyph)
    extra_meta: list[tuple[str, Any]] = []
    if e.senses and "sense_tag" in e.senses[0]:
        extra_meta.append(("sense_tag", e.senses[0]["sense_tag"]))
    if e.senses and "school" in e.senses[0]:
        extra_meta.append(("school", e.senses[0]["school"]))
    if scope is not None:
        extra_meta.append(("scope", scope))

    f5_spec = F5_TEMPORAL_LEXICON.get(tok.raw) or F5_TEMPORAL_LEXICON.get(e.glyph)
    if e.senses and "time_atom" in e.senses[0]:
        extra_meta.append(("time_atom", e.senses[0]["time_atom"]))
    elif f5_spec is not None:
        extra_meta.append(("time_atom", f5_spec["time_atom"]))
    if e.senses and "f5_role" in e.senses[0]:
        extra_meta.append(("f5_role", e.senses[0]["f5_role"]))
    elif f5_spec is not None:
        extra_meta.append(("f5_role", f5_spec["role"]))
    if e.senses and "f5_stratum" in e.senses[0]:
        extra_meta.append(("f5_stratum", e.senses[0]["f5_stratum"]))
    elif f5_spec is not None and e.category == "ASPECT_TIME":
        extra_meta.append(("f5_stratum", f5_spec["stratum"]))

    if e.glyph in ("常@恒", "恒", "永"):
        extra_meta.append(("eternal_claim", True))
    if e.glyph == "常@频" or (f5_spec is not None and f5_spec["stratum"] == "S2" and e.category in ("ASPECT_TIME", "PARTICLE_ASSESS")):
        taint = _join_taint(taint, Taint.s2())
        extra_meta.append(("fw1_monitor", True))
        extra_meta.append(("finite_horizon", True))

    if e.category == "NUMERAL":
        num_val = _parse_exact_num_from_entry(e)
        if num_val is not None:
            extra_meta.append(("value", num_val))
        return SemExpr(
            kind=OperatorKind.CARRIER,
            label=str(num_val) if num_val is not None else e.glyph,
            taint=taint,
            meta=tuple(extra_meta),
        )

    if e.category in ("PROPERTY", "PRED"):
        kind = OperatorKind.PRED
    elif e.category == "QUOTIENT":
        kind = OperatorKind.QUOTIENT
    elif e.category in ("OBSERVE",):
        kind = OperatorKind.OBSERVE
        extra_meta.append(("verb", e.glyph))
    elif e.category == "DO_INTERVENE":
        kind = OperatorKind.DO_INTERVENE
        extra_meta.append(("verb", e.glyph))
        if e.glyph in _VERB_EFFECT_KINDS:
            extra_meta.append(("effect_kind", _VERB_EFFECT_KINDS[e.glyph]))
    elif e.category == "VERB_ACTION":
        kind = OperatorKind.VERB_ACTION
        extra_meta.append(("verb", e.glyph))
    elif e.category in ("ORIENTATION", "VALUATION", "MODAL_DEONTIC"):
        kind = OperatorKind.FW2_OFFER
    else:
        kind = OperatorKind.CARRIER

    return SemExpr(
        kind=kind,
        label=e.glyph,
        taint=taint,
        meta=tuple(extra_meta),
    )


def _wrap_negs(neg_glyphs: list[str] | tuple[str, ...], inner: SemExpr) -> SemExpr:
    """Wrap ``inner`` with outer-to-inner ``OperatorKind.NOT`` layers."""
    acc = inner
    for ng in reversed(neg_glyphs):
        acc = SemExpr(
            kind=OperatorKind.NOT,
            label=ng,
            args=(acc,),
            roles=(("inner", acc),),
            taint=acc.taint,
        )
    return acc


def _is_f5_temporal_prefix_tok(tok: _Tok, next_tok: _Tok | None) -> bool:
    """Return True if ``tok`` acts as an F5 temporal aspect prefix before ``next_tok``."""
    g = tok.entry.glyph
    if g in ("常@频", "常@恒", "恒", "永", "曾", "既", "仍", "将", "暂", "遂", "顿", "始", "终", "尽", "先", "早", "后", "晚", "待", "再"):
        if g == "仍" and next_tok is not None and next_tok.entry.glyph == "为":
            return False
        return next_tok is not None and (
            next_tok.entry.category in ("PROPERTY", "PRED", "VERB_ACTION", "OBSERVE", "DO_INTERVENE", "ASPECT_TIME", "CARRIER")
            or next_tok.entry.glyph in _NEG_GLYPHS
        )
    if g == "已" and next_tok is not None:
        return next_tok.entry.category in ("PROPERTY", "PRED", "ASPECT_TIME")
    return False


def _wrap_f5_temporal(tok: _Tok, inner: SemExpr) -> SemExpr:
    """Attach F5 temporal provenance / FW1 window around ``inner``."""
    g = tok.entry.glyph
    f5_spec = F5_TEMPORAL_LEXICON.get(tok.raw) or F5_TEMPORAL_LEXICON.get(g)
    if f5_spec is None:
        return inner
    f5_stratum = Stratum(f5_spec["stratum"])
    t_join = inner.taint
    if f5_stratum is Stratum.S2:
        t_join = _join_taint(t_join, Taint.s2())
    elif f5_stratum is Stratum.S3:
        t_join = _join_taint(t_join, Taint.s3(f"f5:{g}"))

    extra: list[tuple[str, Any]] = [
        ("temporal_aspect", g),
        ("time_atom", f5_spec["time_atom"]),
        ("f5_role", f5_spec["role"]),
        ("f5_stratum", f5_spec["stratum"]),
    ]
    if g in ("常@恒", "恒", "永"):
        extra.append(("eternal_claim", True))
    if f5_stratum is Stratum.S2:
        extra.append(("fw1_monitor", True))
        extra.append(("finite_horizon", True))
        if g == "常@频":
            return SemExpr(
                kind=OperatorKind.FW1_WINDOW,
                label=f"常@频({inner.label})",
                args=(inner,),
                roles=(("observed", inner),),
                taint=t_join,
                meta=tuple(extra) + (("overall_certification", OVERALL_CERTIFICATION),),
            )
    return replace(
        inner,
        taint=t_join,
        meta=_merge_meta(inner.meta, tuple(extra)),
    )


def _parse_compare_lhs(toks: list[_Tok], *, registry: VerbRegistry | None = None) -> SemExpr:
    """Parse comparison LHS, stripping possessive ``其/此/彼/吾`` over a direct attribute carrier."""
    if not toks:
        return SemExpr(OperatorKind.CARRIER, "空", taint=Taint.clean_s1())
    if len(toks) >= 2 and toks[0].entry.glyph in ("其", "此", "彼", "吾"):
        return _parse_compare_lhs(toks[1:], registry=registry)
    if len(toks) == 1:
        return _atom_from_tok(toks[0])
    if all(t.entry.category in ("CARRIER", "PROPERTY", "PRED", "NOUN") for t in toks):
        lbl = "".join(t.entry.glyph for t in toks)
        return SemExpr(
            kind=OperatorKind.CARRIER,
            label=lbl,
            taint=_join_many_taints([_atom_from_tok(t) for t in toks]),
        )
    return _parse_np(toks, registry=registry)


def _parse_compare_rhs(toks: list[_Tok], *, registry: VerbRegistry | None = None) -> SemExpr:
    """Parse comparison RHS scalar (exact int/Fraction) or attribute/carrier node."""
    if not toks:
        return SemExpr(OperatorKind.CARRIER, "空", taint=Taint.clean_s1())
    if len(toks) == 1:
        val = _parse_exact_num_from_entry(toks[0].entry)
        if val is not None:
            return SemExpr(
                kind=OperatorKind.CARRIER,
                label=str(val),
                taint=_taint_for_entry(toks[0].entry),
                meta=(("value", val),),
            )
    return _parse_compare_lhs(toks, registry=registry)


def _try_parse_comparison(toks: list[_Tok], *, registry: VerbRegistry | None = None) -> SemExpr | None:
    """Parse non-boolean exact comparisons (`高于`, `小于`, `不低于`, `过半`, `等于`, `不等于`, etc.)."""
    if len(toks) < 2:
        return None
    # Trailing `过半` -> `lhs > 1/2` (supporting negation particles before `过半`, e.g. `非过半`)
    if toks[-1].entry.glyph == "过半":
        lhs_toks_h = list(toks[:-1])
        neg_chain_h: list[str] = []
        while (
            lhs_toks_h
            and lhs_toks_h[-1].entry.glyph in _NEG_GLYPHS
            and lhs_toks_h[-1].raw != "非常"
        ):
            neg_chain_h.insert(0, lhs_toks_h[-1].entry.glyph)
            lhs_toks_h = lhs_toks_h[:-1]
        if not lhs_toks_h:
            return None
        lhs = _parse_compare_lhs(lhs_toks_h, registry=registry)
        rhs = SemExpr(
            kind=OperatorKind.CARRIER,
            label="1/2",
            taint=Taint.clean_s1(),
            meta=(("value", Fraction(1, 2)),),
        )
        cmp_h = SemExpr(
            kind=OperatorKind.COMPARE,
            label=f"{lhs.label}>1/2",
            args=(lhs, rhs),
            roles=(("lhs", lhs), ("rhs", rhs)),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("op", ">"), ("surface", "过半"), ("expected", Fraction(1, 2))),
        )
        return _wrap_negs(neg_chain_h, cmp_h) if neg_chain_h else cmp_h

    cmp_idx = next(
        (
            j
            for j in range(1, len(toks) - 1)
            if toks[j].entry.glyph in _CMP_OP_BY_SURFACE
        ),
        None,
    )
    if cmp_idx is None:
        return None
    cmp_tok = toks[cmp_idx]
    cmp_op = _CMP_OP_BY_SURFACE[cmp_tok.entry.glyph]
    lhs_toks = list(toks[:cmp_idx])
    neg_chain: list[str] = []
    while (
        lhs_toks
        and lhs_toks[-1].entry.glyph in _NEG_GLYPHS
        and lhs_toks[-1].raw != "非常"
    ):
        neg_chain.insert(0, lhs_toks[-1].entry.glyph)
        lhs_toks = lhs_toks[:-1]
    if not lhs_toks:
        return None
    lhs = _parse_compare_lhs(lhs_toks, registry=registry)
    rhs = _parse_compare_rhs(toks[cmp_idx + 1:], registry=registry)
    meta_cmp: tuple[tuple[str, Any], ...] = (("op", cmp_op), ("surface", cmp_tok.raw))
    rhs_md = meta_dict(rhs)
    if "value" in rhs_md:
        meta_cmp = meta_cmp + (("expected", rhs_md["value"]),)
    cmp_expr = SemExpr(
        kind=OperatorKind.COMPARE,
        label=f"{lhs.label}{cmp_op}{rhs.label}",
        args=(lhs, rhs),
        roles=(("lhs", lhs), ("rhs", rhs)),
        taint=_join_taint(lhs.taint, rhs.taint),
        meta=meta_cmp,
    )
    return _wrap_negs(neg_chain, cmp_expr) if neg_chain else cmp_expr


def _build_verb_node(
    verb_tok: _Tok,
    *,
    agent: SemExpr | None = None,
    target: SemExpr | None = None,
    recipient: SemExpr | None = None,
    means: SemExpr | None = None,
    direction: SemExpr | None = None,
    domain: SemExpr | None = None,
    restrict_only: bool = False,
    strong_force: bool = False,
    modal_tag: str | None = None,
    adverb_tag: str | None = None,
    aspect_tag: str | None = None,
    explicit_scope: str | None = None,
    registry: VerbRegistry | None = None,
) -> SemExpr:
    glyph = verb_tok.entry.glyph
    taint = _taint_for_entry(verb_tok.entry)
    for item in (agent, target, recipient, means, direction, domain):
        if item is not None:
            taint = _join_taint(taint, item.taint)

    scope = (
        explicit_scope
        or _infer_scope_from_expr(target)
        or _infer_scope_from_expr(means)
        or _infer_scope_from_expr(agent)
        or _infer_scope_from_expr(direction)
        or _SCOPE_FROM_GLYPH.get(glyph)
    )

    extra_meta: list[tuple[str, Any]] = [("verb", glyph)]
    if verb_tok.entry.senses and "sense_tag" in verb_tok.entry.senses[0]:
        extra_meta.append(("sense_tag", verb_tok.entry.senses[0]["sense_tag"]))
    if verb_tok.entry.senses and "school" in verb_tok.entry.senses[0]:
        extra_meta.append(("school", verb_tok.entry.senses[0]["school"]))
    if scope is not None:
        extra_meta.append(("scope", scope))
    if direction is not None:
        extra_meta.append(("direction", direction.label))
    if restrict_only:
        extra_meta.append(("restrict_only", True))
    if strong_force:
        extra_meta.append(("strong_force", True))
    if modal_tag is not None:
        extra_meta.append(("modal", modal_tag))
    if adverb_tag is not None:
        extra_meta.append(("adverb", adverb_tag))
    if aspect_tag is not None:
        extra_meta.append(("aspect", aspect_tag))

    # Delegate to verb_schemas when glyph is registered there
    schema = get_verb_schema(glyph, registry=registry)
    if schema is not None and not (verb_tok.entry.category == "CARRIER" and glyph == "止"):
        base = make_verb_expr(
            glyph,
            agent=agent,
            target=target,
            recipient=recipient,
            means=means,
            direction=direction,
            domain=domain,
            registry=registry,
            extra_meta=tuple(extra_meta),
        )
        if base.kind == OperatorKind.DO_INTERVENE and glyph in _VERB_EFFECT_KINDS:
            extra_meta.append(("effect_kind", _VERB_EFFECT_KINDS[glyph]))
        elif base.kind == OperatorKind.DO_INTERVENE:
            md = meta_dict(base)
            if "effect_kind" not in md and verb_tok.entry.senses:
                ek = verb_tok.entry.senses[0].get("effect_kind")
                if ek:
                    extra_meta.append(("effect_kind", ek))
        return replace(
            base,
            taint=_join_taint(base.taint, taint),
            meta=_merge_meta(base.meta, tuple(extra_meta)),
        )

    # Otherwise construct clean typed SemExpr from lexicon entry
    cat = verb_tok.entry.category
    if cat == "OBSERVE":
        kind = OperatorKind.OBSERVE
    elif cat == "DO_INTERVENE":
        kind = OperatorKind.DO_INTERVENE
        ek = _VERB_EFFECT_KINDS.get(glyph) or (
            verb_tok.entry.senses[0].get("effect_kind") if verb_tok.entry.senses else None
        )
        if ek:
            extra_meta.append(("effect_kind", ek))
    elif cat in ("PROPERTY", "PRED"):
        kind = OperatorKind.PRED
    else:
        kind = OperatorKind.VERB_ACTION

    # Special semantic case: `生` + `自盲` is an external-blinding intervention
    if glyph == "生" and target is not None and "自盲" in target.label:
        kind = OperatorKind.DO_INTERVENE
        extra_meta.append(("effect_kind", "blind_external"))
        if scope is None:
            extra_meta.append(("scope", "self"))

    roles: list[tuple[str, SemExpr]] = []
    args: list[SemExpr] = []
    if agent is not None:
        roles.append(("agent", agent))
        args.append(agent)
    if target is not None:
        roles.append(("target", target))
        args.append(target)
    if recipient is not None:
        roles.append(("recipient", recipient))
        args.append(recipient)
    if means is not None:
        roles.append(("means", means))
        args.append(means)
    if direction is not None:
        roles.append(("direction", direction))
        args.append(direction)
    if domain is not None:
        roles.append(("domain", domain))
        args.append(domain)

    return SemExpr(
        kind=kind,
        label=glyph,
        args=tuple(args),
        roles=tuple(roles),
        taint=taint,
        meta=tuple(extra_meta),
    )


def _parse_np(toks: list[_Tok], *, registry: VerbRegistry | None = None) -> SemExpr:
    """Parse a nominal / modifier / genitive / nominalized phrase."""
    if not toks:
        return SemExpr(OperatorKind.CARRIER, "空", taint=Taint.clean_s1())

    if len(toks) == 1:
        return _atom_from_tok(toks[0])

    # Preserve UNMAPPED_YET if any unknown Hanzi appears inside a short span
    if all(t.is_unmapped for t in toks):
        if len(toks) == 1:
            return _atom_from_tok(toks[0])
        parts = tuple(_atom_from_tok(t) for t in toks)
        return SemExpr(
            kind=OperatorKind.AND,
            label="".join(t.raw for t in toks),
            args=parts,
            taint=_join_many_taints(parts),
            meta=(("contains_unmapped", True),),
        )

    # `非/不/未/莫 + X` inside NP (supports arbitrary multi-layer negation, preserving `非常`)
    if toks[0].entry.glyph in _NEG_GLYPHS or toks[0].entry.glyph == "无":
        neg_glyph = toks[0].entry.glyph
        if toks[0].raw == "非常" or (neg_glyph == "非" and len(toks) >= 2 and toks[1].entry.glyph == "常"):
            rest_toks = toks[1:] if toks[0].raw == "非常" else toks[2:]
            target = _parse_np(rest_toks, registry=registry) if rest_toks else SemExpr(OperatorKind.CARRIER, "道", taint=Taint.clean_s1())
            pred = SemExpr(OperatorKind.PRED, "常", args=(target,), roles=(("target", target),), taint=target.taint)
            return SemExpr(
                kind=OperatorKind.NOT,
                label="非常",
                args=(pred,),
                taint=pred.taint,
                meta=(("neg_kind", "not_eternal"),),
            )
        inner = _parse_np(toks[1:], registry=registry)
        return SemExpr(
            kind=OperatorKind.NOT,
            label=neg_glyph,
            args=(inner,),
            roles=(("inner", inner),),
            taint=inner.taint,
        )

    if toks[0].raw == "非常":
        target = _parse_np(toks[1:], registry=registry)
        pred = SemExpr(OperatorKind.PRED, "常", args=(target,), roles=(("target", target),), taint=target.taint)
        return SemExpr(
            kind=OperatorKind.NOT,
            label="非常",
            args=(pred,),
            taint=pred.taint,
            meta=(("neg_kind", "not_eternal"),),
        )

    # `所 + VP` (codomain / patient nominalization)
    if toks[0].entry.glyph in ("所", "攸") and len(toks) >= 2:
        inner = _parse_clause_tokens(toks[1:], registry=registry)
        return SemExpr(
            kind=OperatorKind.REIFY,
            label="所" + inner.label,
            args=(inner,),
            roles=(("body", inner),),
            taint=inner.taint,
            meta=(("nominalizer", "所"), ("projection", "codomain")),
        )

    # `VP + 者` (agentive nominalization, when not clause-level topic marker)
    if toks[-1].entry.glyph == "者" and len(toks) >= 2:
        inner = _parse_clause_tokens(toks[:-1], registry=registry)
        return SemExpr(
            kind=OperatorKind.REIFY,
            label=inner.label + "者",
            args=(inner,),
            roles=(("body", inner),),
            taint=inner.taint,
            meta=(("nominalizer", "者"), ("projection", "agent")),
        )

    # Non-boolean comparisons (`其值高于二分之一`, `其流小于三`, `稳度过半`)
    cmp_expr = _try_parse_comparison(toks, registry=registry)
    if cmp_expr is not None:
        return cmp_expr

    # `A 之 B` (genitive / relational modification, split at rightmost `之`)
    for idx in range(len(toks) - 1, 0, -1):
        if toks[idx].entry.glyph == "之" and idx + 1 < len(toks):
            left = _parse_np(toks[:idx], registry=registry)
            right = _parse_np(toks[idx + 1:], registry=registry)
            taint = _join_taint(left.taint, right.taint)
            scope = _infer_scope_from_expr(right) or _infer_scope_from_expr(left)
            meta: tuple[tuple[str, Any], ...] = (("particle", "之"),)
            if scope is not None:
                meta = meta + (("scope", scope),)
            return SemExpr(
                kind=OperatorKind.REL,
                label=f"{left.label}之{right.label}",
                args=(left, right),
                roles=(("owner", left), ("head", right)),
                taint=taint,
                meta=meta,
            )

    # `其/吾 + X` (possessive pronoun + head)
    if toks[0].entry.glyph in _POSSESSIVE_PRONOUNS and len(toks) >= 2:
        owner = _atom_from_tok(toks[0])
        head = _parse_np(toks[1:], registry=registry)
        taint = _join_taint(owner.taint, head.taint)
        scope = _infer_scope_from_expr(head) or _infer_scope_from_expr(owner)
        meta = (("particle", toks[0].entry.glyph),)
        if scope is not None:
            meta = meta + (("scope", scope),)
        return SemExpr(
            kind=OperatorKind.REL,
            label=f"{owner.label}{head.label}",
            args=(owner, head),
            roles=(("owner", owner), ("head", head)),
            taint=taint,
            meta=meta,
        )

    # Modifier + Head (e.g. `旧 + 绩`, `白 + 马`, `新 + 信号`, or unmapped inside NP)
    if any(t.is_unmapped for t in toks):
        parts = tuple(_atom_from_tok(t) for t in toks)
        return SemExpr(
            kind=OperatorKind.PRODUCT,
            label="".join(t.raw for t in toks),
            args=parts,
            taint=_join_many_taints(parts),
            meta=(("contains_unmapped", True),),
        )

    mod = _atom_from_tok(toks[0])
    head = _parse_np(toks[1:], registry=registry)
    taint = _join_taint(mod.taint, head.taint)
    scope = _infer_scope_from_expr(head) or _infer_scope_from_expr(mod)
    meta = (("modifier", mod.label),)
    if scope is not None:
        meta = meta + (("scope", scope),)
    return SemExpr(
        kind=OperatorKind.RESTRICT,
        label=f"{mod.label}{head.label}",
        args=(head, mod),
        roles=(("head", head), ("modifier", mod)),
        taint=taint,
        meta=meta,
    )


def _is_verb_like(tok: _Tok, registry: VerbRegistry | None = None) -> bool:
    if tok.entry.category in (
        "VERB_ACTION",
        "OBSERVE",
        "DO_INTERVENE",
        "VERB_CAUS",
        "VERB_PUTATIVE",
        "VERB_COPULA",
        "VERB_SMUGGLE",
    ):
        return True
    if tok.entry.category == "CARRIER" and tok.entry.glyph == "止":
        return False
    return get_verb_schema(tok.entry.glyph, registry=registry) is not None


def _split_top_level_token(toks: list[_Tok], glyph_set: frozenset[str]) -> int | None:
    for idx, t in enumerate(toks):
        if idx > 0 and idx + 1 < len(toks) and t.entry.glyph in glyph_set:
            return idx
    return None


def _find_clause_conj_split(toks: list[_Tok]) -> int | None:
    """Find top-level `而`/`且`/`以及` split index, skipping directional `V 而 向外/向内`."""
    n = len(toks)
    for idx, t in enumerate(toks):
        if idx <= 0 or idx + 1 >= n:
            continue
        if t.entry.glyph not in ("而", "且", "以及"):
            continue
        if (
            t.entry.glyph == "而"
            and _is_direction_tok(toks[idx + 1])
            and (idx + 2 == n or toks[idx + 2].entry.glyph == "于")
        ):
            continue
        return idx
    return None


def _is_inferential_tui(
    toks: list[_Tok],
    tui_idx: int,
    *,
    context_school: str | None = None,
) -> bool:
    """Distinguish FW2 inferential `推` (`律推义`) from physical `推` (`推而向外`, `甲推乙`)."""
    if tui_idx + 1 >= len(toks):
        return False
    if context_school in ("entails", "fw2", "logic"):
        return True
    neg_start = tui_idx
    while neg_start > 0 and toks[neg_start - 1].entry.glyph in ("不", "非", "未"):
        neg_start -= 1
    subj_toks = toks[:neg_start]
    obj_toks = toks[tui_idx + 1:]
    if subj_toks and subj_toks[0].entry.glyph in ("从", "由"):
        return True
    if any(
        t.entry.stratum is Stratum.S3
        or t.entry.category in ("VALUATION", "ORIENTATION", "MODAL_DEONTIC")
        for t in obj_toks
    ):
        return True
    if any(t.entry.glyph == "律" for t in subj_toks):
        return True
    if any(t.entry.glyph in ("常@频", "曾", "既") for t in subj_toks) and any(
        t.entry.glyph in ("常@恒", "恒", "永") for t in obj_toks
    ):
        return True
    return False


def _attach_positional_shift(expr: SemExpr, entry: LexEntry, mode: PositionalShiftMode) -> SemExpr:
    """Attach ``PositionalShiftMode`` specialization metadata from ``canonical_lexicon``."""
    if mode is PositionalShiftMode.NONE:
        return expr
    specialized = specialize_positional_unfolding(entry, mode)
    spec = POSITIONAL_SHIFT_SPECS[mode]
    extra: list[tuple[str, Any]] = [
        ("positional_shift", mode.value),
        ("positional_shift_zh", spec.zh_name),
    ]
    if specialized.unfolding_mode is not None:
        extra.append(("unfolding_mode", specialized.unfolding_mode.value))
    return replace(expr, meta=_merge_meta(expr.meta, tuple(extra)))


def _try_reduplication_or_noun_unfold(toks: list[_Tok]) -> SemExpr | None:
    """Detect `名动` (AA noun unfold) or `叠词` (VV reduplication)."""
    if len(toks) == 2 and toks[0].entry.glyph == toks[1].entry.glyph:
        g = toks[0].entry.glyph
        cat = toks[0].entry.category
        if g == "生":
            base = SemExpr(
                kind=OperatorKind.VERB_ACTION,
                label="生",
                taint=Taint.s3("shengsheng"),
                meta=(("verb", "生"), ("school", "shengsheng")),
            )
            redup = make_redup(base, "gfp")
            return replace(redup, meta=_merge_meta(redup.meta, (("redup_sense", "open_future"),)))
        if g in ("步", "层", "环", "代"):
            redup = make_redup(_atom_from_tok(toks[0]), "forall")
            return replace(redup, meta=_merge_meta(redup.meta, (("redup_sense", "stepwise"),)))
        if g in ("久", "常", "永", "缓", "渐"):
            redup = make_redup(_atom_from_tok(toks[0]), "gfp")
            return replace(redup, meta=_merge_meta(redup.meta, (("redup_sense", "sustained"),)))
        if g in ROLE_NOUNS or cat in ("NOUN", "CARRIER") or PositionalShiftMode.MING_DONG in toks[0].entry.supported_shifts:
            noun_expr = _atom_from_tok(toks[0])
            unfold = make_noun_unfold(noun_expr, noun_expr)
            return _attach_positional_shift(unfold, toks[0].entry, PositionalShiftMode.MING_DONG)
        # Gradable social putative redup like `贤贤`, `亲亲`
        if g in ("贤", "亲", "老", "幼", "尊"):
            adj_expr = _atom_from_tok(toks[0])
            put = make_putative(
                SemExpr(OperatorKind.CARRIER, "人", taint=Taint.clean_s1()),
                adj_expr,
                adj_expr,
                verb=g,
            )
            return _attach_positional_shift(put, toks[0].entry, PositionalShiftMode.YI_DONG)
        return make_redup(_atom_from_tok(toks[0]), "gfp")

    # Negated `名动` like `君不君`, `臣不臣`, `父不父`, `子不子`
    if (
        len(toks) == 3
        and toks[1].entry.glyph == "不"
        and toks[0].entry.glyph == toks[2].entry.glyph
        and (toks[0].entry.glyph in ROLE_NOUNS or toks[0].entry.category in ("NOUN", "CARRIER"))
    ):
        noun_expr = _atom_from_tok(toks[0])
        unfold = _attach_positional_shift(
            make_noun_unfold(noun_expr, noun_expr),
            toks[0].entry,
            PositionalShiftMode.MING_DONG,
        )
        return SemExpr(
            kind=OperatorKind.NOT,
            label="不",
            args=(unfold,),
            roles=(("inner", unfold),),
            taint=unfold.taint,
        )

    return None


def _collect_leading_neg_span(toks: list[_Tok], end_idx: int) -> tuple[int, list[str]]:
    """Collect consecutive negation tokens immediately before ``end_idx``."""
    start = end_idx
    while start > 0 and toks[start - 1].entry.glyph in _NEG_GLYPHS and toks[start - 1].raw != "非常":
        start -= 1
    return start, [t.entry.glyph for t in toks[start:end_idx]]


def _parse_clause_tokens(
    toks: list[_Tok],
    *,
    registry: VerbRegistry | None = None,
    context_school: str | None = None,
) -> SemExpr:
    """Compositional parser for a single clause (no commas)."""
    if not toks:
        return SemExpr(OperatorKind.CARRIER, "空", taint=Taint.clean_s1())

    # 1. Strip trailing sentence-final particle `也`/`矣`/`焉` if isolated
    trailing_particle: str | None = None
    if len(toks) > 1 and toks[-1].entry.category == "PARTICLE_END":
        trailing_particle = toks[-1].entry.glyph
        toks = toks[:-1]

    if not toks:
        return SemExpr(OperatorKind.CARRIER, trailing_particle or "空", taint=Taint.clean_s1())

    # 2. Single-clause `X 者 Y` equational definition when trailing `也`/`矣` was present
    if trailing_particle in ("也", "矣"):
        zhe_idx = _split_top_level_token(toks, frozenset({"者"}))
        if zhe_idx is not None:
            lhs_toks = toks[:zhe_idx]
            if len(lhs_toks) == 1 and not lhs_toks[0].is_unmapped:
                lhs = SemExpr(
                    kind=OperatorKind.CARRIER,
                    label=lhs_toks[0].entry.glyph,
                    taint=_taint_for_entry(lhs_toks[0].entry),
                )
            else:
                lhs = _parse_clause_tokens(lhs_toks, registry=registry, context_school=context_school)
            rhs_toks = toks[zhe_idx + 1:]
            if rhs_toks and rhs_toks[0].entry.glyph == "非" and len(rhs_toks) > 1:
                rhs = _parse_clause_tokens(rhs_toks[1:], registry=registry, context_school=context_school)
                return SemExpr(
                    kind=OperatorKind.NOT,
                    label="非",
                    args=(SemExpr(OperatorKind.DEF_EQ, "者也", args=(lhs, rhs), taint=_join_taint(lhs.taint, rhs.taint)),),
                    taint=_join_taint(lhs.taint, rhs.taint),
                )
            rhs = _parse_clause_tokens(rhs_toks, registry=registry, context_school=context_school)
            return SemExpr(
                kind=OperatorKind.DEF_EQ,
                label="者也",
                args=(lhs, rhs),
                taint=_join_taint(lhs.taint, rhs.taint),
                meta=(("particle_end", trailing_particle),),
            )

    # 3. Single-clause `当且仅当` / `当@iff` (IFF)
    iff_idx = _split_top_level_token(toks, frozenset({"当且仅当", "当@即", "当@iff"}))
    if iff_idx is not None:
        lhs = _parse_clause_tokens(toks[:iff_idx], registry=registry, context_school=context_school)
        rhs = _parse_clause_tokens(toks[iff_idx + 1:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.IFF,
            label="当且仅当",
            args=(lhs, rhs),
            taint=_join_taint(lhs.taint, rhs.taint),
        )

    # 4. Single-clause `非若 X 则 Y` (meta-denial of conditional)
    if toks[0].entry.glyph == "非" and len(toks) >= 4 and toks[1].entry.glyph == "若":
        then_idx = _split_top_level_token(toks[2:], frozenset({"则", "即"}))
        if then_idx is not None:
            ante = _parse_clause_tokens(toks[2:2 + then_idx], registry=registry, context_school=context_school)
            cons = _parse_clause_tokens(toks[2 + then_idx + 1:], registry=registry, context_school=context_school)
            imp = SemExpr(
                kind=OperatorKind.IMPLIES,
                label="若则",
                args=(ante, cons),
                taint=_join_taint(ante.taint, cons.taint),
            )
            return SemExpr(
                kind=OperatorKind.NOT,
                label="非",
                args=(imp,),
                taint=imp.taint,
                meta=(("fw2_meta_denial", True),),
            )

    # 4b. Single-clause `非 A 即 B` ("either A or B" disjunction, distinct from `X 即 Y`)
    if toks[0].entry.glyph == "非" and toks[0].raw != "非常":
        ji_idx = _split_top_level_token(toks[1:], frozenset({"即"}))
        if ji_idx is not None:
            lhs = _parse_clause_tokens(toks[1:1 + ji_idx], registry=registry, context_school=context_school)
            rhs = _parse_clause_tokens(toks[1 + ji_idx + 1:], registry=registry, context_school=context_school)
            return SemExpr(
                kind=OperatorKind.OR,
                label="非…即…",
                args=(lhs, rhs),
                taint=_join_taint(lhs.taint, rhs.taint),
                meta=(("connective", "非即"),),
            )

    # 5a. Single-clause `否则` (`CLASSICAL_REDUCTIONS_WALL3`: `否则 → 不·然·则`)
    fouze_idx = _split_top_level_token(toks, frozenset({"否则"}))
    if fouze_idx is not None:
        lhs_expr = _parse_clause_tokens(toks[:fouze_idx], registry=registry, context_school=context_school)
        rhs_expr = _parse_clause_tokens(toks[fouze_idx + 1:], registry=registry, context_school=context_school)
        if lhs_expr.kind is OperatorKind.IMPLIES and len(lhs_expr.args) >= 2:
            p_expr = lhs_expr.args[0]
            not_p = SemExpr(
                kind=OperatorKind.NOT,
                label="不然",
                args=(p_expr,),
                roles=(("inner", p_expr),),
                taint=p_expr.taint,
                meta=(("wall3_reduction", "不·然"),),
            )
            else_imp = SemExpr(
                kind=OperatorKind.IMPLIES,
                label="否则",
                args=(not_p, rhs_expr),
                roles=(("antecedent", not_p), ("consequent", rhs_expr)),
                taint=_join_taint(not_p.taint, rhs_expr.taint),
                meta=(("connective", "否则"), ("wall3_reduction", "不·然·则")),
            )
            return SemExpr(
                kind=OperatorKind.AND,
                label="若则否则",
                args=(lhs_expr, else_imp),
                taint=_join_taint(lhs_expr.taint, else_imp.taint),
                meta=(("connective", "否则"), ("wall3_reduction", "不·然·则")),
            )
        not_p = SemExpr(
            kind=OperatorKind.NOT,
            label="不然",
            args=(lhs_expr,),
            roles=(("inner", lhs_expr),),
            taint=lhs_expr.taint,
            meta=(("wall3_reduction", "不·然"),),
        )
        return SemExpr(
            kind=OperatorKind.IMPLIES,
            label="否则",
            args=(not_p, rhs_expr),
            roles=(("antecedent", not_p), ("consequent", rhs_expr)),
            taint=_join_taint(not_p.taint, rhs_expr.taint),
            meta=(("connective", "否则"), ("wall3_reduction", "不·然·则")),
        )

    # 5. Single-clause `若 X 则 Y` / `X 则 Y` / `X 即 Y` / `无 X 即 Y`
    has_ruo = toks[0].entry.glyph == "若" and toks[0].entry.category == "PARTICLE_COND"
    cond_toks = toks[1:] if has_ruo else toks
    cond_idx = _split_top_level_token(cond_toks, frozenset({"则", "即"}))
    if cond_idx is not None:
        ante = _parse_clause_tokens(cond_toks[:cond_idx], registry=registry, context_school=context_school)
        cons_toks = cond_toks[cond_idx + 1:]
        modal_nec = False
        if cons_toks and cons_toks[0].entry.glyph == "必" and len(cons_toks) > 1:
            modal_nec = True
            cons_toks = cons_toks[1:]
        cons = _parse_clause_tokens(cons_toks, registry=registry, context_school=context_school)
        conn = cond_toks[cond_idx].entry.glyph
        kind = OperatorKind.IFF if conn == "当@即" else OperatorKind.IMPLIES
        meta_imp: tuple[tuple[str, Any], ...] = (("connective", conn),)
        if modal_nec:
            meta_imp = meta_imp + (("modal", "必"),)
        return SemExpr(
            kind=kind,
            label="若则" if has_ruo else conn,
            args=(ante, cons),
            taint=_join_taint(ante.taint, cons.taint),
            meta=meta_imp,
        )

    # 6. Single-clause `X 不如 Y`
    comp_idx = _split_top_level_token(toks, frozenset({"不如"}))
    if comp_idx is not None:
        lhs = _parse_clause_tokens(toks[:comp_idx], registry=registry, context_school=context_school)
        rhs = _parse_clause_tokens(toks[comp_idx + 1:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.COMPARE,
            label="不如",
            args=(rhs, lhs),
            roles=(("preferred", rhs), ("compared", lhs)),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("op", ">"), ("surface", "不如")),
        )

    # 7. Single-clause `愈 A 愈 B` / `越 A 越 B`
    esc_positions = [idx for idx, t in enumerate(toks) if t.entry.glyph in ("愈", "越")]
    if len(esc_positions) >= 2:
        p1, p2 = esc_positions[0], esc_positions[1]
        if p1 + 1 < p2 and p2 + 1 < len(toks):
            a_expr = _parse_clause_tokens(toks[p1 + 1:p2], registry=registry, context_school=context_school)
            b_expr = _parse_clause_tokens(toks[p2 + 1:], registry=registry, context_school=context_school)
            taint = _join_taint(a_expr.taint, b_expr.taint)
            if p1 > 0:
                subj = _parse_np(toks[:p1], registry=registry)
                taint = _join_taint(subj.taint, taint)
            return SemExpr(
                kind=OperatorKind.FIXPOINT,
                label="愈…愈…",
                args=(a_expr, b_expr),
                taint=taint,
                meta=(("escalation", True), ("frame", "愈A愈B")),
            )

    # 8. Single-clause `或` / `抑或` / `或…或…` / `而` / `且` coordination (skipping `V 而 向外/向内`)
    disj_toks = toks[1:] if (len(toks) >= 3 and toks[0].entry.glyph == "或" and any(t.entry.glyph in ("或", "抑或") for t in toks[1:])) else toks
    or_idx = _split_top_level_token(disj_toks, frozenset({"或", "抑或"}))
    if or_idx is not None:
        conn_or = disj_toks[or_idx].entry.glyph
        lhs = _parse_clause_tokens(disj_toks[:or_idx], registry=registry, context_school=context_school)
        rhs = _parse_clause_tokens(disj_toks[or_idx + 1:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.OR,
            label=conn_or,
            args=(lhs, rhs),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("connective", conn_or),),
        )

    conj_idx = _find_clause_conj_split(toks)
    if conj_idx is not None:
        lhs = _parse_clause_tokens(toks[:conj_idx], registry=registry, context_school=context_school)
        rhs = _parse_clause_tokens(toks[conj_idx + 1:], registry=registry, context_school=context_school)
        conn_g = toks[conj_idx].entry.glyph
        return SemExpr(
            kind=OperatorKind.AND,
            label=conn_g,
            args=(lhs, rhs),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("connective", conn_g),),
        )

    # 9. `名动` & `叠词` checks
    redup_res = _try_reduplication_or_noun_unfold(toks)
    if redup_res is not None:
        return redup_res

    # Prefix `VV` reduplication before VP (e.g. `生生不息`, `步步守底`)
    if len(toks) >= 3 and toks[0].entry.glyph == toks[1].entry.glyph:
        head_redup = _try_reduplication_or_noun_unfold(toks[:2])
        if head_redup is not None:
            tail = _parse_clause_tokens(toks[2:], registry=registry, context_school=context_school)
            return SemExpr(
                kind=OperatorKind.AND,
                label=f"{head_redup.label}·{tail.label}",
                args=(head_redup, tail),
                taint=_join_taint(head_redup.taint, tail.taint),
                meta=(("prefix_redup", True),),
            )

    # 10. `推` inferential smuggling / meta-denial (`律推义`, `律不推义`, `从律推愿`, `常@频推恒`)
    tui_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph == "推"), None)
    if tui_idx is not None and _is_inferential_tui(toks, tui_idx, context_school=context_school):
        neg_start, neg_chain_tui = _collect_leading_neg_span(toks, tui_idx)
        subj_toks = toks[:neg_start]
        if subj_toks and subj_toks[0].entry.glyph in ("从", "由"):
            subj_toks = subj_toks[1:]
        subj_expr = _parse_np(subj_toks, registry=registry) if subj_toks else SemExpr(OperatorKind.CARRIER, "律", taint=Taint.clean_s1())
        obj_expr = _parse_np(toks[tui_idx + 1:], registry=registry)
        imp = SemExpr(
            kind=OperatorKind.IMPLIES,
            label="推",
            args=(subj_expr, obj_expr),
            roles=(("antecedent", subj_expr), ("consequent", obj_expr)),
            taint=_join_taint(subj_expr.taint, obj_expr.taint),
            meta=(("verb", "推"),),
        )
        if neg_chain_tui:
            if len(neg_chain_tui) == 1:
                return SemExpr(
                    kind=OperatorKind.NOT,
                    label="不推",
                    args=(imp,),
                    roles=(("inner", imp),),
                    taint=imp.taint,
                    meta=(("fw2_meta_denial", True),),
                )
            wrapped = _wrap_negs(neg_chain_tui, imp)
            return replace(wrapped, meta=_merge_meta(wrapped.meta, (("fw2_meta_denial", True),)))
        return imp

    # 11. Deontic FW2 modals (`勿`, `应`, `宜`, `欲`, `敢`, `当@应`, `常@纲`) & temporal `当@今` / F5 aspects
    if toks[0].entry.category == "MODAL_DEONTIC":
        m_tok = toks[0]
        body = _parse_clause_tokens(toks[1:], registry=registry, context_school=context_school) if len(toks) > 1 else SemExpr(OperatorKind.CARRIER, "行", taint=Taint.clean_s1())
        if m_tok.entry.glyph == "勿":
            body = SemExpr(OperatorKind.NOT, "勿", args=(body,), taint=body.taint)
        f5_m = F5_TEMPORAL_LEXICON.get(m_tok.raw) or F5_TEMPORAL_LEXICON.get(m_tok.entry.glyph)
        extra_m: tuple[tuple[str, Any], ...] = (("deontic", m_tok.entry.glyph),)
        if f5_m is not None:
            extra_m = extra_m + (("time_atom", f5_m["time_atom"]), ("f5_role", f5_m["role"]))
        return SemExpr(
            kind=OperatorKind.FW2_OFFER,
            label=m_tok.entry.glyph,
            args=(body,),
            taint=_join_taint(Taint.s3(f"fw2:{m_tok.entry.glyph}"), body.taint),
            meta=extra_m,
        )

    # Pre-verbal `当@应` / `常@纲` after subject (e.g. `律当@应守之`, `律常@纲守之`)
    dang_deontic_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph in ("当@应", "当@deontic", "常@纲", "常@gang")), None)
    if dang_deontic_idx is not None and dang_deontic_idx > 0 and dang_deontic_idx + 1 < len(toks):
        subj_expr = _parse_np(toks[:dang_deontic_idx], registry=registry)
        body_expr = _parse_clause_tokens(toks[dang_deontic_idx + 1:], registry=registry, context_school=context_school)
        lbl_d = toks[dang_deontic_idx].entry.glyph
        offer = SemExpr(
            kind=OperatorKind.FW2_OFFER,
            label=lbl_d,
            args=(body_expr,),
            taint=_join_taint(Taint.s3(f"fw2:{lbl_d}"), body_expr.taint),
            meta=(("deontic", lbl_d),),
        )
        return SemExpr(
            kind=OperatorKind.IMPLIES,
            label="推",
            args=(subj_expr, offer),
            taint=_join_taint(subj_expr.taint, offer.taint),
            meta=(("connective", lbl_d),),
        )

    # Pre-verbal `当@今` temporal anchor (e.g. `律当@今守之` or `当@今守之`)
    dang_now_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph in ("当@今", "当@now")), None)
    if dang_now_idx is not None:
        cleaned = toks[:dang_now_idx] + toks[dang_now_idx + 1:]
        inner_now = _parse_clause_tokens(cleaned, registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.RESTRICT,
            label=f"今·{inner_now.label}",
            args=(inner_now, SemExpr(OperatorKind.CARRIER, "今", taint=Taint.clean_s1())),
            roles=(("body", inner_now), ("time", SemExpr(OperatorKind.CARRIER, "今", taint=Taint.clean_s1()))),
            taint=inner_now.taint,
            meta=(("temporal", "now"), ("time_atom", "jin"), ("f5_role", "present_pt_anchor")),
        )

    # Leading F5 temporal aspect (`常@频稳`, `常@恒稳`, `曾稳`, `既稳`, `已稳`, `仍稳`, `永稳`, `恒稳`, `将流`, ...)
    if len(toks) >= 2 and _is_f5_temporal_prefix_tok(toks[0], toks[1]):
        inner_t = _parse_clause_tokens(toks[1:], registry=registry, context_school=context_school)
        return _wrap_f5_temporal(toks[0], inner_t)

    # 12. Leading existential / copular negation (`无 X`, `非 X`) & infix `Subj 非 Pred` (`实非真`, `彼非不稳`)
    if toks[0].entry.glyph in ("无", "靡", "罔", "蔑") and len(toks) >= 2:
        inner = _parse_clause_tokens(toks[1:], registry=registry, context_school=context_school)
        exists_expr = SemExpr(
            OperatorKind.QUANT,
            "exists",
            args=(inner,),
            taint=inner.taint,
            meta=(("quantifier", "exists"),),
        )
        return SemExpr(
            kind=OperatorKind.NOT,
            label=toks[0].entry.glyph,
            args=(exists_expr,),
            taint=inner.taint,
            meta=(("neg_kind", "existential"),),
        )

    if (
        len(toks) >= 2
        and toks[0].entry.glyph in _NEG_GLYPHS
        and toks[0].raw != "非常"
        and toks[1].entry.glyph in _NEG_GLYPHS
        and toks[1].raw != "非常"
    ):
        inner = _parse_clause_tokens(toks[1:], registry=registry, context_school=context_school)
        return _wrap_negs([toks[0].entry.glyph], inner)

    if toks[0].entry.glyph in ("非", "匪") and toks[0].raw != "非常" and len(toks) >= 2:
        inner = _parse_clause_tokens(toks[1:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.NOT,
            label="非",
            args=(inner,),
            roles=(("inner", inner),),
            taint=inner.taint,
        )

    if len(toks) >= 3:
        fei_idx = next(
            (
                j
                for j in range(1, len(toks) - 1)
                if toks[j].entry.glyph in ("非", "匪") and toks[j].raw != "非常"
            ),
            None,
        )
        if (
            fei_idx is not None
            and not any(_is_verb_like(t, registry=registry) for t in toks[:fei_idx])
            and not any(t.entry.glyph in _NEG_GLYPHS for t in toks[:fei_idx])
        ):
            # Skip `infix 非` when the remainder leads to a putative/causative/modal verb
            # (e.g. `彼非不以为不真`, `彼非使民...`, `彼非可...`) so steps 13-15 handle exact nesting.
            after_negs_idx = fei_idx + 1
            while after_negs_idx < len(toks) and toks[after_negs_idx].entry.glyph in _NEG_GLYPHS and toks[after_negs_idx].raw != "非常":
                after_negs_idx += 1
            leads_to_complex_verb = after_negs_idx < len(toks) and (
                toks[after_negs_idx].entry.glyph in ("以为", "以", "可")
                or toks[after_negs_idx].entry.category == "VERB_CAUS"
            )
            if not leads_to_complex_verb:
                subj_expr = _parse_np(toks[:fei_idx], registry=registry)
                neg_run: list[str] = [toks[fei_idx].entry.glyph]
                p_start = fei_idx + 1
                while p_start < len(toks) - 1 and toks[p_start].entry.glyph in _NEG_GLYPHS and toks[p_start].raw != "非常":
                    neg_run.append(toks[p_start].entry.glyph)
                    p_start += 1
                pred_toks = toks[p_start:]
                if len(pred_toks) == 1 and pred_toks[0].entry.category in ("PROPERTY", "PRED"):
                    pred_expr = SemExpr(
                        kind=OperatorKind.PRED,
                        label=pred_toks[0].entry.glyph,
                        args=(subj_expr,),
                        roles=(("target", subj_expr),),
                        taint=subj_expr.taint,
                    )
                else:
                    rhs_expr = _parse_clause_tokens(pred_toks, registry=registry, context_school=context_school)
                    if rhs_expr.kind is OperatorKind.PRED and not rhs_expr.args:
                        pred_expr = SemExpr(
                            kind=OperatorKind.PRED,
                            label=rhs_expr.label,
                            args=(subj_expr,),
                            roles=(("target", subj_expr),),
                            taint=_join_taint(subj_expr.taint, rhs_expr.taint),
                        )
                    else:
                        pred_expr = SemExpr(
                            kind=OperatorKind.DEF_EQ,
                            label="是",
                            args=(subj_expr, rhs_expr),
                            taint=_join_taint(subj_expr.taint, rhs_expr.taint),
                        )
                return _wrap_negs(neg_run, pred_expr)

    # 13. `N 可 N` / `N 可 V` (expressibility modal, e.g. `道可道`, `名可名`, `亦可撤`)
    ke_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph == "可"), None)
    if ke_idx is not None and ke_idx + 1 < len(toks):
        neg_start_k, neg_chain_k = _collect_leading_neg_span(toks, ke_idx)
        subj_toks = toks[:neg_start_k]
        adverb_tag: str | None = None
        if subj_toks and subj_toks[0].entry.glyph in ("亦", "仍", "乃", "皆"):
            adverb_tag = subj_toks[0].entry.glyph
            subj_toks = subj_toks[1:]
        subj_expr = _parse_np(subj_toks, registry=registry) if subj_toks else None
        act_tok = toks[ke_idx + 1]
        obj_toks = toks[ke_idx + 2:]
        obj_expr = _parse_np(obj_toks, registry=registry) if obj_toks else subj_expr
        act_expr = _build_verb_node(
            act_tok,
            agent=None,
            target=obj_expr,
            modal_tag="可",
            registry=registry,
        )
        if adverb_tag is not None:
            act_expr = replace(act_expr, meta=_merge_meta(act_expr.meta, (("adverb", adverb_tag),)))
        # If `道可道`, mark `UNFOLD` expressibility on `道`
        if subj_expr is not None and act_tok.entry.glyph == subj_expr.label:
            act_expr = SemExpr(
                kind=OperatorKind.UNFOLD,
                label=f"可{act_tok.entry.glyph}",
                args=(subj_expr, act_expr),
                roles=(("carrier", subj_expr), ("action", act_expr)),
                taint=_join_taint(subj_expr.taint, act_expr.taint),
                meta=(("modal", "可"), ("verb", act_tok.entry.glyph), ("expressibility", True)),
            )
        if neg_chain_k:
            if len(neg_chain_k) == 1 and neg_chain_k[0] == "不":
                return SemExpr(OperatorKind.NOT, "不可", args=(act_expr,), roles=(("inner", act_expr),), taint=act_expr.taint)
            return _wrap_negs(neg_chain_k, act_expr)
        return act_expr

    # 14. `使动` (Explicit `使/令`: `[Agent?] 使/令 Target Effect`)
    # Placed before `意动` (`以为` / `以…为…`) so `使彼以为真` compiles to `DO_INTERVENE(..., effect=PERSPECTIVE(...))`.
    caus_idx = next((idx for idx, t in enumerate(toks) if t.entry.category == "VERB_CAUS"), None)
    if caus_idx is not None and caus_idx + 1 < len(toks):
        neg_start_c, neg_chain_c = _collect_leading_neg_span(toks, caus_idx)
        agent_toks = toks[:neg_start_c]
        agent_expr = _parse_np(agent_toks, registry=registry) if agent_toks else SemExpr(OperatorKind.CARRIER, "主体", taint=Taint.clean_s1())
        rest = toks[caus_idx + 1:]
        # Split target vs effect at first verb-like token after target
        split_at = None
        for j in range(1, len(rest)):
            if _is_verb_like(rest[j], registry=registry) or rest[j].entry.category in (
                "PROPERTY",
                "PRED",
                "QUOTIENT",
                "NEG",
            ):
                split_at = j
                break
        if split_at is not None:
            target_expr = _parse_np(rest[:split_at], registry=registry)
            if rest[split_at].entry.glyph == "以为" and split_at + 1 < len(rest):
                view_expr = _parse_np(rest[split_at + 1:], registry=registry)
                effect_expr = _attach_positional_shift(
                    make_putative(
                        target_expr,
                        SemExpr(OperatorKind.CARRIER, "此", taint=Taint.clean_s1()),
                        view_expr,
                        verb="以为",
                    ),
                    rest[split_at].entry,
                    PositionalShiftMode.YI_DONG,
                )
            elif (
                rest[split_at].entry.glyph in ("不", "非", "未", "莫")
                and split_at + 2 < len(rest)
                and rest[split_at + 1].entry.glyph == "以为"
            ):
                view_expr = _parse_np(rest[split_at + 2:], registry=registry)
                inner_put = _attach_positional_shift(
                    make_putative(
                        target_expr,
                        SemExpr(OperatorKind.CARRIER, "此", taint=Taint.clean_s1()),
                        view_expr,
                        verb="以为",
                    ),
                    rest[split_at + 1].entry,
                    PositionalShiftMode.YI_DONG,
                )
                effect_expr = SemExpr(
                    OperatorKind.NOT,
                    rest[split_at].entry.glyph,
                    args=(inner_put,),
                    roles=(("inner", inner_put),),
                    taint=inner_put.taint,
                )
            else:
                effect_expr = _parse_clause_tokens(rest[split_at:], registry=registry, context_school=context_school)
        else:
            target_expr = _parse_np(rest, registry=registry)
            effect_expr = SemExpr(OperatorKind.VERB_ACTION, "动", taint=Taint.clean_s1())
        caus_expr = _attach_positional_shift(
            make_causative(agent_expr, target_expr, effect_expr, verb=toks[caus_idx].entry.glyph),
            toks[caus_idx].entry,
            PositionalShiftMode.SHI_DONG,
        )
        if neg_chain_c:
            return _wrap_negs(neg_chain_c, caus_expr)
        return caus_expr

    # 15. `意动` (Putative: `以 A 为 B`, `以为 B`, `老吾老`, `小天下`)
    # 15a: `[Agent?] [不/非/未/莫]* 以 A 为 B`
    yi_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph == "以"), None)
    wei_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph == "为"), None)
    if yi_idx is not None and wei_idx is not None and yi_idx + 1 < wei_idx and wei_idx + 1 < len(toks):
        neg_start_a, neg_chain_a = _collect_leading_neg_span(toks, yi_idx)
        agent_toks_a = toks[:neg_start_a]
        agent_expr = _parse_np(agent_toks_a, registry=registry) if agent_toks_a else SemExpr(OperatorKind.CARRIER, "主体", taint=Taint.clean_s1())
        target_expr = _parse_np(toks[yi_idx + 1:wei_idx], registry=registry)
        view_expr = _parse_np(toks[wei_idx + 1:], registry=registry)
        put_expr_a = _attach_positional_shift(
            make_putative(agent_expr, target_expr, view_expr, verb="以为"),
            toks[yi_idx].entry,
            PositionalShiftMode.YI_DONG,
        )
        if neg_chain_a:
            return _wrap_negs(neg_chain_a, put_expr_a)
        return put_expr_a

    # 15a-bis: Equational / definitional copula `LHS 为 RHS` (e.g. `止戈为武`, `蛙为鹑`; strip leading `仍`/`亦`/`已` aspect marker)
    if wei_idx is not None and yi_idx is None and 0 < wei_idx < len(toks) - 1:
        lhs_toks_w = toks[:wei_idx]
        stripped_aspect_w: str | None = None
        if lhs_toks_w and lhs_toks_w[0].entry.glyph in ("仍", "亦", "已", "渐"):
            aspect_w = lhs_toks_w[0].entry.glyph
            stripped_aspect_w = aspect_w
            lhs_toks_w = lhs_toks_w[1:]
            if not lhs_toks_w:
                rhs_only = _parse_clause_tokens(toks[wei_idx + 1:], registry=registry, context_school=context_school)
                extra_w: list[tuple[str, Any]] = [("aspect", aspect_w)]
                rhs_taint_w = rhs_only.taint
                f5_w = F5_TEMPORAL_LEXICON.get(aspect_w)
                if f5_w is not None:
                    extra_w.extend([
                        ("time_atom", f5_w["time_atom"]),
                        ("f5_role", f5_w["role"]),
                        ("f5_stratum", f5_w["stratum"]),
                    ])
                    if f5_w["stratum"] == "S2":
                        rhs_taint_w = _join_taint(rhs_taint_w, Taint.s2())
                return replace(
                    rhs_only,
                    taint=rhs_taint_w,
                    meta=_merge_meta(rhs_only.meta, tuple(extra_w)),
                )
        lhs_expr = _parse_clause_tokens(lhs_toks_w, registry=registry, context_school=context_school)
        rhs_expr = _parse_clause_tokens(toks[wei_idx + 1:], registry=registry, context_school=context_school)
        def_taint = _join_taint(lhs_expr.taint, rhs_expr.taint)
        def_meta: tuple[tuple[str, Any], ...] = (("copula", "为"),)
        if stripped_aspect_w is not None:
            def_meta = def_meta + (("aspect", stripped_aspect_w),)
            f5_w2 = F5_TEMPORAL_LEXICON.get(stripped_aspect_w)
            if f5_w2 is not None and f5_w2["stratum"] == "S2":
                def_taint = _join_taint(def_taint, Taint.s2())
                def_meta = def_meta + (("f5_role", f5_w2["role"]), ("f5_stratum", "S2"))
        return SemExpr(
            kind=OperatorKind.DEF_EQ,
            label="为",
            args=(lhs_expr, rhs_expr),
            taint=def_taint,
            meta=def_meta,
        )

    # 15b: `[Agent?] [不/非/未/莫]* 以为 B`
    yiwei_idx = next((idx for idx, t in enumerate(toks) if t.entry.glyph == "以为"), None)
    if yiwei_idx is not None and yiwei_idx + 1 < len(toks):
        neg_start_b, neg_chain_b = _collect_leading_neg_span(toks, yiwei_idx)
        agent_toks_b = toks[:neg_start_b]
        agent_expr = _parse_np(agent_toks_b, registry=registry) if agent_toks_b else SemExpr(OperatorKind.CARRIER, "主体", taint=Taint.clean_s1())
        view_expr = _parse_np(toks[yiwei_idx + 1:], registry=registry)
        put_expr_b = _attach_positional_shift(
            make_putative(agent_expr, SemExpr(OperatorKind.CARRIER, "此", taint=Taint.clean_s1()), view_expr, verb="以为"),
            toks[yiwei_idx].entry,
            PositionalShiftMode.YI_DONG,
        )
        if neg_chain_b:
            return _wrap_negs(neg_chain_b, put_expr_b)
        return put_expr_b

    # 15c: `Adj + Possessive + Noun` or `Adj + Carrier` (e.g. `老吾老`, `幼吾幼`, `小天下`, `重其本`)
    if (
        len(toks) >= 2
        and (
            toks[0].entry.glyph in GRADABLE_PUTATIVE_ADJS
            or PositionalShiftMode.YI_DONG in toks[0].entry.supported_shifts
        )
        and (
            toks[1].entry.glyph in (_POSSESSIVE_PRONOUNS | {"天下", "人", "民", "物", "道", "界"})
            or (len(toks) >= 3 and toks[1].entry.glyph in (_POSSESSIVE_PRONOUNS | {"之"}))
        )
    ):
        adj_tok = toks[0]
        if toks[1].entry.glyph in _POSSESSIVE_PRONOUNS and len(toks) >= 3:
            agent_expr = _atom_from_tok(toks[1])
            target_expr = _parse_np(toks[1:], registry=registry)
        else:
            agent_expr = SemExpr(OperatorKind.CARRIER, "主体", taint=Taint.clean_s1())
            target_expr = _parse_np(toks[1:], registry=registry)
        view_expr = _atom_from_tok(adj_tok)
        return _attach_positional_shift(
            make_putative(agent_expr, target_expr, view_expr, verb=adj_tok.entry.glyph),
            adj_tok.entry,
            PositionalShiftMode.YI_DONG,
        )

    # 15d: Transitive `名动` (`名之`, `君之`, `道之`)
    if (
        len(toks) == 2
        and PositionalShiftMode.MING_DONG in toks[0].entry.supported_shifts
        and not _is_verb_like(toks[0], registry=registry)
        and toks[1].entry.glyph == "之"
    ):
        role_expr = _atom_from_tok(toks[0])
        obj_expr = _atom_from_tok(toks[1])
        return _attach_positional_shift(
            make_noun_unfold(role_expr, obj_expr),
            toks[0].entry,
            PositionalShiftMode.MING_DONG,
        )

    # 16. Prefix modifiers & Adjuncts: `[Subj?] [仅/唯] [强] [复/渐/仍] [不/非/未/莫]* [向外/向内] [以 M] [自] V [O] [而 向外/向内] [于 L]`
    idx = 0
    n = len(toks)
    restrict_only = False
    strong_force = False
    neg_chain: list[str] = []
    modal_tag: str | None = None
    adverb_tag = None
    aspect_tag: str | None = None
    direction_expr: SemExpr | None = None

    # Optional pre-verbal subject before modifiers or before a verb
    subj_toks: list[_Tok] = []
    while idx < n:
        t = toks[idx]
        g = t.entry.glyph
        if g in ("仅", "唯", "独"):
            restrict_only = True
            idx += 1
            break
        if g == "强" and idx + 1 < n and (_is_verb_like(toks[idx + 1], registry=registry) or toks[idx + 1].entry.glyph in ("以", "自", "令", "使")):
            strong_force = True
            idx += 1
            break
        if g in _ASPECT_ADVERBS and idx + 1 < n and (
            _is_verb_like(toks[idx + 1], registry=registry)
            or toks[idx + 1].entry.glyph in ("以", "自", "令", "使", "不", "非", "未", "莫")
            or _is_direction_tok(toks[idx + 1])
        ):
            aspect_tag = g
            idx += 1
            break
        if g == "亦" and idx + 1 < n and (
            _is_verb_like(toks[idx + 1], registry=registry)
            or toks[idx + 1].entry.glyph in ("以", "自", "令", "使", "不", "非", "未", "莫")
            or _is_direction_tok(toks[idx + 1])
        ):
            adverb_tag = g
            idx += 1
            break
        if _is_direction_tok(t) and idx + 1 < n:
            direction_expr = _atom_from_tok(t)
            idx += 1
            break
        if g in ("不", "未", "莫") or (g in ("非", "匪") and t.raw != "非常"):
            neg_chain.append(g)
            idx += 1
            break
        if g in ("以", "自", "于", "从", "由", "能", "必"):
            break
        if t.entry.category == "ADV_DEGREE" and idx + 1 < n and (
            _is_verb_like(toks[idx + 1], registry=registry)
            or toks[idx + 1].entry.glyph in ("以", "自", "令", "使", "不", "非", "未", "莫")
            or _is_direction_tok(toks[idx + 1])
        ):
            adverb_tag = g
            idx += 1
            break
        if _is_verb_like(t, registry=registry) or t.entry.category == "OBSERVE":
            break
        subj_toks.append(t)
        idx += 1

    # Continue consuming prefix flags (`仅`/`强`/`复`/`亦`/`不`/`非`/`未`/`能`/`必`/direction) after optional subject
    while idx < n:
        g = toks[idx].entry.glyph
        if g in ("仅", "唯", "独"):
            restrict_only = True
            idx += 1
        elif g == "强" and idx + 1 < n:
            strong_force = True
            idx += 1
        elif g in _ASPECT_ADVERBS and aspect_tag is None and idx + 1 < n:
            aspect_tag = g
            idx += 1
        elif g == "亦" and adverb_tag is None and idx + 1 < n:
            adverb_tag = g
            idx += 1
        elif _is_direction_tok(toks[idx]) and direction_expr is None and idx + 1 < n:
            direction_expr = _atom_from_tok(toks[idx])
            idx += 1
        elif (g in ("不", "未", "莫") or (g in ("非", "匪") and toks[idx].raw != "非常")) and idx + 1 < n:
            neg_chain.append(g)
            idx += 1
        elif g in ("能", "必") and idx + 1 < n:
            modal_tag = g
            idx += 1
        else:
            break

    # If the entire clause was consumed into `subj_toks` (pure NP, comparison, binary pred like `杯近桌边`, or unmapped tokens)
    if idx >= n:
        if not neg_chain and not restrict_only:
            cmp_clause = _try_parse_comparison(subj_toks, registry=registry)
            if cmp_clause is not None:
                return cmp_clause
        prop_positions = [
            j
            for j, t in enumerate(subj_toks)
            if t.entry.category in ("PROPERTY", "PRED")
        ]
        if (
            len(prop_positions) == 1
            and 0 < prop_positions[0] < len(subj_toks) - 1
            and all(
                t.entry.category in ("CARRIER", "NOUN", "PRONOUN")
                for j, t in enumerate(subj_toks)
                if j != prop_positions[0]
            )
            and not restrict_only
            and not neg_chain
        ):
            p_idx = prop_positions[0]
            subj_e = _parse_np(subj_toks[:p_idx], registry=registry)
            obj_e = _parse_np(subj_toks[p_idx + 1:], registry=registry)
            p_glyph = subj_toks[p_idx].entry.glyph
            return SemExpr(
                kind=OperatorKind.PRED,
                label=p_glyph,
                args=(subj_e, obj_e),
                roles=(("subject", subj_e), ("target", obj_e)),
                taint=_join_taint(subj_e.taint, obj_e.taint),
                meta=(("predicate", p_glyph),),
            )
        if (
            len(prop_positions) == 1
            and prop_positions[0] == len(subj_toks) - 1
            and len(subj_toks) >= 2
            and not restrict_only
            and neg_chain
            and all(t.entry.category in ("CARRIER", "NOUN", "PRONOUN") for t in subj_toks[:-1])
        ):
            subj_e = _parse_np(subj_toks[:-1], registry=registry)
            p_glyph = subj_toks[-1].entry.glyph
            pred_node = SemExpr(
                kind=OperatorKind.PRED,
                label=p_glyph,
                args=(subj_e,),
                roles=(("target", subj_e),),
                taint=subj_e.taint,
            )
            return _wrap_negs(neg_chain, pred_node)
        base_np = _try_parse_comparison(subj_toks, registry=registry) or _parse_np(subj_toks, registry=registry)
        if restrict_only:
            base_np = SemExpr(
                OperatorKind.RESTRICT,
                f"仅{base_np.label}",
                args=(base_np,),
                taint=base_np.taint,
                meta=_merge_meta(base_np.meta, (("restrict_only", True),)),
            )
        if neg_chain:
            return _wrap_negs(neg_chain, base_np)
        return base_np

    # Pre-verbal `以 M`
    means_expr: SemExpr | None = None
    if idx < n and toks[idx].entry.glyph == "以":
        idx += 1
        means_toks: list[_Tok] = []
        while idx < n:
            t = toks[idx]
            if t.entry.glyph in ("自", "于") or _is_verb_like(t, registry=registry):
                break
            means_toks.append(t)
            idx += 1
        if means_toks:
            means_expr = _parse_np(means_toks, registry=registry)

    # Pre-verbal `从/由 S` (or `自 S 至 T`)
    source_expr: SemExpr | None = None
    if idx < n and toks[idx].entry.glyph in ("从", "由"):
        idx += 1
        src_toks: list[_Tok] = []
        while idx < n and not _is_verb_like(toks[idx], registry=registry) and toks[idx].entry.glyph != "至":
            src_toks.append(toks[idx])
            idx += 1
        if src_toks:
            source_expr = _parse_np(src_toks, registry=registry)

    if idx < n and toks[idx].entry.glyph == "自" and any(t.entry.glyph == "至" for t in toks[idx + 1:]):
        zhi_pos = next(j for j in range(idx + 1, n) if toks[j].entry.glyph == "至")
        src_expr = _parse_np(toks[idx + 1:zhi_pos], registry=registry)
        dst_expr = _parse_np(toks[zhi_pos + 1:], registry=registry)
        return SemExpr(
            kind=OperatorKind.REL,
            label="自至",
            args=(src_expr, dst_expr),
            roles=(("source", src_expr), ("target", dst_expr)),
            taint=_join_taint(src_expr.taint, dst_expr.taint),
            meta=(("particle", "自…至…"),),
        )

    # Reflexive `自` right before verb (`自校`, `自守`, `以旧绩自校`)
    reflexive_self = False
    if idx < n and toks[idx].entry.glyph == "自" and idx + 1 < n:
        reflexive_self = True
        idx += 1

    # Main verb
    if idx >= n:
        # E.g. `以久` (from `止，以久也`)
        if means_expr is not None:
            return SemExpr(
                kind=OperatorKind.RESTRICT,
                label=f"以{means_expr.label}",
                args=(means_expr,),
                roles=(("means", means_expr),),
                taint=means_expr.taint,
                meta=_merge_meta(means_expr.meta, (("particle", "以"),)),
            )
        base_rem = _parse_np(toks[len(neg_chain):], registry=registry) if neg_chain and len(toks) > len(neg_chain) else _parse_np(toks, registry=registry)
        if neg_chain and len(toks) > len(neg_chain):
            return _wrap_negs(neg_chain, base_rem)
        return base_rem

    verb_tok = toks[idx]
    idx += 1

    # Post-verbal remainder
    rem = toks[idx:]

    # Serial negated verb without `而`: `V1 [O1] 不/未/莫 V2 [O2]` (e.g. `抓鸟不放`)
    serial_neg_pos = next(
        (
            j
            for j in range(len(rem) - 1)
            if rem[j].entry.glyph in ("不", "未", "莫")
            and _is_verb_like(rem[j + 1], registry=registry)
            and (j > 0 or verb_tok.entry.glyph not in ("外察", "校", "察", "观"))
        ),
        None,
    )
    if serial_neg_pos is not None:
        v1_agent = _parse_np(subj_toks, registry=registry) if subj_toks else None
        v1_obj = rem[:serial_neg_pos]
        v1_target = _parse_np(v1_obj, registry=registry) if v1_obj else None
        v1_expr = _build_verb_node(
            verb_tok,
            agent=v1_agent,
            target=v1_target,
            means=means_expr or source_expr,
            direction=direction_expr,
            restrict_only=restrict_only,
            strong_force=strong_force,
            modal_tag=modal_tag,
            adverb_tag=adverb_tag,
            aspect_tag=aspect_tag,
            registry=registry,
        )
        if neg_chain:
            v1_expr = _wrap_negs(neg_chain, v1_expr)
        v2_expr = _parse_clause_tokens(rem[serial_neg_pos:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.AND,
            label="不",
            args=(v1_expr, v2_expr),
            taint=_join_taint(v1_expr.taint, v2_expr.taint),
            meta=(("serial_neg", True),),
        )

    # Extract post-verbal directional modifier (`推而向外`, `推而向内`, `推向外`, `推杯而向外`)
    if direction_expr is None:
        dir_idx = next(
            (
                j
                for j, t in enumerate(rem)
                if _is_direction_tok(t)
                and (j + 1 == len(rem) or rem[j + 1].entry.glyph == "于")
            ),
            None,
        )
        if dir_idx is not None:
            direction_expr = _atom_from_tok(rem[dir_idx])
            if dir_idx > 0 and rem[dir_idx - 1].entry.glyph == "而":
                rem = rem[:dir_idx - 1] + rem[dir_idx + 1:]
            else:
                rem = rem[:dir_idx] + rem[dir_idx + 1:]

    # Post-verbal object & `于 L` locative/domain
    domain_expr: SemExpr | None = None
    yu_idx = next((j for j, t in enumerate(rem) if t.entry.glyph == "于"), None)
    if yu_idx is not None:
        obj_toks = rem[:yu_idx]
        dom_toks = rem[yu_idx + 1:]
        if dom_toks:
            domain_expr = _parse_np(dom_toks, registry=registry)
    else:
        obj_toks = rem

    agent_expr: SemExpr | None = _parse_np(subj_toks, registry=registry) if subj_toks else None
    recipient_expr: SemExpr | None = None
    target_expr: SemExpr | None = None

    schema = get_verb_schema(verb_tok.entry.glyph, registry=registry)
    if schema is not None and "recipient" in schema.roles:
        if "target" not in schema.roles:
            if obj_toks:
                recipient_expr = _parse_np(obj_toks, registry=registry)
        else:
            if len(obj_toks) >= 2 and obj_toks[0].entry.glyph in _RECIPIENT_CANDIDATES:
                recipient_expr = _atom_from_tok(obj_toks[0])
                target_expr = _parse_np(obj_toks[1:], registry=registry)
            elif obj_toks:
                target_expr = _parse_np(obj_toks, registry=registry)
            if (
                recipient_expr is None
                and domain_expr is not None
                and "domain" not in schema.roles
                and domain_expr.label in _RECIPIENT_CANDIDATES
            ):
                recipient_expr = domain_expr
                domain_expr = None
    elif obj_toks:
        target_expr = _parse_np(obj_toks, registry=registry)

    explicit_scope: str | None = None
    if reflexive_self:
        self_carrier = SemExpr(OperatorKind.CARRIER, "自", taint=Taint.clean_s1(), meta=(("scope", "self"),))
        if agent_expr is None:
            agent_expr = self_carrier
        if target_expr is None:
            target_expr = self_carrier
        explicit_scope = "self"

    if source_expr is not None and means_expr is None:
        means_expr = source_expr

    # Check if this is a transitive `使动` state-change verb taking an explicit object
    # e.g., `断其源`, `绝外源`, `盲其外`, `生自盲`, `锁其门`
    is_transitive_causative = (
        (
            verb_tok.entry.glyph in CAUSATIVE_CHANGE_VERBS
            or PositionalShiftMode.SHI_DONG in verb_tok.entry.supported_shifts
        )
        and target_expr is not None
        and not reflexive_self
        and verb_tok.entry.glyph not in ("成", "得", "失")
    )

    verb_expr = _build_verb_node(
        verb_tok,
        agent=agent_expr,
        target=target_expr,
        recipient=recipient_expr,
        means=means_expr,
        direction=direction_expr,
        domain=domain_expr,
        restrict_only=restrict_only,
        strong_force=strong_force,
        modal_tag=modal_tag,
        adverb_tag=adverb_tag,
        aspect_tag=aspect_tag,
        explicit_scope=explicit_scope,
        registry=registry,
    )

    if is_transitive_causative and target_expr is not None:
        caus_agent = agent_expr or SemExpr(OperatorKind.CARRIER, "主体", taint=Taint.clean_s1())
        # Ensure inner effect is tagged as DO_INTERVENE with verb & effect_kind
        effect_node = verb_expr
        ek = _VERB_EFFECT_KINDS.get(verb_tok.entry.glyph) or (
            "blind_external"
            if verb_tok.entry.glyph == "生" and "自盲" in target_expr.label
            else f"cause_{verb_tok.entry.glyph}"
        )
        if effect_node.kind != OperatorKind.DO_INTERVENE:
            effect_node = SemExpr(
                kind=OperatorKind.DO_INTERVENE,
                label=verb_expr.label,
                args=verb_expr.args,
                roles=verb_expr.roles,
                taint=verb_expr.taint,
                meta=_merge_meta(verb_expr.meta, (("verb", verb_tok.entry.glyph), ("effect_kind", ek))),
            )
        outer_caus = _attach_positional_shift(
            make_causative(caus_agent, target_expr, effect_node, verb=verb_tok.entry.glyph),
            verb_tok.entry,
            PositionalShiftMode.SHI_DONG,
        )
        eff_meta = meta_dict(effect_node)
        extra_outer: list[tuple[str, Any]] = [("effect_kind", eff_meta.get("effect_kind", ek))]
        if "scope" in eff_meta:
            extra_outer.append(("scope", eff_meta["scope"]))
        if eff_meta.get("restrict_only"):
            extra_outer.append(("restrict_only", True))
        if eff_meta.get("strong_force"):
            extra_outer.append(("strong_force", True))
        verb_expr = replace(outer_caus, meta=_merge_meta(outer_caus.meta, tuple(extra_outer)))

    if neg_chain:
        verb_expr = _wrap_negs(neg_chain, verb_expr)

    return verb_expr


# ---------------------------------------------------------------------------
# Stage 2: Multi-Clause & Sentence Frame Recognizer
# ---------------------------------------------------------------------------

def _try_dist_cross(c0: list[_Tok], c1: list[_Tok]) -> SemExpr | None:
    """Detect structural `互文` across two comma-separated clauses.

    Pattern 1: `[不/无/莫]? 以 NP1 VP1`, `[不/无/莫]? 以 NP2 VP2`
               e.g. `不以物喜，不以己悲`
    Pattern 2: `[不]? N1 V1`, `[不]? N2 V2` where `(N1, N2)` are paired poles
               and `V1 != V2`.
    """
    if len(c0) < 3 or len(c1) < 3:
        return None

    neg0 = c0[0].entry.glyph in ("不", "无", "莫", "非")
    neg1 = c1[0].entry.glyph in ("不", "无", "莫", "非")
    if neg0 != neg1:
        return None

    body0 = c0[1:] if neg0 else c0
    body1 = c1[1:] if neg1 else c1

    # Pattern 1: `以 + NP + VP`
    if (
        len(body0) >= 3
        and len(body1) >= 3
        and body0[0].entry.glyph == "以"
        and body1[0].entry.glyph == "以"
    ):
        np0 = _parse_np(body0[1:-1])
        vp0 = _atom_from_tok(body0[-1])
        np1 = _parse_np(body1[1:-1])
        vp1 = _atom_from_tok(body1[-1])
        if np0.label != np1.label and vp0.label != vp1.label:
            return expand_dist_cross((np0, np1), (vp0, vp1), negated=neg0)

    # Pattern 2: Paired poles `(N1, N2)` + `(V1, V2)`
    if len(body0) == 2 and len(body1) == 2:
        g0, g1 = body0[0].entry.glyph, body1[0].entry.glyph
        if (g0, g1) in PAIRED_POLES or (g1, g0) in PAIRED_POLES:
            v0, v1 = body0[1].entry.glyph, body1[1].entry.glyph
            if v0 != v1:
                return expand_dist_cross(
                    (_atom_from_tok(body0[0]), _atom_from_tok(body1[0])),
                    (_atom_from_tok(body0[1]), _atom_from_tok(body1[1])),
                    negated=neg0,
                )

    return None


def _combine_clause_exprs(exprs: list[SemExpr]) -> SemExpr:
    if len(exprs) == 1:
        return exprs[0]
    acc = exprs[0]
    for nxt in exprs[1:]:
        acc = SemExpr(
            kind=OperatorKind.AND,
            label="与",
            args=(acc, nxt),
            taint=_join_taint(acc.taint, nxt.taint),
        )
    return acc


def _parse_sentence_clauses(
    clause_toks_list: list[list[_Tok]],
    *,
    registry: VerbRegistry | None = None,
    context_school: str | None = None,
) -> SemExpr:
    """Parse comma-separated clauses within a single sentence compositionally."""
    clauses = [c for c in clause_toks_list if c]
    if not clauses:
        return SemExpr(OperatorKind.CARRIER, "空", taint=Taint.clean_s1())

    if len(clauses) == 1:
        return _parse_clause_tokens(clauses[0], registry=registry, context_school=context_school)

    # Frame 1: `凡 X [者]，[必/则/即] Y` (Universal quantifier wrapping IMPLIES)
    if clauses[0][0].entry.glyph == "凡":
        ante_toks = clauses[0][1:]
        if ante_toks and ante_toks[-1].entry.glyph == "者":
            ante_toks = ante_toks[:-1]
        ante_expr = _parse_clause_tokens(ante_toks, registry=registry, context_school=context_school)

        rest_clauses = clauses[1:]
        modal_nec = False
        conn = "则"
        if rest_clauses[0] and rest_clauses[0][0].entry.glyph in ("必", "则", "即"):
            first_g = rest_clauses[0][0].entry.glyph
            if first_g == "必":
                modal_nec = True
            else:
                conn = first_g
            rest_clauses = [rest_clauses[0][1:]] + rest_clauses[1:]
            # Handle `则必 ...` or `必 ...`
            if rest_clauses[0] and rest_clauses[0][0].entry.glyph == "必":
                modal_nec = True
                rest_clauses = [rest_clauses[0][1:]] + rest_clauses[1:]

        cons_expr = _parse_sentence_clauses(rest_clauses, registry=registry, context_school=context_school)
        meta_imp: tuple[tuple[str, Any], ...] = (("connective", conn),)
        if modal_nec:
            meta_imp = meta_imp + (("modal", "必"),)
        imp = SemExpr(
            kind=OperatorKind.IMPLIES,
            label="则",
            args=(ante_expr, cons_expr),
            taint=_join_taint(ante_expr.taint, cons_expr.taint),
            meta=meta_imp,
        )
        return SemExpr(
            kind=OperatorKind.QUANT,
            label="forall",
            args=(imp,),
            taint=imp.taint,
            meta=(("quantifier", "凡"),),
        )

    # Frame 2: Expressibility / FW1 boundary (`[N 可 V]，[非常 N]`)
    if len(clauses) == 2:
        has_ke = any(t.entry.glyph == "可" for t in clauses[0])
        is_feichang = (
            clauses[1][0].raw == "非常"
            or (len(clauses[1]) >= 2 and clauses[1][0].entry.glyph == "非" and clauses[1][1].entry.glyph == "常")
        )
        if has_ke and is_feichang:
            e0 = _parse_clause_tokens(clauses[0], registry=registry, context_school=context_school)
            e1 = _parse_clause_tokens(clauses[1], registry=registry, context_school=context_school)
            return SemExpr(
                kind=OperatorKind.FW1_WINDOW,
                label="有限可道⊭常道",
                args=(e0, e1),
                taint=_join_taint(Taint.s2(), _join_taint(e0.taint, e1.taint)),
                meta=(
                    ("fw1_principle", "finite_cannot_certify_eternal"),
                    ("rule2", True),
                    ("overall_certification", OVERALL_CERTIFICATION),
                ),
            )

    # Frame 3: `X，不如 Y` -> COMPARE(Y > X)
    if clauses[-1] and clauses[-1][0].entry.glyph == "不如":
        lhs = _parse_sentence_clauses(clauses[:-1], registry=registry, context_school=context_school)
        rhs = _parse_clause_tokens(clauses[-1][1:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.COMPARE,
            label="不如",
            args=(rhs, lhs),
            roles=(("preferred", rhs), ("compared", lhs)),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("op", ">"), ("surface", "不如")),
        )

    # Frame 4: `X [者]，Y 也/矣` -> DEF_EQ(X, Y)
    if clauses[-1] and clauses[-1][-1].entry.glyph in ("也", "矣"):
        end_g = clauses[-1][-1].entry.glyph
        lhs_clauses = [list(c) for c in clauses[:-1]]
        had_zhe = (
            len(lhs_clauses) == 1
            and bool(lhs_clauses[0])
            and lhs_clauses[0][-1].entry.glyph == "者"
        )
        if had_zhe:
            lhs_clauses[0] = lhs_clauses[0][:-1]
        if had_zhe and len(lhs_clauses[0]) == 1 and not lhs_clauses[0][0].is_unmapped:
            lhs = SemExpr(
                kind=OperatorKind.CARRIER,
                label=lhs_clauses[0][0].entry.glyph,
                taint=_taint_for_entry(lhs_clauses[0][0].entry),
            )
        else:
            lhs = _parse_sentence_clauses(lhs_clauses, registry=registry, context_school=context_school)
        rhs_toks = clauses[-1][:-1]
        if rhs_toks and rhs_toks[0].entry.glyph == "非" and rhs_toks[0].raw != "非常" and len(rhs_toks) > 1:
            rhs = _parse_clause_tokens(rhs_toks[1:], registry=registry, context_school=context_school)
            eq = SemExpr(
                kind=OperatorKind.DEF_EQ,
                label="者也",
                args=(lhs, rhs),
                taint=_join_taint(lhs.taint, rhs.taint),
                meta=(("particle_end", end_g),),
            )
            return SemExpr(OperatorKind.NOT, "非", args=(eq,), taint=eq.taint)
        rhs = _parse_clause_tokens(rhs_toks, registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.DEF_EQ,
            label="者也",
            args=(lhs, rhs),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("particle_end", end_g),),
        )

    # Frame 5: Two-clause `愈 A，愈 B` / `越 A，越 B`
    if (
        len(clauses) == 2
        and any(t.entry.glyph in ("愈", "越") for t in clauses[0])
        and any(t.entry.glyph in ("愈", "越") for t in clauses[1])
    ):
        a_toks = [t for t in clauses[0] if t.entry.glyph not in ("愈", "越")]
        b_toks = [t for t in clauses[1] if t.entry.glyph not in ("愈", "越")]
        a_expr = _parse_clause_tokens(a_toks, registry=registry, context_school=context_school)
        b_expr = _parse_clause_tokens(b_toks, registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.FIXPOINT,
            label="愈…愈…",
            args=(a_expr, b_expr),
            taint=_join_taint(a_expr.taint, b_expr.taint),
            meta=(("escalation", True), ("frame", "愈A愈B")),
        )

    if len(clauses) >= 2 and clauses[1] and clauses[1][0].entry.glyph in ("当@即", "当@iff"):
        lhs = _parse_clause_tokens(clauses[0], registry=registry, context_school=context_school)
        rhs = _parse_sentence_clauses([clauses[1][1:]] + clauses[2:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.IFF,
            label="当且仅当",
            args=(lhs, rhs),
            taint=_join_taint(lhs.taint, rhs.taint),
        )

    # Frame 5b: Comma-split `非 A，即 B` -> OR(A, B)
    if (
        len(clauses) == 2
        and clauses[0]
        and clauses[0][0].entry.glyph == "非"
        and clauses[0][0].raw != "非常"
        and len(clauses[0]) > 1
        and clauses[1]
        and clauses[1][0].entry.glyph == "即"
        and len(clauses[1]) > 1
    ):
        lhs = _parse_clause_tokens(clauses[0][1:], registry=registry, context_school=context_school)
        rhs = _parse_clause_tokens(clauses[1][1:], registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.OR,
            label="非…即…",
            args=(lhs, rhs),
            taint=_join_taint(lhs.taint, rhs.taint),
            meta=(("connective", "非即"),),
        )

    # Frame 5c: Wall 3 counterfactual `否则` (`[若 P，则 A]，否则 B` -> `(P -> A) AND (¬P -> B)`)
    f_idx = next(
        (idx for idx in range(1, len(clauses)) if clauses[idx] and clauses[idx][0].entry.glyph == "否则"),
        -1,
    )
    if f_idx > 0:
        prefix_clauses = [list(c) for c in clauses[:f_idx]]
        if (
            len(prefix_clauses) == 1
            and len(prefix_clauses[0]) > 1
            and prefix_clauses[0][0].entry.glyph == "若"
            and prefix_clauses[0][0].entry.category == "PARTICLE_COND"
        ):
            # Incomplete conditional (`若开，否则止。`): strip leading `若` before parsing antecedent.
            prefix_clauses[0] = prefix_clauses[0][1:]
        prefix_expr = _parse_sentence_clauses(
            prefix_clauses, registry=registry, context_school=context_school
        )
        else_head = clauses[f_idx][1:]
        else_clauses = ([else_head] + clauses[f_idx + 1:]) if else_head else clauses[f_idx + 1:]
        if else_clauses:
            else_expr = _parse_sentence_clauses(
                else_clauses, registry=registry, context_school=context_school
            )
        else:
            else_expr = SemExpr(OperatorKind.CARRIER, "空", taint=Taint.clean_s1())
        if prefix_expr.kind is OperatorKind.IMPLIES and len(prefix_expr.args) >= 2:
            cond_expr = prefix_expr.args[0]
            neg_cond = SemExpr(
                kind=OperatorKind.NOT,
                label="不然",
                args=(cond_expr,),
                taint=cond_expr.taint,
                meta=(("wall3_reduction", "不·然·则"),),
            )
            else_imp = SemExpr(
                kind=OperatorKind.IMPLIES,
                label="则",
                args=(neg_cond, else_expr),
                taint=Taint.join_checked(
                    neg_cond.taint, else_expr.taint, lhs_branch="args[0]", rhs_branch="args[1]"
                ),
                meta=(("connective", "否则"), ("wall3_reduction", "不·然·则")),
            )
            return SemExpr(
                kind=OperatorKind.AND,
                label="否则",
                args=(prefix_expr, else_imp),
                taint=Taint.join_checked(
                    prefix_expr.taint, else_imp.taint, lhs_branch="args[0]", rhs_branch="args[1]"
                ),
                meta=(("connective", "否则"), ("wall3_reduction", "不·然·则")),
            )
        neg_cond = SemExpr(
            kind=OperatorKind.NOT,
            label="不然",
            args=(prefix_expr,),
            taint=prefix_expr.taint,
            meta=(("wall3_reduction", "不·然·则"),),
        )
        return SemExpr(
            kind=OperatorKind.IMPLIES,
            label="否则",
            args=(neg_cond, else_expr),
            taint=Taint.join_checked(
                neg_cond.taint, else_expr.taint, lhs_branch="args[0]", rhs_branch="args[1]"
            ),
            meta=(("connective", "否则"), ("wall3_reduction", "不·然·则")),
        )

    # Frame 6: `若 X，[则/即] Y`, `X，则/即/乃/故 Y`, or implicit causal/consequence `X，(必|愈|越|不足|不可) Y`
    starts_with_ruo = (
        clauses[0][0].entry.glyph == "若"
        and clauses[0][0].entry.category == "PARTICLE_COND"
    )
    has_then_marker = (
        len(clauses) >= 2
        and clauses[1]
        and clauses[1][0].entry.glyph in ("则", "即", "乃", "故")
    )
    has_implicit_conseq = (
        len(clauses) == 2
        and clauses[1]
        and (
            clauses[1][0].entry.glyph in ("必", "愈", "越", "不足为据")
            or (
                len(clauses[1]) >= 2
                and clauses[1][0].entry.glyph == "不"
                and clauses[1][1].entry.glyph in ("足", "可")
            )
            or any(t.entry.glyph == "必" for t in clauses[1])
            or (
                clauses[1][0].entry.glyph == "非"
                and any(t.entry.glyph == "即" for t in clauses[1][1:])
            )
            or (
                any(t.entry.glyph == "而" for t in clauses[0])
                and any(_is_verb_like(t, registry=registry) for t in clauses[0])
                and clauses[0][-1].entry.glyph != "者"
                and not any(t.entry.glyph in ("以及", "吾") for t in clauses[1])
                and not (clauses[0][0].entry.glyph in ("不", "非") and len(clauses[0]) >= 3)
            )
            or (
                any(
                    _is_verb_like(t, registry=registry)
                    and get_verb_schema(t.entry.glyph, registry=registry) is not None
                    for t in clauses[0]
                )
                and clauses[1][0].entry.glyph in ("不", "未")
                and len(clauses[1]) == 2
                and clauses[1][1].entry.category in ("PROPERTY", "PRED")
            )
        )
        and not any(t.entry.glyph in ("愈", "越") for t in clauses[0])
    )
    if starts_with_ruo or has_then_marker or has_implicit_conseq:
        ante_toks = clauses[0][1:] if starts_with_ruo else clauses[0]
        if ante_toks and ante_toks[0].entry.glyph == "则":
            ante_toks = ante_toks[1:]
        ante_expr = _parse_clause_tokens(ante_toks, registry=registry, context_school=context_school)

        cons_clauses = [list(c) for c in clauses[1:]]
        conn = "则"
        if cons_clauses[0] and cons_clauses[0][0].entry.glyph in ("则", "即", "乃", "故"):
            conn = cons_clauses[0][0].entry.glyph
            cons_clauses[0] = cons_clauses[0][1:]
        cons_expr = _parse_sentence_clauses(cons_clauses, registry=registry, context_school=context_school)
        return SemExpr(
            kind=OperatorKind.IMPLIES,
            label="若则" if starts_with_ruo else conn,
            args=(ante_expr, cons_expr),
            taint=_join_taint(ante_expr.taint, cons_expr.taint),
            meta=(("connective", conn), ("implicit_conseq", has_implicit_conseq)),
        )

    # Frame 7: `互文` parallel clauses (`不以物喜，不以己悲`)
    if len(clauses) == 2:
        dist = _try_dist_cross(clauses[0], clauses[1])
        if dist is not None:
            return dist

    # Frame 7b: Multi-clause precondition + conditional branches (`杯近桌边，推而向外则坠，推而向内则安`)
    if len(clauses) >= 3 and not any(t.entry.glyph in ("则", "即") for t in clauses[0]):
        branches = [
            _parse_clause_tokens(cl, registry=registry, context_school=context_school)
            for cl in clauses[1:]
        ]
        if all(b.kind == OperatorKind.IMPLIES for b in branches):
            precond = _parse_clause_tokens(clauses[0], registry=registry, context_school=context_school)
            branch_conj = _combine_clause_exprs(branches)
            return SemExpr(
                kind=OperatorKind.IMPLIES,
                label="境则",
                args=(precond, branch_conj),
                roles=(("antecedent", precond), ("consequent", branch_conj)),
                taint=_join_taint(precond.taint, branch_conj.taint),
                meta=(("frame", "precondition_branches"), ("connective", "则")),
            )

    # Frame 8: General multi-clause coordination (`AND` / `OR`)
    parsed: list[SemExpr] = []
    start_idx = 0
    if (
        len(clauses) >= 2
        and clauses[0]
        and clauses[0][0].entry.glyph in ("或", "抑或")
        and len(clauses[0]) > 1
        and clauses[1]
        and clauses[1][0].entry.glyph in ("或", "抑或")
    ):
        parsed.append(_parse_clause_tokens(clauses[0][1:], registry=registry, context_school=context_school))
        start_idx = 1

    for cl in clauses[start_idx:]:
        if cl and cl[0].entry.glyph in ("或", "抑或") and parsed:
            conn_or = cl[0].entry.glyph
            rhs = _parse_clause_tokens(cl[1:], registry=registry, context_school=context_school)
            prev = parsed.pop()
            parsed.append(
                SemExpr(
                    kind=OperatorKind.OR,
                    label=conn_or,
                    args=(prev, rhs),
                    taint=Taint.join_checked(
                        prev.taint, rhs.taint, lhs_branch="args[0]", rhs_branch="args[1]"
                    ),
                    meta=(("connective", conn_or),),
                )
            )
            continue
        if cl and cl[0].entry.glyph in ("而", "且", "以及") and len(cl) > 1:
            conn_g = cl[0].entry.glyph
            rhs = _parse_clause_tokens(cl[1:], registry=registry, context_school=context_school)
            if parsed and conn_g == "以及":
                prev = parsed.pop()
                parsed.append(
                    SemExpr(
                        kind=OperatorKind.AND,
                        label="以及",
                        args=(prev, rhs),
                        taint=_join_taint(prev.taint, rhs.taint),
                        meta=(("connective", "以及"),),
                    )
                )
            else:
                parsed.append(rhs)
            continue
        parsed.append(_parse_clause_tokens(cl, registry=registry, context_school=context_school))
    return _combine_clause_exprs(parsed)


# ---------------------------------------------------------------------------
# Stage 5: Firewall 2 & Structural Helpers
# ---------------------------------------------------------------------------

def _check_fw2_recursive(expr: SemExpr, *, under_neg: bool = False) -> ParseDiagnostic | None:
    """Check `IMPLIES` polarity for S1 -> S3 smuggling if algebra didn't already raise."""
    if expr.kind == OperatorKind.NOT:
        for child in expr.args:
            diag = _check_fw2_recursive(child, under_neg=not under_neg)
            if diag is not None:
                return diag
        return None

    if expr.kind == OperatorKind.IMPLIES and len(expr.args) >= 2:
        lhs, rhs = expr.args[0], expr.args[1]
        if not under_neg and not _expr_contains_stratum(lhs, Stratum.S3) and _expr_contains_stratum(rhs, Stratum.S3):
            return ParseDiagnostic(
                code="E-FW2-SMUGGLE",
                message=(
                    f"Firewall 2 violation: dynamical/S1 premise `{lhs.label}` "
                    f"cannot positively entail normative/S3 `{rhs.label}`."
                ),
            )

    for child in expr.args:
        diag = _check_fw2_recursive(child, under_neg=under_neg)
        if diag is not None:
            return diag
    for _, rv in expr.roles:
        diag = _check_fw2_recursive(rv, under_neg=under_neg)
        if diag is not None:
            return diag
    return None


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


# ---------------------------------------------------------------------------
# Natural Chinese Renderer (Bracket-Free)
# ---------------------------------------------------------------------------

def render_natural_zh(expr: SemExpr) -> str:
    """Render any `SemExpr` AST back into natural, bracket-free Chinese."""
    md = meta_dict(expr)
    rd = role_dict(expr)
    k = expr.kind

    if k == OperatorKind.CARRIER:
        return expr.label

    if k == OperatorKind.PRED:
        if md.get("expanded_from") == "dist_cross":
            subj = rd.get("subject")
            pred = rd.get("predicate")
            if subj is not None and pred is not None:
                return f"以{render_natural_zh(subj)}{render_natural_zh(pred)}"
        if "subject" in rd and "target" in rd:
            return f"{render_natural_zh(rd['subject'])}{expr.label}{render_natural_zh(rd['target'])}"
        if expr.args and expr.label == "常":
            return f"常{render_natural_zh(expr.args[0])}"
        return expr.label

    if k == OperatorKind.UNMAPPED_YET:
        return str(md.get("glyph", expr.label))

    if k == OperatorKind.REL:
        if md.get("particle") == "之" and len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[0])}之{render_natural_zh(expr.args[1])}"
        if md.get("particle") == "自…至…" and len(expr.args) == 2:
            return f"自{render_natural_zh(expr.args[0])}至{render_natural_zh(expr.args[1])}"
        if len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[0])}{render_natural_zh(expr.args[1])}"
        return expr.label

    if k == OperatorKind.REIFY:
        nom = md.get("nominalizer")
        if nom == "所" and expr.args:
            return f"所{render_natural_zh(expr.args[0])}"
        if nom == "者" and expr.args:
            return f"{render_natural_zh(expr.args[0])}者"
        return expr.label

    if k == OperatorKind.RESTRICT:
        if md.get("temporal") == "now" and expr.args:
            return f"今{render_natural_zh(expr.args[0])}"
        if md.get("restrict_only") and expr.args:
            return f"仅{render_natural_zh(expr.args[0])}"
        if md.get("particle") == "以" and expr.args:
            return f"以{render_natural_zh(expr.args[0])}"
        if len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[1])}{render_natural_zh(expr.args[0])}"
        return expr.label

    if k in (OperatorKind.VERB_ACTION, OperatorKind.OBSERVE, OperatorKind.DO_INTERVENE):
        if md.get("transformation") == "causative":
            verb = str(md.get("verb", "使"))
            agent = rd.get("agent")
            target = rd.get("target")
            effect = rd.get("effect")
            prefix = ""
            if agent is not None and agent.label not in ("主体", "自"):
                prefix = render_natural_zh(agent)
            if md.get("strong_force"):
                prefix = f"{prefix}强"
            if md.get("restrict_only"):
                prefix = f"{prefix}仅"
            if verb in ("使", "令"):
                tgt_zh = render_natural_zh(target) if target is not None else ""
                eff_zh = render_natural_zh(effect) if effect is not None else ""
                return f"{prefix}{verb}{tgt_zh}{eff_zh}"
            tgt_zh = render_natural_zh(target) if target is not None else ""
            return f"{prefix}{verb}{tgt_zh}"

        parts: list[str] = []
        if md.get("restrict_only"):
            parts.append("仅")
        if md.get("strong_force"):
            parts.append("强")
        agent = rd.get("agent")
        means = rd.get("means")
        recipient = rd.get("recipient")
        target = rd.get("target")
        direction = rd.get("direction")
        domain = rd.get("domain") or rd.get("context")
        if agent is not None and agent.label != "自":
            parts.append(render_natural_zh(agent))
        if means is not None:
            parts.append(f"以{render_natural_zh(means)}")
        if agent is not None and agent.label == "自":
            parts.append("自")
        verb = str(md.get("verb", expr.label))
        if md.get("adverb"):
            parts.append(str(md["adverb"]))
        if md.get("aspect"):
            parts.append(str(md["aspect"]))
        if md.get("modal"):
            parts.append(str(md["modal"]))
        parts.append(verb)
        if recipient is not None:
            parts.append(render_natural_zh(recipient))
        if target is not None and not (agent is not None and agent.label == "自" and target.label == "自"):
            parts.append(render_natural_zh(target))
        if direction is not None:
            parts.append(f"而{render_natural_zh(direction)}")
        if domain is not None:
            parts.append(f"于{render_natural_zh(domain)}")
        return "".join(parts)

    if k == OperatorKind.UNFOLD:
        if md.get("transformation") == "noun_unfold":
            rn = rd.get("role_norm")
            sub = rd.get("subject")
            if rn is not None and sub is not None:
                return f"{render_natural_zh(rn)}{render_natural_zh(sub)}"
        if md.get("modal") == "可" and expr.args:
            return f"{render_natural_zh(expr.args[0])}可{md.get('verb', expr.args[0].label)}"
        return expr.label

    if k == OperatorKind.PERSPECTIVE:
        if md.get("transformation") == "putative":
            verb = str(md.get("verb", "以为"))
            target = rd.get("target")
            view = rd.get("view")
            if verb == "以为":
                if target is not None and target.label != "此" and view is not None:
                    return f"以{render_natural_zh(target)}为{render_natural_zh(view)}"
                if view is not None:
                    return f"以为{render_natural_zh(view)}"
            if target is not None:
                return f"{verb}{render_natural_zh(target)}"
        if len(expr.args) >= 2:
            return f"以{render_natural_zh(expr.args[0])}为{render_natural_zh(expr.args[1])}"
        return expr.label

    if k == OperatorKind.QUANT:
        if md.get("transformation") == "reduplication" and "generator" in rd or "domain" in rd:
            base = rd.get("domain") or rd.get("generator")
            if base is not None:
                b_zh = render_natural_zh(base)
                return f"{b_zh}{b_zh}"
        if md.get("quantifier") == "凡" and expr.args:
            return f"凡{render_natural_zh(expr.args[0])}"
        if expr.args:
            return render_natural_zh(expr.args[0])
        return expr.label

    if k == OperatorKind.NOT:
        if expr.label == "非常" and expr.args:
            inner = expr.args[0]
            if inner.args:
                return f"非常{render_natural_zh(inner.args[0])}"
            return "非常"
        if expr.label == "不推" and expr.args and expr.args[0].kind == OperatorKind.IMPLIES:
            imp = expr.args[0]
            if len(imp.args) >= 2:
                return f"{render_natural_zh(imp.args[0])}不推{render_natural_zh(imp.args[1])}"
        if expr.args:
            inner_zh = render_natural_zh(expr.args[0])
            if expr.label in ("无", "靡", "罔", "蔑"):
                return f"无{inner_zh}"
            if expr.label == "未":
                return f"未{inner_zh}"
            if expr.label == "非":
                inner_node = expr.args[0]
                if inner_node.kind == OperatorKind.PRED and inner_node.args:
                    return f"{render_natural_zh(inner_node.args[0])}非{inner_node.label}"
                return f"非{inner_zh}"
            return f"不{inner_zh}"
        return expr.label

    if k == OperatorKind.IMPLIES and len(expr.args) >= 2:
        lhs = render_natural_zh(expr.args[0])
        rhs = render_natural_zh(expr.args[1])
        if md.get("frame") == "precondition_branches":
            return f"{lhs}，{rhs}"
        if expr.label == "推":
            return f"{lhs}推{rhs}"
        if expr.label == "若则":
            return f"若{lhs}，则{rhs}"
        if md.get("implicit_conseq"):
            return f"{lhs}，{rhs}"
        return f"{lhs}，{md.get('connective', '则')}{rhs}"

    if k == OperatorKind.IFF and len(expr.args) >= 2:
        return f"{render_natural_zh(expr.args[0])}当且仅当{render_natural_zh(expr.args[1])}"

    if k == OperatorKind.DEF_EQ and len(expr.args) >= 2:
        if md.get("copula") == "为":
            return f"{render_natural_zh(expr.args[0])}为{render_natural_zh(expr.args[1])}"
        end_g = md.get("particle_end", "也")
        return f"{render_natural_zh(expr.args[0])}，{render_natural_zh(expr.args[1])}{end_g}"

    if k == OperatorKind.COMPARE and len(expr.args) >= 2:
        if md.get("surface") == "不如":
            return f"{render_natural_zh(expr.args[1])}，不如{render_natural_zh(expr.args[0])}"
        surf = str(md.get("surface") or md.get("op", ">"))
        if surf == "过半":
            return f"{render_natural_zh(expr.args[0])}过半"
        return f"{render_natural_zh(expr.args[0])}{surf}{render_natural_zh(expr.args[1])}"

    if k == OperatorKind.FIXPOINT:
        if md.get("transformation") == "reduplication":
            base = rd.get("generator") or (expr.args[0] if expr.args else None)
            if base is not None:
                b_zh = render_natural_zh(base)
                return f"{b_zh}{b_zh}"
        if len(expr.args) >= 2:
            return f"愈{render_natural_zh(expr.args[0])}愈{render_natural_zh(expr.args[1])}"

    if k == OperatorKind.FW1_WINDOW and expr.args:
        return "，".join(render_natural_zh(a) for a in expr.args)

    if k == OperatorKind.FW2_OFFER and expr.args:
        inner = render_natural_zh(expr.args[0])
        if expr.label == "勿" and inner.startswith("不"):
            return f"勿{inner[1:]}"
        return f"{expr.label}{inner}"

    if k == OperatorKind.AND:
        if md.get("serial_neg"):
            return "".join(render_natural_zh(a) for a in expr.args)
        if md.get("connective") == "以及" and len(expr.args) == 2:
            return f"{render_natural_zh(expr.args[0])}，以及{render_natural_zh(expr.args[1])}"
        return "，".join(render_natural_zh(a) for a in expr.args)

    if k == OperatorKind.OR:
        if md.get("connective") == "非即" and len(expr.args) == 2:
            return f"非{render_natural_zh(expr.args[0])}即{render_natural_zh(expr.args[1])}"
        return "或".join(render_natural_zh(a) for a in expr.args)

    if k == OperatorKind.PRODUCT:
        return "".join(render_natural_zh(a) for a in expr.args)

    if expr.args:
        return "".join(render_natural_zh(a) for a in expr.args)
    return expr.label


# ---------------------------------------------------------------------------
# Public Entry Point
# ---------------------------------------------------------------------------

def compile_chinese_sentence(
    text: str,
    *,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
    registry: VerbRegistry | None = None,
) -> ParseResult:
    """Compile a full Chinese sentence into a compositional SemExpr AST.

    Multi-stage pipeline:
      1. Sentence & clause segmentation with longest-match + `@sense` tokens
      2. Sentence-level frame recognition (`凡…必…`, `若…则…`, `…也`, `愈A愈B`, `不如`, FW1)
      3. Intra-clause role/particle grammar + classical transformation reductions
      4. Firewall 2 (`polarity_check_fw2` + bare `当`) and Rule 2 (`UNMAPPED_YET`) checks
    """
    stripped = text.strip()
    if not stripped:
        return ParseResult(
            ok=False,
            expr=None,
            natural_zh="",
            ambiguities=(),
            unmapped_glyphs=(),
            diagnostics=(ParseDiagnostic("E-EMPTY", "Empty Chinese input.", (0, 0)),),
            clause_structure="EMPTY",
        )

    eff_registry = registry if registry is not None else default_verb_registry()
    ambiguities: list[dict[str, Any]] = []
    seen_amb_keys: set[tuple[str, str]] = set()
    unmapped_glyphs: list[str] = []
    diagnostics: list[ParseDiagnostic] = []

    sentence_exprs: list[SemExpr] = []
    sent_start = 0

    try:
        for m in _SENTENCE_SPLIT_RE.finditer(text):
            sent_raw = text[sent_start:m.start()].strip()
            if sent_raw:
                lead_ws = len(text[sent_start:m.start()]) - len(text[sent_start:m.start()].lstrip())
                comma_clauses = _split_comma_clauses(sent_raw, sent_start + lead_ws)
                tok_clauses = [
                    _segment_clause(
                        cl_str,
                        cl_off,
                        full_text=text,
                        context_school=context_school,
                        custom_lexicon=custom_lexicon,
                        registry=eff_registry,
                        ambiguities=ambiguities,
                        seen_amb_keys=seen_amb_keys,
                        unmapped_glyphs=unmapped_glyphs,
                        diagnostics=diagnostics,
                    )
                    for cl_str, cl_off in comma_clauses
                ]
                sentence_exprs.append(
                    _parse_sentence_clauses(
                        tok_clauses,
                        registry=eff_registry,
                        context_school=context_school,
                    )
                )
            sent_start = m.end()

        tail_raw = text[sent_start:].strip()
        if tail_raw:
            lead_ws = len(text[sent_start:]) - len(text[sent_start:].lstrip())
            comma_clauses = _split_comma_clauses(tail_raw, sent_start + lead_ws)
            tok_clauses = [
                _segment_clause(
                    cl_str,
                    cl_off,
                    full_text=text,
                    context_school=context_school,
                    custom_lexicon=custom_lexicon,
                    registry=eff_registry,
                    ambiguities=ambiguities,
                    seen_amb_keys=seen_amb_keys,
                    unmapped_glyphs=unmapped_glyphs,
                    diagnostics=diagnostics,
                )
                for cl_str, cl_off in comma_clauses
            ]
            sentence_exprs.append(
                _parse_sentence_clauses(
                    tok_clauses,
                    registry=eff_registry,
                    context_school=context_school,
                )
            )

        root_expr = _combine_clause_exprs(sentence_exprs)

        # Firewall 2 polarity check via algebra.polarity_check_fw2
        fw2_result = polarity_check_fw2(root_expr)
        if fw2_result is False:
            diagnostics.append(
                ParseDiagnostic(
                    code="E-FW2-SMUGGLE",
                    message="Firewall 2 polarity check failed: S1 -> S3 normative smuggling.",
                )
            )
        elif isinstance(fw2_result, tuple) and len(fw2_result) >= 2 and fw2_result[0] is False:
            errs = fw2_result[1]
            if isinstance(errs, (tuple, list)) and errs:
                for msg in errs:
                    msg_str = str(msg)
                    if "E-READ-IMPORT" in msg_str:
                        code = "E-READ-IMPORT"
                    elif "E-FW2-TAINT-DROP" in msg_str:
                        code = "E-FW2-TAINT-DROP"
                    else:
                        code = "E-FW2-SMUGGLE"
                    diagnostics.append(ParseDiagnostic(code=code, message=msg_str))
            else:
                diagnostics.append(
                    ParseDiagnostic(
                        code="E-FW2-SMUGGLE",
                        message="Firewall 2 polarity check failed.",
                    )
                )
        elif isinstance(fw2_result, dict) and fw2_result.get("ok") is False:
            diagnostics.append(
                ParseDiagnostic(
                    code=str(fw2_result.get("code", "E-FW2-SMUGGLE")),
                    message=str(fw2_result.get("detail", "Firewall 2 polarity violation.")),
                )
            )
        else:
            # Structural S1 -> S3 check as defense-in-depth
            fw2_diag = _check_fw2_recursive(root_expr)
            if fw2_diag is not None:
                diagnostics.append(fw2_diag)

        # Firewall 1 boundedness check (S2 ⊭ S1)
        fw1_ok, fw1_errs = check_fw1_promotion(root_expr)
        if not fw1_ok:
            for msg in fw1_errs:
                diagnostics.append(ParseDiagnostic(code="E-FW1-ETERNAL-PROMOTION", message=str(msg)))

    except FirewallError as exc:
        diagnostics.append(ParseDiagnostic(exc.code, exc.detail))
        return ParseResult(
            ok=False,
            expr=None,
            natural_zh="",
            ambiguities=tuple(ambiguities),
            unmapped_glyphs=tuple(unmapped_glyphs),
            diagnostics=tuple(diagnostics),
            clause_structure="FW_ERROR",
        )

    ok = len(diagnostics) == 0
    return ParseResult(
        ok=ok,
        expr=root_expr,
        natural_zh=render_natural_zh(root_expr),
        ambiguities=tuple(ambiguities),
        unmapped_glyphs=tuple(unmapped_glyphs),
        diagnostics=tuple(diagnostics),
        clause_structure=_describe_structure(root_expr),
    )


__all__ = [
    "ParseDiagnostic",
    "ParseResult",
    "compile_chinese_sentence",
    "render_natural_zh",
]
