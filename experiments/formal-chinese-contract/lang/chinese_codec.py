"""Lossless Formal Chinese codec (`render_chinese`/`parse_chinese`), Lean 4 exporter, and CGG5 lowering.

Pure Python 3.11+ stdlib (`-B -O`-safe, ZERO `assert`, ZERO raw `float`s).
Invariant: `parse_chinese(render_chinese(doc)) == doc` bit-for-bit for every valid `FormalChineseDoc`.
"""
from __future__ import annotations

from fractions import Fraction
import re
from typing import Any

from .ast_schema import (
    OVERALL_CERTIFICATION,
    AnchoredRenewalRule,
    Box,
    Carrier,
    Causative,
    ContextIndex,
    ContractRule,
    DefSchema,
    DistCross,
    DocClass,
    Dyn,
    Exemplar,
    Firewall1Guard,
    Firewall2MetaDenial,
    Firewall2PositiveEntail,
    FirewallClause,
    Fixpoint,
    FormalChineseDoc,
    FormalTerm,
    GradedEvidence,
    LexRank,
    Meet,
    MetaLift,
    OpenFuture,
    Perspective,
    Putative,
    Quot,
    QuotedSpeech,
    RatioCmp,
    RhetoricalFlip,
    RolePred,
    ScopeExtend,
    SelfReplayRule,
    SenseTagged,
    Seq,
    TemporalContrast,
    XRayDiagnosis,
    XRayTag,
    iter_term_children,
    walk_terms,
)
from .contract_vm import verify_doc


class ChineseCodecError(ValueError):
    """Raised when Formal Chinese syntax cannot be parsed or rendered."""


# ---------------------------------------------------------------------------
# Formatting & Escaping Helpers
# ---------------------------------------------------------------------------


def _escape_q(text: str) -> str:
    return (
        text.replace("\\", "\\\\")
        .replace("「", "\\「")
        .replace("」", "\\」")
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


def _escape_header(text: str) -> str:
    return (
        text.replace("\\", "\\\\")
        .replace("】", "\\】")
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


def _fmt_frac(val: Fraction) -> str:
    if val.denominator == 1:
        return str(val.numerator)
    return f"{val.numerator}/{val.denominator}"


def _fmt_bool(val: bool) -> str:
    return "是" if val else "否"


def _fmt_opt_frac(val: Fraction | None) -> str:
    return "无" if val is None else _fmt_frac(val)


def _fmt_fw_clause(tag_zh: str, fw: FirewallClause) -> str:
    enf = "护持" if fw.enforced else "未护"
    hor = f"有限窗={fw.horizon}" if fw.horizon is not None else "无界"
    md = "元否" if fw.meta_denial else "直述"
    return f"{tag_zh}〔{enf}｜{hor}｜{md}〕「{_escape_q(fw.statement_zh)}」"


# ---------------------------------------------------------------------------
# Render FormalTerm -> Human-Readable Formal Chinese
# ---------------------------------------------------------------------------


_ZH_DIGITS = "零一二三四五六七八九"
_ZH_NUMERAL_CHARS = frozenset("零一二三四五六七八九十百千万0123456789")


def _zh_numeral(n: int) -> str:
    """Format a positive integer into clean Classical/Modern Chinese numerals (1 -> 一, 12 -> 十二)."""
    if n <= 0:
        raise ChineseCodecError(f"Binding index must be positive, got {n}")
    if n < 10:
        return _ZH_DIGITS[n]
    if n < 100:
        tens, ones = divmod(n, 10)
        head = "十" if tens == 1 else f"{_ZH_DIGITS[tens]}十"
        return head if ones == 0 else f"{head}{_ZH_DIGITS[ones]}"
    if n < 1000:
        hundreds, rem = divmod(n, 100)
        head = f"{_ZH_DIGITS[hundreds]}百"
        if rem == 0:
            return head
        if rem < 10:
            return f"{head}零{_ZH_DIGITS[rem]}"
        if rem < 20:
            return f"{head}一{_zh_numeral(rem)}"
        return f"{head}{_zh_numeral(rem)}"
    return str(n)


def _term_depth(term: FormalTerm) -> int:
    """Compute structural nesting depth of a `FormalTerm` (`0` for leaves)."""
    children = tuple(iter_term_children(term))
    if not children:
        return 0
    return 1 + max(_term_depth(c) for c in children)


def _term_key(term: FormalTerm) -> tuple[type[FormalTerm], FormalTerm]:
    """Type-safe hashable memo key avoiding Python `int`/`Fraction`/`bool` cross-type collisions."""
    return (type(term), term)


def _render_with_child_refs(
    term: FormalTerm,
    child_strs: list[str],
    *,
    prose_clauses: bool = False,
) -> str:
    """Render `term` substituting pre-rendered strings for its direct children (in `iter_term_children` order)."""
    if isinstance(term, Carrier):
        if term.stratum == "S1":
            return f"载「{_escape_q(term.name)}」"
        return f"载〔「{_escape_q(term.stratum)}」〕「{_escape_q(term.name)}」"
    if isinstance(term, Dyn):
        if term.body is None:
            return f"化「{_escape_q(term.name)}」"
        return f"化「{_escape_q(term.name)}」（{child_strs[0]}）"
    if isinstance(term, Seq):
        if prose_clauses:
            return f"{child_strs[0]} 而 {child_strs[1]}"
        return f"（{child_strs[0]} 而 {child_strs[1]}）"
    if isinstance(term, Meet):
        if prose_clauses:
            return f"{child_strs[0]} 合 {child_strs[1]}"
        return f"（{child_strs[0]} 合 {child_strs[1]}）"
    if isinstance(term, Quot):
        flag = "" if term.blindness_declared else "｜未明盲区"
        if prose_clauses:
            return f"商〔「{_escape_q(term.projection)}」{flag}〕：{child_strs[0]}"
        return f"商〔「{_escape_q(term.projection)}」{flag}〕（{child_strs[0]}）"
    if isinstance(term, Fixpoint):
        return f"核〔「{_escape_q(term.mode)}」〕（{child_strs[0]}）"
    if isinstance(term, Box):
        if prose_clauses:
            return f"必〔依 {child_strs[0]}〕：{child_strs[1]}"
        return f"必（{child_strs[0]}；{child_strs[1]}）"
    if isinstance(term, OpenFuture):
        head = "返" if term.horizon == 1 else f"返〔步={term.horizon}〕"
        if prose_clauses:
            return f"{head}：{child_strs[0]}"
        return f"{head}（{child_strs[0]}）"
    if isinstance(term, MetaLift):
        return f"升〔「{_escape_q(term.label)}」〕（{child_strs[0]}）"
    if isinstance(term, ContextIndex):
        return f"位〔「{_escape_q(term.context)}」〕（{child_strs[0]}）"
    if isinstance(term, SenseTagged):
        head = f"义境〔「{_escape_q(term.glyph)}」＠「{_escape_q(term.sense)}」｜宗「{_escape_q(term.tradition)}」〕"
        if term.body is None:
            return head
        return f"{head}（{child_strs[0]}）"
    if isinstance(term, RolePred):
        return f"名动〔「{_escape_q(term.noun)}」〕（{child_strs[0]}）"
    if isinstance(term, Putative):
        return f"意动〔「{_escape_q(term.verb)}」〕（{child_strs[0]}）"
    if isinstance(term, Causative):
        return f"使动〔「{_escape_q(term.verb)}」〕（{child_strs[0]}）"
    if isinstance(term, DistCross):
        n_sub = len(term.subjects)
        subs = "；".join(child_strs[:n_sub])
        preds = "；".join(child_strs[n_sub:])
        return f"互文（〔{subs}〕；〔{preds}〕）"
    if isinstance(term, DefSchema):
        return f"释界〔「{_escape_q(term.schema_kind)}」〕（{child_strs[0]}；{child_strs[1]}）"
    if isinstance(term, Exemplar):
        return f"比喻〔「{_escape_q(term.marker)}」〕（{child_strs[0]}；{child_strs[1]}）"
    if isinstance(term, QuotedSpeech):
        return (
            f"引语〔「{_escape_q(term.speaker)}」→「{_escape_q(term.listener)}」"
            f"｜态「{_escape_q(term.stance)}」〕（{child_strs[0]}）"
        )
    if isinstance(term, TemporalContrast):
        return (
            f"时对〔「{_escape_q(term.earlier_label)}」→「{_escape_q(term.later_label)}」〕"
            f"（{child_strs[0]}；{child_strs[1]}）"
        )
    if isinstance(term, RhetoricalFlip):
        return f"反诘〔「{_escape_q(term.mode)}」〕（{child_strs[0]}；{child_strs[1]}）"
    if isinstance(term, LexRank):
        inner = " ＞ ".join(child_strs)
        return f"位序（{inner}）"
    if isinstance(term, Perspective):
        return f"视点〔「{_escape_q(term.viewer)}」〕（{child_strs[0]}）"
    if isinstance(term, RatioCmp):
        return (
            f"比域〔「{_escape_q(term.lhs_label)}」："
            f"{_fmt_frac(term.lhs_num)}÷{_fmt_frac(term.lhs_den)} "
            f"{term.cmp_op} "
            f"{_fmt_frac(term.rhs_num)}÷{_fmt_frac(term.rhs_den)}："
            f"「{_escape_q(term.rhs_label)}」〕"
        )
    if isinstance(term, GradedEvidence):
        return (
            f"度证〔窗={term.horizon}｜权={_fmt_frac(term.weight)}"
            f"｜向「{_escape_q(term.direction)}」｜永证={_fmt_bool(term.eternal_claimed)}〕"
            f"（{child_strs[0]}）"
        )
    if isinstance(term, ScopeExtend):
        return f"拓及（{child_strs[0]}；{child_strs[1]}；{child_strs[2]}）"
    if isinstance(term, Firewall1Guard):
        return (
            f"防火一〔监「{_escape_q(term.monitor)}」｜窗={term.horizon}"
            f"｜永证={_fmt_bool(term.eternal_claimed)}〕（{child_strs[0]}）"
        )
    if isinstance(term, Firewall2MetaDenial):
        return f"防火二元否（{child_strs[0]}；{child_strs[1]}）"
    if isinstance(term, Firewall2PositiveEntail):
        return f"防火二正推（{child_strs[0]}；{child_strs[1]}）"
    if isinstance(term, SelfReplayRule):
        return f"自复闭环〔源「{_escape_q(term.source_log)}」〕（{child_strs[0]}）"
    if isinstance(term, AnchoredRenewalRule):
        head = (
            f"锚定续生〔锚「{_escape_q(term.anchor_channel)}」"
            f"｜储={_fmt_frac(term.reserve)}｜底={_fmt_frac(term.floor)}｜耗={_fmt_frac(term.draw)}"
            f"｜序读={_fmt_bool(term.requires_fresh_reread)}｜可撤={_fmt_bool(term.revocable)}〕"
        )
        if prose_clauses:
            return f"{head}：{child_strs[0]}"
        return f"{head}（{child_strs[0]}）"
    raise ChineseCodecError(f"Unsupported FormalTerm type: {type(term).__name__}")


def render_term(term: FormalTerm) -> str:
    """Render any of the 30 `FormalTerm` constructs into lossless compact Formal Chinese."""
    child_strs = [render_term(c) for c in iter_term_children(term)]
    return _render_with_child_refs(term, child_strs, prose_clauses=False)


class _ProsePlanner:
    """Hoist nested sub-expressions (`depth > 1`) into `【令】` bindings and flatten top-level clauses."""

    def __init__(self) -> None:
        self.bindings: list[tuple[str, str]] = []
        self.memo: dict[tuple[type[FormalTerm], FormalTerm], str] = {}

    def ensure_bound(self, term: FormalTerm) -> str:
        """Return existing `义k` binding or hoist `term` (with its compound children hoisted first)."""
        key = _term_key(term)
        if key in self.memo:
            return self.memo[key]
        child_strs = [self.atom_or_bound(c) for c in iter_term_children(term)]
        rhs = _render_with_child_refs(term, child_strs, prose_clauses=True)
        name = f"义{_zh_numeral(len(self.bindings) + 1)}"
        self.memo[key] = name
        self.bindings.append((name, rhs))
        return name

    def atom_or_bound(self, term: FormalTerm) -> str:
        if _term_depth(term) == 0:
            return render_term(term)
        return self.ensure_bound(term)

    def _flatten_chain(self, term: FormalTerm, op_cls: type[Seq] | type[Meet]) -> list[FormalTerm]:
        items: list[FormalTerm] = []
        cur: FormalTerm = term
        while isinstance(cur, op_cls):
            if isinstance(cur, Seq):
                items.append(cur.first)
                cur = cur.second
            else:
                items.append(cur.left)
                cur = cur.right
        items.append(cur)
        return items

    def render_top(self, term: FormalTerm, indent: str) -> str:
        """Render a top-level clause, hoisting compound subterms if `depth > 1` and flattening clauses."""
        if isinstance(term, (Seq, Meet)):
            op_glyph = "而" if isinstance(term, Seq) else "合"
            chain = self._flatten_chain(term, type(term))
            rendered_items = [self.atom_or_bound(item) for item in chain]
            if len(rendered_items) == 2 and sum(len(s) for s in rendered_items) <= 44:
                return f"{rendered_items[0]} {op_glyph} {rendered_items[1]}"
            lines = [rendered_items[0]]
            for item_s in rendered_items[1:]:
                lines.append(f"{indent}{op_glyph} {item_s}")
            return "\n".join(lines)

        if isinstance(term, (AnchoredRenewalRule, Quot, OpenFuture)):
            if isinstance(term, AnchoredRenewalRule):
                head = (
                    f"锚定续生〔锚「{_escape_q(term.anchor_channel)}」"
                    f"｜储={_fmt_frac(term.reserve)}｜底={_fmt_frac(term.floor)}｜耗={_fmt_frac(term.draw)}"
                    f"｜序读={_fmt_bool(term.requires_fresh_reread)}｜可撤={_fmt_bool(term.revocable)}〕："
                )
            elif isinstance(term, Quot):
                flag = "" if term.blindness_declared else "｜未明盲区"
                head = f"商〔「{_escape_q(term.projection)}」{flag}〕："
            else:
                head = "返：" if term.horizon == 1 else f"返〔步={term.horizon}〕："
            body = term.body
            if isinstance(body, (Seq, Meet)):
                body_str = self.render_top(body, indent + "  ")
                return f"{head}\n{indent}  {body_str}"
            if _term_depth(body) <= 1:
                child_strs = [render_term(c) for c in iter_term_children(body)]
                body_str = _render_with_child_refs(body, child_strs, prose_clauses=True)
                return f"{head}{body_str}"
            body_ref = self.ensure_bound(body)
            return f"{head}{body_ref}"

        if isinstance(term, Box):
            rel_s = self.atom_or_bound(term.rel)
            head = f"必〔依 {rel_s}〕："
            body = term.body
            if isinstance(body, (Seq, Meet)):
                body_str = self.render_top(body, indent + "  ")
                return f"{head}\n{indent}  {body_str}"
            if _term_depth(body) <= 1:
                child_strs = [render_term(c) for c in iter_term_children(body)]
                body_str = _render_with_child_refs(body, child_strs, prose_clauses=True)
                return f"{head}{body_str}"
            body_ref = self.ensure_bound(body)
            return f"{head}{body_ref}"

        if _term_depth(term) <= 1:
            return render_term(term)

        child_strs = [self.atom_or_bound(c) for c in iter_term_children(term)]
        return _render_with_child_refs(term, child_strs, prose_clauses=False)


def render_chinese(doc: FormalChineseDoc, *, style: str = "prose") -> str:
    """Render a `FormalChineseDoc` into human-readable, 100%-lossless Formal Chinese.

    `style="prose"` (default) hoists nested terms (`depth > 1`) into numbered `【令】` bindings
    and flattens top-level `Seq`/`Meet`/`AnchoredRenewalRule`/`Quot`/`Box`/`OpenFuture` clauses.
    `style="compact"` preserves the single-line inline representation.
    """
    if style not in ("prose", "compact"):
        raise ChineseCodecError(f"Unsupported render_chinese style `{style}` (expected `prose` or `compact`)")

    cls_zh = "映射契证" if doc.doc_class == DocClass.CLASS_1_MAPPED.value else "照妖镜诊断"
    header_lines: list[str] = [
        f"【契证 · {_escape_header(doc.title_zh)}】",
        f"【编号】「{_escape_q(doc.doc_id)}」",
        f"【类别】{cls_zh}",
        f"【层】「{_escape_q(doc.stratum)}」",
    ]
    if doc.source_ref:
        header_lines.append(f"【出处】「{_escape_q(doc.source_ref)}」")
    if doc.notes_zh:
        header_lines.append(f"【说明】「{_escape_q(doc.notes_zh)}」")

    if style == "compact":
        lines = list(header_lines)
        lines.append("【前提】")
        if doc.premises:
            for idx, prem in enumerate(doc.premises, start=1):
                lines.append(f"  {idx}. {render_term(prem)}")
        else:
            lines.append("  （无）")

        lines.append("【正文】")
        lines.append(f"  {render_term(doc.body)}")

        if doc.rules:
            lines.append("【契约规则】")
            for rule in doc.rules:
                lines.append(
                    f"  - 规则「{_escape_q(rule.rule_id)}」｜题「{_escape_q(rule.title_zh)}」"
                    f"｜道「{_escape_q(rule.channel)}」｜人审={_fmt_bool(rule.requires_human_approval)}"
                    f"｜自复={_fmt_bool(rule.allows_self_replay)}"
                    f"｜储={_fmt_opt_frac(rule.reserve)}｜底={_fmt_opt_frac(rule.floor)}｜耗={_fmt_opt_frac(rule.draw)}："
                )
                lines.append(f"    条件：{render_term(rule.precondition)}")
                lines.append(f"    动作：{render_term(rule.action)}")
                lines.append(f"    后件：{render_term(rule.postcondition)}")
    else:
        planner = _ProsePlanner()
        prem_strs: list[str] = [
            f"  {idx}. {planner.render_top(prem, '     ')}"
            for idx, prem in enumerate(doc.premises, start=1)
        ]
        body_str = planner.render_top(doc.body, "  ")
        rule_blocks: list[str] = []
        if doc.rules:
            rule_blocks.append("【契约规则】")
            for rule in doc.rules:
                rule_blocks.append(
                    f"  - 规则「{_escape_q(rule.rule_id)}」｜题「{_escape_q(rule.title_zh)}」"
                    f"｜道「{_escape_q(rule.channel)}」｜人审={_fmt_bool(rule.requires_human_approval)}"
                    f"｜自复={_fmt_bool(rule.allows_self_replay)}"
                    f"｜储={_fmt_opt_frac(rule.reserve)}｜底={_fmt_opt_frac(rule.floor)}｜耗={_fmt_opt_frac(rule.draw)}："
                )
                rule_blocks.append(f"    条件：{planner.render_top(rule.precondition, '       ')}")
                rule_blocks.append(f"    动作：{planner.render_top(rule.action, '       ')}")
                rule_blocks.append(f"    后件：{planner.render_top(rule.postcondition, '       ')}")

        lines = list(header_lines)
        if planner.bindings:
            lines.append("【令】")
            for bname, brhs in planner.bindings:
                lines.append(f"  令 {bname} := {brhs}")
        lines.append("【前提】")
        if prem_strs:
            lines.extend(prem_strs)
        else:
            lines.append("  （无）")
        lines.append("【正文】")
        lines.append(f"  {body_str}")
        lines.extend(rule_blocks)

    lines.append(_fmt_fw_clause("【防火一】", doc.firewall1))
    lines.append(_fmt_fw_clause("【防火二】", doc.firewall2))

    if doc.diagnoses:
        lines.append("【照妖镜诊断】")
        for diag in doc.diagnoses:
            missing = "".join(f"「{_escape_q(m)}」" for m in diag.missing_constructs)
            lines.append(
                f"  - {diag.tag.value}〔概「{_escape_q(diag.summary_zh)}」"
                f"｜域「{_escape_q(diag.source_span)}」｜缺〔{missing}〕"
                f"｜解「{_escape_q(diag.remediation_zh)}」〕"
            )

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Recursive-Descent Parser -> Exact `FormalChineseDoc` Recovery
# ---------------------------------------------------------------------------


class _Cursor:
    def __init__(self, text: str) -> None:
        self.text = text
        self.pos = 0
        self.n = len(text)
        self.bindings: dict[str, FormalTerm] = {}

    def skip_ws(self) -> None:
        while self.pos < self.n and self.text[self.pos].isspace():
            self.pos += 1

    def eof(self) -> bool:
        self.skip_ws()
        return self.pos >= self.n

    def peek_str(self, s: str) -> bool:
        self.skip_ws()
        return self.text.startswith(s, self.pos)

    def consume(self, s: str) -> None:
        self.skip_ws()
        if not self.text.startswith(s, self.pos):
            snippet = self.text[self.pos : self.pos + 24]
            raise ChineseCodecError(f"Expected `{s}` near `{snippet}`")
        self.pos += len(s)

    def try_consume(self, s: str) -> bool:
        self.skip_ws()
        if self.text.startswith(s, self.pos):
            self.pos += len(s)
            return True
        return False

    def read_binding_name(self) -> str:
        self.skip_ws()
        if not self.text.startswith("义", self.pos):
            snippet = self.text[self.pos : self.pos + 16]
            raise ChineseCodecError(f"Expected `义...` binding name near `{snippet}`")
        start = self.pos
        self.pos += 1
        while self.pos < self.n and self.text[self.pos] in _ZH_NUMERAL_CHARS:
            self.pos += 1
        if self.pos == start + 1:
            snippet = self.text[start : start + 16]
            raise ChineseCodecError(f"Expected numeral after `义` near `{snippet}`")
        return self.text[start : self.pos]

    def read_q(self) -> str:
        self.consume("「")
        buf: list[str] = []
        while self.pos < self.n:
            ch = self.text[self.pos]
            self.pos += 1
            if ch == "\\":
                if self.pos >= self.n:
                    raise ChineseCodecError("Unterminated escape inside `「...」`")
                nxt = self.text[self.pos]
                self.pos += 1
                if nxt == "n":
                    buf.append("\n")
                elif nxt == "r":
                    buf.append("\r")
                elif nxt == "t":
                    buf.append("\t")
                else:
                    buf.append(nxt)
            elif ch == "」":
                return "".join(buf)
            else:
                buf.append(ch)
        raise ChineseCodecError("Unterminated `「...」` string literal")

    def read_header_title(self) -> str:
        self.consume("【契证 · ")
        buf: list[str] = []
        while self.pos < self.n:
            ch = self.text[self.pos]
            self.pos += 1
            if ch == "\\":
                if self.pos >= self.n:
                    raise ChineseCodecError("Unterminated escape in header title")
                nxt = self.text[self.pos]
                self.pos += 1
                if nxt == "n":
                    buf.append("\n")
                elif nxt == "r":
                    buf.append("\r")
                elif nxt == "t":
                    buf.append("\t")
                else:
                    buf.append(nxt)
            elif ch == "】":
                return "".join(buf)
            else:
                buf.append(ch)
        raise ChineseCodecError("Unterminated `【契证 · ...】` header")

    def read_int(self) -> int:
        self.skip_ws()
        start = self.pos
        if self.pos < self.n and self.text[self.pos] == "-":
            self.pos += 1
        dstart = self.pos
        while self.pos < self.n and self.text[self.pos].isdigit():
            self.pos += 1
        if self.pos == dstart:
            raise ChineseCodecError(f"Expected integer near `{self.text[start:start+16]}`")
        return int(self.text[start : self.pos])

    def read_frac(self) -> Fraction:
        num = self.read_int()
        if self.pos < self.n and self.text[self.pos] == "/":
            self.pos += 1
            den = self.read_int()
            if den == 0:
                raise ChineseCodecError("Invalid zero denominator inside fraction literal")
            return Fraction(num, den)
        return Fraction(num, 1)

    def read_opt_frac(self) -> Fraction | None:
        if self.try_consume("无"):
            return None
        return self.read_frac()

    def read_bool(self) -> bool:
        if self.try_consume("是"):
            return True
        if self.try_consume("否"):
            return False
        snippet = self.text[self.pos : self.pos + 12]
        raise ChineseCodecError(f"Expected `是` or `否` near `{snippet}`")

    def read_cmp_op(self) -> str:
        self.skip_ws()
        for op in ("<=", ">=", "!=", "<", ">", "="):
            if self.text.startswith(op, self.pos):
                self.pos += len(op)
                return op
        snippet = self.text[self.pos : self.pos + 12]
        raise ChineseCodecError(f"Expected comparison operator near `{snippet}`")

    def parse_term(self) -> FormalTerm:
        return self.parse_clause()

    def parse_clause(self) -> FormalTerm:
        head = self._parse_atom_or_prefix()
        if self.try_consume("而"):
            rhs = self.parse_clause()
            return Seq(first=head, second=rhs)
        if self.try_consume("合"):
            rhs = self.parse_clause()
            return Meet(left=head, right=rhs)
        return head

    def _parse_atom_or_prefix(self) -> FormalTerm:
        self.skip_ws()
        if self.try_consume("（"):
            left = self._parse_atom_or_prefix()
            if self.try_consume("而"):
                right = self.parse_clause()
                self.consume("）")
                return Seq(first=left, second=right)
            if self.try_consume("合"):
                right = self.parse_clause()
                self.consume("）")
                return Meet(left=left, right=right)
            snippet = self.text[self.pos : self.pos + 24]
            raise ChineseCodecError(f"Expected `而` or `合` near `{snippet}`")

        # Multi-character prefixes first to avoid prefix shadowing!
        if self.try_consume("防火二元否"):
            self.consume("（")
            law = self.parse_term()
            self.consume("；")
            target = self.parse_term()
            self.consume("）")
            return Firewall2MetaDenial(law=law, target=target)

        if self.try_consume("防火二正推"):
            self.consume("（")
            law = self.parse_term()
            self.consume("；")
            target = self.parse_term()
            self.consume("）")
            return Firewall2PositiveEntail(law=law, target=target)

        if self.try_consume("防火一"):
            self.consume("〔")
            self.consume("监")
            monitor = self.read_q()
            self.consume("｜")
            self.consume("窗=")
            horizon = self.read_int()
            self.consume("｜")
            self.consume("永证=")
            eternal = self.read_bool()
            self.consume("〕")
            self.consume("（")
            body = self.parse_term()
            self.consume("）")
            return Firewall1Guard(
                monitor=monitor,
                horizon=horizon,
                body=body,
                eternal_claimed=eternal,
            )

        if self.try_consume("自复闭环"):
            self.consume("〔")
            self.consume("源")
            source_log = self.read_q()
            self.consume("〕")
            self.consume("（")
            body = self.parse_term()
            self.consume("）")
            return SelfReplayRule(source_log=source_log, body=body)

        if self.try_consume("锚定续生"):
            self.consume("〔")
            self.consume("锚")
            anchor_channel = self.read_q()
            self.consume("｜")
            self.consume("储=")
            reserve = self.read_frac()
            self.consume("｜")
            self.consume("底=")
            floor = self.read_frac()
            self.consume("｜")
            self.consume("耗=")
            draw = self.read_frac()
            self.consume("｜")
            self.consume("序读=")
            req_fresh = self.read_bool()
            self.consume("｜")
            self.consume("可撤=")
            revocable = self.read_bool()
            self.consume("〕")
            if self.try_consume("："):
                body = self.parse_clause()
            else:
                self.consume("（")
                body = self.parse_clause()
                self.consume("）")
            return AnchoredRenewalRule(
                anchor_channel=anchor_channel,
                body=body,
                reserve=reserve,
                floor=floor,
                draw=draw,
                requires_fresh_reread=req_fresh,
                revocable=revocable,
            )

        if self.try_consume("义境"):
            self.consume("〔")
            glyph = self.read_q()
            self.consume("＠")
            sense = self.read_q()
            self.consume("｜")
            self.consume("宗")
            tradition = self.read_q()
            self.consume("〕")
            body: FormalTerm | None = None
            if self.try_consume("（"):
                body = self.parse_term()
                self.consume("）")
            return SenseTagged(glyph=glyph, sense=sense, tradition=tradition, body=body)

        if self.peek_str("义"):
            bname = self.read_binding_name()
            if bname not in self.bindings:
                raise ChineseCodecError(f"Undefined `【令】` binding `{bname}`")
            return self.bindings[bname]

        if self.try_consume("名动"):
            self.consume("〔")
            noun = self.read_q()
            self.consume("〕")
            self.consume("（")
            pred = self.parse_term()
            self.consume("）")
            return RolePred(noun=noun, predicate=pred)

        if self.try_consume("意动"):
            self.consume("〔")
            verb = self.read_q()
            self.consume("〕")
            self.consume("（")
            target = self.parse_term()
            self.consume("）")
            return Putative(verb=verb, target=target)

        if self.try_consume("使动"):
            self.consume("〔")
            verb = self.read_q()
            self.consume("〕")
            self.consume("（")
            target = self.parse_term()
            self.consume("）")
            return Causative(verb=verb, target=target)

        if self.try_consume("互文"):
            self.consume("（")
            subjects = self._read_bracket_term_list()
            self.consume("；")
            predicates = self._read_bracket_term_list()
            self.consume("）")
            return DistCross(subjects=subjects, predicates=predicates)

        if self.try_consume("释界"):
            self.consume("〔")
            skind = self.read_q()
            self.consume("〕")
            self.consume("（")
            dfm = self.parse_term()
            self.consume("；")
            dfs = self.parse_term()
            self.consume("）")
            return DefSchema(schema_kind=skind, definiendum=dfm, definiens=dfs)

        if self.try_consume("比喻"):
            self.consume("〔")
            marker = self.read_q()
            self.consume("〕")
            self.consume("（")
            src = self.parse_term()
            self.consume("；")
            tgt = self.parse_term()
            self.consume("）")
            return Exemplar(marker=marker, source=src, target=tgt)

        if self.try_consume("引语"):
            self.consume("〔")
            speaker = self.read_q()
            self.consume("→")
            listener = self.read_q()
            self.consume("｜")
            self.consume("态")
            stance = self.read_q()
            self.consume("〕")
            self.consume("（")
            content = self.parse_term()
            self.consume("）")
            return QuotedSpeech(
                speaker=speaker,
                listener=listener,
                stance=stance,
                content=content,
            )

        if self.try_consume("时对"):
            self.consume("〔")
            earlier = self.read_q()
            self.consume("→")
            later = self.read_q()
            self.consume("〕")
            self.consume("（")
            before = self.parse_term()
            self.consume("；")
            after = self.parse_term()
            self.consume("）")
            return TemporalContrast(
                earlier_label=earlier,
                later_label=later,
                before=before,
                after=after,
            )

        if self.try_consume("反诘"):
            self.consume("〔")
            mode = self.read_q()
            self.consume("〕")
            self.consume("（")
            surface = self.parse_term()
            self.consume("；")
            intended = self.parse_term()
            self.consume("）")
            return RhetoricalFlip(mode=mode, surface=surface, intended=intended)

        if self.try_consume("位序"):
            self.consume("（")
            items: list[FormalTerm] = []
            if not self.try_consume("）"):
                items.append(self.parse_term())
                while self.try_consume("＞"):
                    items.append(self.parse_term())
                self.consume("）")
            return LexRank(items=tuple(items))

        if self.try_consume("视点"):
            self.consume("〔")
            viewer = self.read_q()
            self.consume("〕")
            self.consume("（")
            body = self.parse_term()
            self.consume("）")
            return Perspective(viewer=viewer, body=body)

        if self.try_consume("比域"):
            self.consume("〔")
            lhs_label = self.read_q()
            self.consume("：")
            lhs_num = self.read_frac()
            self.consume("÷")
            lhs_den = self.read_frac()
            cmp_op = self.read_cmp_op()
            rhs_num = self.read_frac()
            self.consume("÷")
            rhs_den = self.read_frac()
            self.consume("：")
            rhs_label = self.read_q()
            self.consume("〕")
            return RatioCmp(
                lhs_label=lhs_label,
                lhs_num=lhs_num,
                lhs_den=lhs_den,
                cmp_op=cmp_op,
                rhs_num=rhs_num,
                rhs_den=rhs_den,
                rhs_label=rhs_label,
            )

        if self.try_consume("度证"):
            self.consume("〔")
            self.consume("窗=")
            horizon = self.read_int()
            self.consume("｜")
            self.consume("权=")
            weight = self.read_frac()
            self.consume("｜")
            self.consume("向")
            direction = self.read_q()
            self.consume("｜")
            self.consume("永证=")
            eternal = self.read_bool()
            self.consume("〕")
            self.consume("（")
            claim = self.parse_term()
            self.consume("）")
            return GradedEvidence(
                claim=claim,
                horizon=horizon,
                weight=weight,
                direction=direction,
                eternal_claimed=eternal,
            )

        if self.try_consume("拓及"):
            self.consume("（")
            src_s = self.parse_term()
            self.consume("；")
            tgt_s = self.parse_term()
            self.consume("；")
            rel = self.parse_term()
            self.consume("）")
            return ScopeExtend(source_scope=src_s, target_scope=tgt_s, relation=rel)

        # Single-glyph prefixes
        if self.try_consume("载"):
            stratum = "S1"
            if self.try_consume("〔"):
                stratum = self.read_q()
                self.consume("〕")
            name = self.read_q()
            return Carrier(name=name, stratum=stratum)

        if self.try_consume("化"):
            name = self.read_q()
            body_dyn: FormalTerm | None = None
            if self.try_consume("（"):
                body_dyn = self.parse_term()
                self.consume("）")
            return Dyn(name=name, body=body_dyn)

        if self.try_consume("商"):
            self.consume("〔")
            proj = self.read_q()
            blind = True
            if self.try_consume("｜"):
                self.consume("未明盲区")
                blind = False
            self.consume("〕")
            if self.try_consume("："):
                body = self.parse_clause()
            else:
                self.consume("（")
                body = self.parse_clause()
                self.consume("）")
            return Quot(projection=proj, body=body, blindness_declared=blind)

        if self.try_consume("核"):
            self.consume("〔")
            mode = self.read_q()
            self.consume("〕")
            self.consume("（")
            body = self.parse_term()
            self.consume("）")
            return Fixpoint(mode=mode, body=body)

        if self.try_consume("必"):
            if self.try_consume("〔依"):
                rel = self.parse_clause()
                self.consume("〕")
                self.consume("：")
                body = self.parse_clause()
                return Box(rel=rel, body=body)
            self.consume("（")
            rel = self.parse_term()
            self.consume("；")
            body = self.parse_term()
            self.consume("）")
            return Box(rel=rel, body=body)

        if self.try_consume("返"):
            horizon = 1
            if self.try_consume("〔"):
                self.consume("步=")
                horizon = self.read_int()
                self.consume("〕")
            if self.try_consume("："):
                body = self.parse_clause()
            else:
                self.consume("（")
                body = self.parse_clause()
                self.consume("）")
            return OpenFuture(body=body, horizon=horizon)

        if self.try_consume("升"):
            self.consume("〔")
            label = self.read_q()
            self.consume("〕")
            self.consume("（")
            body = self.parse_term()
            self.consume("）")
            return MetaLift(label=label, body=body)

        if self.try_consume("位"):
            self.consume("〔")
            ctx = self.read_q()
            self.consume("〕")
            self.consume("（")
            body = self.parse_term()
            self.consume("）")
            return ContextIndex(context=ctx, body=body)

        snippet = self.text[self.pos : self.pos + 24]
        raise ChineseCodecError(f"Unknown Formal Chinese term near `{snippet}`")

    def _read_bracket_term_list(self) -> tuple[FormalTerm, ...]:
        self.consume("〔")
        items: list[FormalTerm] = []
        if not self.try_consume("〕"):
            items.append(self.parse_term())
            while self.try_consume("；"):
                items.append(self.parse_term())
            self.consume("〕")
        return tuple(items)


def _parse_fw_clause(cur: _Cursor, tag_zh: str, fw_id: str) -> FirewallClause:
    cur.consume(tag_zh)
    cur.consume("〔")
    if cur.try_consume("护持"):
        enforced = True
    elif cur.try_consume("未护"):
        enforced = False
    else:
        raise ChineseCodecError(f"Invalid firewall enforcement flag in {tag_zh}")
    cur.consume("｜")
    if cur.try_consume("有限窗="):
        horizon: int | None = cur.read_int()
    elif cur.try_consume("无界"):
        horizon = None
    else:
        raise ChineseCodecError(f"Invalid firewall horizon in {tag_zh}")
    cur.consume("｜")
    if cur.try_consume("元否"):
        meta_denial = True
    elif cur.try_consume("直述"):
        meta_denial = False
    else:
        raise ChineseCodecError(f"Invalid firewall meta_denial flag in {tag_zh}")
    cur.consume("〕")
    stmt = cur.read_q()
    return FirewallClause(
        firewall=fw_id,
        statement_zh=stmt,
        enforced=enforced,
        meta_denial=meta_denial,
        horizon=horizon,
    )


def parse_term(text: str) -> FormalTerm:
    """Parse a standalone Formal Chinese term string."""
    cur = _Cursor(text)
    term = cur.parse_term()
    if not cur.eof():
        snippet = cur.text[cur.pos : cur.pos + 24]
        raise ChineseCodecError(f"Trailing tokens in term near `{snippet}`")
    return term


def parse_chinese(text: str) -> FormalChineseDoc:
    """Parse a full Formal Chinese `【契证 · ...】` document losslessly."""
    cur = _Cursor(text)
    title_zh = cur.read_header_title()

    cur.consume("【编号】")
    doc_id = cur.read_q()

    cur.consume("【类别】")
    if cur.try_consume("映射契证"):
        doc_class = DocClass.CLASS_1_MAPPED.value
    elif cur.try_consume("照妖镜诊断"):
        doc_class = DocClass.CLASS_2_XRAY.value
    else:
        raise ChineseCodecError("Expected `映射契证` or `照妖镜诊断` after `【类别】`")

    cur.consume("【层】")
    stratum = cur.read_q()

    source_ref = ""
    if cur.try_consume("【出处】"):
        source_ref = cur.read_q()

    notes_zh = ""
    if cur.try_consume("【说明】"):
        notes_zh = cur.read_q()

    if cur.try_consume("【令】"):
        while not cur.peek_str("【前提】"):
            cur.consume("令")
            bname = cur.read_binding_name()
            cur.consume(":=")
            cur.bindings[bname] = cur.parse_clause()

    cur.consume("【前提】")
    premises: list[FormalTerm] = []
    if not cur.try_consume("（无）"):
        while not cur.peek_str("【正文】"):
            _idx = cur.read_int()
            cur.consume(".")
            premises.append(cur.parse_term())

    cur.consume("【正文】")
    body = cur.parse_term()

    rules: list[ContractRule] = []
    if cur.try_consume("【契约规则】"):
        while cur.try_consume("-"):
            cur.consume("规则")
            rule_id = cur.read_q()
            cur.consume("｜")
            cur.consume("题")
            rule_title = cur.read_q()
            cur.consume("｜")
            cur.consume("道")
            channel = cur.read_q()
            cur.consume("｜")
            cur.consume("人审=")
            req_human = cur.read_bool()
            cur.consume("｜")
            cur.consume("自复=")
            allows_replay = cur.read_bool()
            cur.consume("｜")
            cur.consume("储=")
            reserve = cur.read_opt_frac()
            cur.consume("｜")
            cur.consume("底=")
            floor = cur.read_opt_frac()
            cur.consume("｜")
            cur.consume("耗=")
            draw = cur.read_opt_frac()
            cur.consume("：")
            cur.consume("条件：")
            pre = cur.parse_term()
            cur.consume("动作：")
            act = cur.parse_term()
            cur.consume("后件：")
            post = cur.parse_term()
            rules.append(
                ContractRule(
                    rule_id=rule_id,
                    title_zh=rule_title,
                    channel=channel,
                    precondition=pre,
                    action=act,
                    postcondition=post,
                    reserve=reserve,
                    floor=floor,
                    draw=draw,
                    requires_human_approval=req_human,
                    allows_self_replay=allows_replay,
                )
            )

    fw1 = _parse_fw_clause(cur, "【防火一】", "FW1")
    fw2 = _parse_fw_clause(cur, "【防火二】", "FW2")

    diagnoses: list[XRayDiagnosis] = []
    if cur.try_consume("【照妖镜诊断】"):
        while cur.try_consume("-"):
            matched_tag: XRayTag | None = None
            for tag in XRayTag:
                if cur.try_consume(tag.value):
                    matched_tag = tag
                    break
            if matched_tag is None:
                snippet = cur.text[cur.pos : cur.pos + 24]
                raise ChineseCodecError(f"Expected X-Ray tag near `{snippet}`")
            cur.consume("〔")
            cur.consume("概")
            summary_zh = cur.read_q()
            cur.consume("｜")
            cur.consume("域")
            source_span = cur.read_q()
            cur.consume("｜")
            cur.consume("缺〔")
            missing: list[str] = []
            while not cur.try_consume("〕"):
                missing.append(cur.read_q())
            cur.consume("｜")
            cur.consume("解")
            remediation_zh = cur.read_q()
            cur.consume("〕")
            diagnoses.append(
                XRayDiagnosis(
                    tag=matched_tag,
                    summary_zh=summary_zh,
                    missing_constructs=tuple(missing),
                    source_span=source_span,
                    remediation_zh=remediation_zh,
                )
            )

    if not cur.eof():
        snippet = cur.text[cur.pos : cur.pos + 24]
        raise ChineseCodecError(f"Trailing content after document near `{snippet}`")

    return FormalChineseDoc(
        doc_id=doc_id,
        title_zh=title_zh,
        stratum=stratum,
        doc_class=doc_class,
        premises=tuple(premises),
        body=body,
        rules=tuple(rules),
        firewall1=fw1,
        firewall2=fw2,
        diagnoses=tuple(diagnoses),
        source_ref=source_ref,
        notes_zh=notes_zh,
    )


# ---------------------------------------------------------------------------
# Lean 4 Exporter (`FormalChineseContract.FormalTerm`)
# ---------------------------------------------------------------------------


def _lean_str(s: str) -> str:
    esc = (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{esc}"'


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_sym(symtab: dict[str, int], label: str) -> int:
    idx = symtab.get(label)
    if idx is None:
        idx = len(symtab)
        symtab[label] = idx
    return idx


def _lean_fold_seq(items: tuple[FormalTerm, ...], symtab: dict[str, int], empty_label: str) -> str:
    if not items:
        return f"FormalTerm.carrier {_lean_sym(symtab, empty_label)}"
    acc = export_term_lean4(items[-1], symtab)
    for item in reversed(items[:-1]):
        acc = f"FormalTerm.seq ({export_term_lean4(item, symtab)}) ({acc})"
    return acc


def _lean_list(items: tuple[FormalTerm, ...], symtab: dict[str, int]) -> str:
    if not items:
        return "[]"
    inner = ", ".join(export_term_lean4(i, symtab) for i in items)
    return f"[{inner}]"


def export_term_lean4(term: FormalTerm, symtab: dict[str, int] | None = None) -> str:
    """Emit Lean 4 `FormalChineseContract.FormalTerm` AST expression matching `Syntax.lean`'s 30 constructors."""
    st = symtab if symtab is not None else {}

    if isinstance(term, Carrier):
        cid = _lean_sym(st, f"carrier:{term.stratum}:{term.name}")
        return f"FormalTerm.carrier {cid}"
    if isinstance(term, Dyn):
        did = _lean_sym(st, f"dyn:{term.name}")
        if term.body is None:
            uid = _lean_sym(st, f"dyn_unit:{term.name}")
            return f"FormalTerm.dyn {did} (FormalTerm.carrier {uid})"
        return f"FormalTerm.dyn {did} ({export_term_lean4(term.body, st)})"
    if isinstance(term, Seq):
        return f"FormalTerm.seq ({export_term_lean4(term.first, st)}) ({export_term_lean4(term.second, st)})"
    if isinstance(term, Meet):
        return f"FormalTerm.meet ({export_term_lean4(term.left, st)}) ({export_term_lean4(term.right, st)})"
    if isinstance(term, Quot):
        qid = _lean_sym(st, f"quot:{term.projection}:blind={_lean_bool(term.blindness_declared)}")
        return f"FormalTerm.quot {qid} ({export_term_lean4(term.body, st)})"
    if isinstance(term, Fixpoint):
        _lean_sym(st, f"fixpoint:{term.mode}")
        return f"FormalTerm.fixpoint ({export_term_lean4(term.body, st)})"
    if isinstance(term, Box):
        return (
            f"FormalTerm.modalBox (FormalTerm.seq ({export_term_lean4(term.rel, st)}) "
            f"({export_term_lean4(term.body, st)}))"
        )
    if isinstance(term, OpenFuture):
        _lean_sym(st, f"open_future:horizon={term.horizon}")
        return f"FormalTerm.modalOpenFuture ({export_term_lean4(term.body, st)})"
    if isinstance(term, MetaLift):
        lid = _lean_sym(st, f"meta_lift:{term.label}")
        return f"FormalTerm.metaLift {lid} ({export_term_lean4(term.body, st)})"
    if isinstance(term, ContextIndex):
        cid = _lean_sym(st, f"ctx:{term.context}")
        return f"FormalTerm.contextIndex {cid} ({export_term_lean4(term.body, st)})"
    if isinstance(term, SenseTagged):
        sid = _lean_sym(st, f"sense:{term.glyph}@{term.sense}|{term.tradition}")
        if term.body is None:
            aid = _lean_sym(st, f"sense_atom:{term.glyph}@{term.sense}")
            return f"FormalTerm.senseTagged {sid} (FormalTerm.carrier {aid})"
        return f"FormalTerm.senseTagged {sid} ({export_term_lean4(term.body, st)})"
    if isinstance(term, RolePred):
        rid = _lean_sym(st, f"role:{term.noun}")
        return f"FormalTerm.rolePred {rid} ({export_term_lean4(term.predicate, st)})"
    if isinstance(term, Putative):
        pid = _lean_sym(st, f"putative:{term.verb}")
        return f"FormalTerm.putative {pid} ({export_term_lean4(term.target, st)})"
    if isinstance(term, Causative):
        vid = _lean_sym(st, f"causative:{term.verb}")
        return f"FormalTerm.causative (FormalTerm.carrier {vid}) ({export_term_lean4(term.target, st)})"
    if isinstance(term, DistCross):
        lhs = _lean_fold_seq(term.subjects, st, "dist_cross:empty_subjects")
        rhs = _lean_fold_seq(term.predicates, st, "dist_cross:empty_predicates")
        return f"FormalTerm.distCross ({lhs}) ({rhs})"
    if isinstance(term, DefSchema):
        did = _lean_sym(st, f"def_schema:{term.schema_kind}")
        return (
            f"FormalTerm.defSchema {did} "
            f"(FormalTerm.meet ({export_term_lean4(term.definiendum, st)}) ({export_term_lean4(term.definiens, st)}))"
        )
    if isinstance(term, Exemplar):
        eid = _lean_sym(st, f"exemplar:{term.marker}")
        return (
            f"FormalTerm.exemplar {eid} "
            f"(FormalTerm.seq ({export_term_lean4(term.source, st)}) ({export_term_lean4(term.target, st)}))"
        )
    if isinstance(term, QuotedSpeech):
        sid = _lean_sym(st, f"speech:{term.speaker}->{term.listener}|{term.stance}")
        return f"FormalTerm.quotedSpeech {sid} ({export_term_lean4(term.content, st)})"
    if isinstance(term, TemporalContrast):
        _lean_sym(st, f"temporal:{term.earlier_label}->{term.later_label}")
        return f"FormalTerm.temporalContrast ({export_term_lean4(term.before, st)}) ({export_term_lean4(term.after, st)})"
    if isinstance(term, RhetoricalFlip):
        _lean_sym(st, f"rhetorical:{term.mode}")
        return (
            f"FormalTerm.rhetoricalFlip "
            f"(FormalTerm.seq ({export_term_lean4(term.surface, st)}) ({export_term_lean4(term.intended, st)}))"
        )
    if isinstance(term, LexRank):
        rank_id = _lean_sym(st, f"lex_rank:count={len(term.items)}")
        body = _lean_fold_seq(term.items, st, "lex_rank:empty")
        return f"FormalTerm.lexRank {rank_id} ({body})"
    if isinstance(term, Perspective):
        vid = _lean_sym(st, f"perspective:{term.viewer}")
        return f"FormalTerm.perspective {vid} ({export_term_lean4(term.body, st)})"
    if isinstance(term, RatioCmp):
        lid = _lean_sym(
            st,
            f"ratio_lhs:{term.lhs_label}:{_fmt_frac(term.lhs_num)}/{_fmt_frac(term.lhs_den)} {term.cmp_op}",
        )
        rid = _lean_sym(
            st,
            f"ratio_rhs:{_fmt_frac(term.rhs_num)}/{_fmt_frac(term.rhs_den)}:{term.rhs_label}",
        )
        return f"FormalTerm.ratioCmp {lid} {rid}"
    if isinstance(term, GradedEvidence):
        _lean_sym(
            st,
            f"graded_evidence:h={term.horizon}:w={_fmt_frac(term.weight)}:dir={term.direction}:et={_lean_bool(term.eternal_claimed)}",
        )
        grade_nat = max(0, term.horizon)
        return f"FormalTerm.gradedEvidence {grade_nat} ({export_term_lean4(term.claim, st)})"
    if isinstance(term, ScopeExtend):
        sid = _lean_sym(st, "scope_extend")
        inner = (
            f"FormalTerm.seq ({export_term_lean4(term.source_scope, st)}) "
            f"(FormalTerm.seq ({export_term_lean4(term.target_scope, st)}) ({export_term_lean4(term.relation, st)}))"
        )
        return f"FormalTerm.scopeExtend {sid} ({inner})"
    if isinstance(term, Firewall1Guard):
        _lean_sym(st, f"fw1:{term.monitor}:eternal={_lean_bool(term.eternal_claimed)}")
        horizon_nat = max(0, term.horizon)
        return f"FormalTerm.firewall1Guard {horizon_nat} ({export_term_lean4(term.body, st)})"
    if isinstance(term, Firewall2MetaDenial):
        lid = _lean_sym(st, "fw2_meta_denial")
        return (
            f"FormalTerm.firewall2MetaDenial {lid} "
            f"(FormalTerm.seq ({export_term_lean4(term.law, st)}) ({export_term_lean4(term.target, st)}))"
        )
    if isinstance(term, Firewall2PositiveEntail):
        lid = _lean_sym(st, "fw2_positive_entail")
        return (
            f"FormalTerm.firewall2PositiveEntail {lid} "
            f"(FormalTerm.seq ({export_term_lean4(term.law, st)}) ({export_term_lean4(term.target, st)}))"
        )
    if isinstance(term, SelfReplayRule):
        rid = _lean_sym(st, f"self_replay:{term.source_log}")
        return f"FormalTerm.seq (FormalTerm.selfReplayRule {rid}) ({export_term_lean4(term.body, st)})"
    if isinstance(term, AnchoredRenewalRule):
        aid = _lean_sym(
            st,
            f"anchor:{term.anchor_channel}:res={_fmt_frac(term.reserve)}:flr={_fmt_frac(term.floor)}:drw={_fmt_frac(term.draw)}",
        )
        grounded = (
            term.reserve >= 0
            and term.floor >= 0
            and term.draw >= 0
            and term.reserve >= term.floor + term.draw
            and term.requires_fresh_reread
            and term.revocable
        )
        return (
            f"FormalTerm.seq (FormalTerm.anchoredRenewalRule {aid} {_lean_bool(grounded)}) "
            f"({export_term_lean4(term.body, st)})"
        )
    raise ChineseCodecError(f"Unsupported FormalTerm for Lean 4 export: {type(term).__name__}")


_LEAN_RESERVED_TOKENS = frozenset({
    "sorry", "admit", "axiom", "unsafe", "partial", "opaque", "macro", "macro_rules",
    "syntax", "declare_syntax_cat", "elab", "elab_rules", "run_cmd", "run_meta",
    "initialize", "builtin_initialize", "native_decide", "implemented_by", "extern",
    "private", "theorem", "lemma", "def", "abbrev", "structure", "inductive",
    "instance", "class", "namespace", "section", "end", "open", "import",
})


def _lean_ident(doc_id: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", doc_id).strip("_")
    if not cleaned or cleaned[0].isdigit() or cleaned in _LEAN_RESERVED_TOKENS:
        cleaned = f"doc_{cleaned}"
    return cleaned


def export_lean4(doc: FormalChineseDoc, *, module_header: bool = True) -> str:
    """Emit compile-checked Lean 4 definitions and 0-axiom proofs matching `Syntax.lean` and `ExecutableContract.lean`."""
    ident = _lean_ident(doc.doc_id)
    symtab: dict[str, int] = {}
    premises_expr = _lean_list(doc.premises, symtab)
    body_expr = export_term_lean4(doc.body, symtab)
    sym_entries = ", ".join(f"({idx}, {_lean_str(label)})" for label, idx in symtab.items())
    vrep = verify_doc(doc)

    decls: list[str] = [
        f"-- Auto-generated from `道言·契证` doc `{doc.doc_id}` ({doc.title_zh})",
        f"def {ident}_symbolTable : List (Nat × String) :=",
        f"  [{sym_entries}]",
        "",
        f"def {ident}_premises : List FormalTerm :=",
        f"  {premises_expr}",
        "",
        f"def {ident}_body : FormalTerm :=",
        f"  {body_expr}",
        "",
        f"theorem {ident}_roundtrip :",
        f"    ∀ rest, decodeTokens (encodeTokens {ident}_body ++ rest) = some ({ident}_body, rest) :=",
        f"  fun rest => decode_encode_roundtrip {ident}_body rest",
    ]
    if vrep.ok:
        decls.extend([
            "",
            f"theorem {ident}_verified : verifyTerm {ident}_body = true := rfl",
            "",
            f"theorem {ident}_no_self_replay :",
            f"    ¬ (compiledEffect {ident}_body = ProseEffect.selfReplay) :=",
            "  fun h => by cases h",
        ])

    if not module_header:
        return "\n".join(decls)

    lines: list[str] = [
        "import FormalChineseContract.Syntax",
        "import FormalChineseContract.ExecutableContract",
        "",
        "namespace FormalChineseContract.Generated",
        "open FormalChineseContract",
        "",
        *decls,
        "",
        "end FormalChineseContract.Generated",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CGG5 Reference Lowering (`cgg_reference.py` & `unified_compiler.py` compatible)
# ---------------------------------------------------------------------------

_CGG_STOP = set("()（）[]【】,，:：;；⊓×→˘¬∀∃⟨⟩@ \t\r\n/÷｜「」〔〕＞＝＜≠≤≥")
_CGG_RESERVED = frozenset({
    "若", "则", "与", "且", "而", "非", "逆", "凡", "有",
    "var", "元", "root", "根", "seq", "meet", "prod", "converse",
    "mutual", "Mutual", "相", "guard", "Guard", "护", "restrict", "Restrict", "限",
    "dom", "Dom", "能", "cod", "Cod", "所", "bearer", "Bearer", "者",
    "app", "Role", "施", "class", "Class", "类", "cont", "Cont", "续",
    "closed", "Closed", "闭", "quot", "Quot", "凝化", "reify", "Reify", "物化",
    "unfold", "Unfold", "展开", "lift", "Lift", "递升", "reach", "Reach", "及",
    "box", "Box", "必", "dia", "Dia", "可", "lfp", "Lfp", "始", "gfp", "Gfp", "核",
    "redup", "Redup", "叠", "at", "At", "位", "monitor", "Monitor", "验",
    "offer", "Offer", "愿", "forall", "exists", "imp", "not",
    "self_complete", "SelfComplete", "自全", "eternal_cert", "EternalCert", "永证",
    "clock_gate", "ClockGate", "几", "inf_often", "InfOften", "屡",
    "catalytic_stride", "CatalyticStride", "步步", "fresh_read", "FreshRead", "序读",
    "stale_read", "StaleRead", "陈读", "witness", "Witness", "见证",
    "telescope", "Telescope", "显束", "meta_bundle", "MetaBundle", "合包",
    "live_handle", "LiveHandle", "活柄", "frozen_symbol", "FrozenSymbol", "冻符",
    "fiber", "Fiber", "纤", "role_pred", "RolePred", "名动",
    "putative", "Putative", "意动", "causative", "Causative", "使动",
    "dist_cross", "DistCross", "互文",
})


def _cgg_ident(raw: str, prefix: str = "项") -> str:
    chars: list[str] = []
    for ch in raw:
        if ch in _CGG_STOP:
            chars.append("_")
        elif ch.isalnum() or ch == "_" or ord(ch) >= 128 or ch in ".'-":
            chars.append(ch)
        else:
            chars.append("_")
    out = "".join(chars).strip("_")
    if not out:
        out = f"{prefix}_空"
    elif out[0].isdigit() or out[0] in ".'-":
        out = f"{prefix}_{out}"
    if out in _CGG_RESERVED:
        out = f"{prefix}_{out}"
    return out


def _cgg_ascii_ident(raw: str, prefix: str = "item") -> str:
    out = re.sub(r"[^A-Za-z0-9_]", "_", raw).strip("_")
    if not out or out[0].isdigit():
        out = f"{prefix}_{out}" if out else f"{prefix}_atom"
    if out in _CGG_RESERVED:
        out = f"{prefix}_{out}"
    return out


def _lower_term_to_cgg_surfaces(term: FormalTerm) -> tuple[str, str, dict[str, Any]]:
    """Lower `FormalTerm` to `(zh_surface, ascii_surface, cgg_ast_dict)`."""
    if isinstance(term, Carrier):
        zh_id = _cgg_ident(term.name)
        en_id = _cgg_ascii_ident(term.name, "carrier")
        if term.stratum == "S3":
            return f"愿[1, {zh_id}]", f"offer[1, {en_id}]", {"tag": "offer_node", "args": [1, en_id, False, False]}
        if term.stratum == "S2":
            return f"根[S2]({zh_id})", f"root[S2]({en_id})", {"tag": "root", "args": [en_id, "S2"]}
        return zh_id, en_id, {"tag": "root", "args": [en_id, term.stratum]}

    if isinstance(term, Dyn):
        zh_id = _cgg_ident(term.name, "化")
        en_id = _cgg_ascii_ident(term.name, "dyn")
        if term.body is None:
            return zh_id, en_id, {"tag": "root", "args": [en_id, "S1"]}
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        return f"({zh_id} 而 {bz})", f"seq({en_id}, {ba})", {"tag": "seq", "args": [{"tag": "root", "args": [en_id, "S1"]}, bt]}

    if isinstance(term, Seq):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.first)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.second)
        return f"({z1} 而 {z2})", f"seq({a1}, {a2})", {"tag": "seq", "args": [t1, t2]}

    if isinstance(term, Meet):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.left)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.right)
        return f"({z1} 且 {z2})", f"meet({a1}, {a2})", {"tag": "meet", "args": [t1, t2]}

    if isinstance(term, Quot):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        pz = _cgg_ident(term.projection, "商")
        pa = _cgg_ascii_ident(term.projection, "proj")
        if not term.blindness_declared:
            return (
                f"冻符[{pz}, true]({bz})",
                f"frozen_symbol[{pa}, true]({ba})",
                {"tag": "frozen_symbol", "args": [pa, True, bt]},
            )
        return f"凝化[{pz}]({bz})", f"quot[{pa}]({ba})", {"tag": "quot_pack", "args": [pa, bt]}

    if isinstance(term, Fixpoint):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        if term.mode.lower() in ("lfp", "始"):
            return f"始({bz})", f"lfp({ba})", {"tag": "lfp", "args": [bt]}
        return f"核({bz})", f"gfp({ba})", {"tag": "gfp", "args": [bt]}

    if isinstance(term, Box):
        rz, ra, rt = _lower_term_to_cgg_surfaces(term.rel)
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        return f"必({rz}, {bz})", f"box({ra}, {ba})", {"tag": "box", "args": [rt, bt]}

    if isinstance(term, OpenFuture):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        h = max(1, term.horizon)
        return (
            f"活柄[开放未来, true](验[未来窗, {h}]({bz}))",
            f"live_handle[open_future, true](monitor[future_win, {h}]({ba}))",
            {"tag": "live_handle", "args": ["open_future", True, {"tag": "monitor", "args": ["future_win", h, bt]}]},
        )

    if isinstance(term, MetaLift):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        lz = _cgg_ident(term.label, "升")
        la = _cgg_ascii_ident(term.label, "lift")
        return f"递升({lz}, {bz})", f"lift({la}, {ba})", {"tag": "meta_lift", "args": [{"tag": "root", "args": [la, "S1"]}, bt]}

    if isinstance(term, ContextIndex):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        cz = _cgg_ident(term.context, "位")
        ca = _cgg_ascii_ident(term.context, "ctx")
        return f"位[{cz}]({bz})", f"at[{ca}]({ba})", {"tag": "at_ctx", "args": [ca, bt]}

    if isinstance(term, SenseTagged):
        known_senses = {
            ("止", "Mozi"): ("止@Mozi", "zhi@mozi"),
            ("止", "ZuoZhuan"): ("止@ZuoZhuan", "zhi@zuozhuan"),
            ("若", "Simile"): ("若@Simile", "ruo@simile"),
            ("若", "Cond"): ("若@Cond", "ruo@cond"),
            ("者", "Equational"): ("者@Equational", "zhe@equational"),
            ("者", "Agent"): ("者@Agent", "zhe@agent"),
            ("能", "Agent"): ("能@Agent", "neng@agent"),
            ("能", "Rel"): ("能@Rel", "neng@rel"),
        }
        key = (term.glyph, term.sense)
        if key in known_senses and term.sense != "Cond":
            sz, sa = known_senses[key]
            if term.body is None:
                return sz, sa, {"tag": "sense_app", "args": [sa, []]}
            bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
            return f"{sz}({bz})", f"{sa}({ba})", {"tag": "sense_app", "args": [sa, [bt]]}
        ctx_tag = _cgg_ident(f"{term.glyph}_{term.sense}_{term.tradition}", "义")
        ctx_asc = _cgg_ascii_ident(f"{term.glyph}_{term.sense}_{term.tradition}", "sense")
        if term.body is None:
            return f"位[{ctx_tag}]({_cgg_ident(term.glyph, '字')})", f"at[{ctx_asc}]({_cgg_ascii_ident(term.glyph, 'glyph')})", {"tag": "at_ctx", "args": [ctx_asc, {"tag": "root", "args": [ctx_asc, "S1"]}]}
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        return f"位[{ctx_tag}]({bz})", f"at[{ctx_asc}]({ba})", {"tag": "at_ctx", "args": [ctx_asc, bt]}

    if isinstance(term, RolePred):
        pz, pa, pt = _lower_term_to_cgg_surfaces(term.predicate)
        nz = _cgg_ident(term.noun, "名")
        na = _cgg_ascii_ident(term.noun, "noun")
        return f"名动(({nz} 且 {pz}))", f"role_pred(meet({na}, {pa}))", {"tag": "role_pred", "args": [{"tag": "meet", "args": [{"tag": "root", "args": [na, "S1"]}, pt]}]}

    if isinstance(term, Putative):
        tz, ta, tt = _lower_term_to_cgg_surfaces(term.target)
        vz = _cgg_ident(term.verb, "意")
        va = _cgg_ascii_ident(term.verb, "verb")
        return f"意动({vz}, {tz})", f"putative({va}, {ta})", {"tag": "valence_act", "args": ["putative", {"tag": "root", "args": [va, "S1"]}, tt]}

    if isinstance(term, Causative):
        tz, ta, tt = _lower_term_to_cgg_surfaces(term.target)
        vz = _cgg_ident(term.verb, "使")
        va = _cgg_ascii_ident(term.verb, "verb")
        return f"使动({vz}, {tz})", f"causative({va}, {ta})", {"tag": "valence_act", "args": ["causative", {"tag": "root", "args": [va, "S1"]}, tt]}

    if isinstance(term, DistCross):
        subs_l = [_lower_term_to_cgg_surfaces(s) for s in term.subjects] or [(_cgg_ident("主"), _cgg_ascii_ident("sub"), {"tag": "root", "args": ["sub", "S1"]})]
        preds_l = [_lower_term_to_cgg_surfaces(p) for p in term.predicates] or [(_cgg_ident("谓"), _cgg_ascii_ident("pred"), {"tag": "root", "args": ["pred", "S1"]})]
        sz = ", ".join(x[0] for x in subs_l)
        sa = ", ".join(x[1] for x in subs_l)
        pz = ", ".join(x[0] for x in preds_l)
        pa = ", ".join(x[1] for x in preds_l)
        return (
            f"互文([{sz}], [{pz}])",
            f"dist_cross([{sa}], [{pa}])",
            {"tag": "dist_cross", "args": [[x[2] for x in subs_l], [x[2] for x in preds_l]]},
        )

    if isinstance(term, DefSchema):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.definiendum)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.definiens)
        cz = _cgg_ident(term.schema_kind, "释")
        ca = _cgg_ascii_ident(term.schema_kind, "def")
        return f"位[{cz}](({z1} 且 {z2}))", f"at[{ca}](meet({a1}, {a2}))", {"tag": "at_ctx", "args": [ca, {"tag": "meet", "args": [t1, t2]}]}

    if isinstance(term, Exemplar):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.source)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.target)
        return f"若@Simile(({z1} 与 {z2}))", f"ruo@simile(prod({a1}, {a2}))", {"tag": "sense_app", "args": ["ruo@simile", [{"tag": "prod", "args": [t1, t2]}]]}

    if isinstance(term, QuotedSpeech):
        cz, ca, ct = _lower_term_to_cgg_surfaces(term.content)
        tag_z = _cgg_ident(f"{term.speaker}_{term.listener}_{term.stance}", "言")
        tag_a = _cgg_ascii_ident(f"{term.speaker}_{term.listener}_{term.stance}", "speech")
        return f"位[{tag_z}]({cz})", f"at[{tag_a}]({ca})", {"tag": "at_ctx", "args": [tag_a, ct]}

    if isinstance(term, TemporalContrast):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.before)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.after)
        return f"({z1} 而 {z2})", f"seq({a1}, {a2})", {"tag": "seq", "args": [t1, t2]}

    if isinstance(term, RhetoricalFlip):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.surface)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.intended)
        return f"((非 {z1}) 且 {z2})", f"meet(not({a1}), {a2})", {"tag": "meet", "args": [{"tag": "not", "args": [t1]}, t2]}

    if isinstance(term, LexRank):
        if not term.items:
            return "位[位序](空)", "at[lex_rank](empty)", {"tag": "at_ctx", "args": ["lex_rank", {"tag": "root", "args": ["empty", "S1"]}]}
        lowered = [_lower_term_to_cgg_surfaces(it) for it in term.items]
        acc_z, acc_a, acc_t = lowered[0]
        for iz, ia, it in lowered[1:]:
            acc_z = f"({acc_z} 与 {iz})"
            acc_a = f"prod({acc_a}, {ia})"
            acc_t = {"tag": "prod", "args": [acc_t, it]}
        return f"纤[prod_multi]({acc_z})", f"fiber[prod_multi]({acc_a})", {"tag": "fiber_cast", "args": ["prod_multi", acc_t]}

    if isinstance(term, Perspective):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        vz = _cgg_ident(term.viewer, "视")
        va = _cgg_ascii_ident(term.viewer, "view")
        return f"位[{vz}]({bz})", f"at[{va}]({ba})", {"tag": "at_ctx", "args": [va, bt]}

    if isinstance(term, RatioCmp):
        lz = _cgg_ident(term.lhs_label, "比")
        la = _cgg_ascii_ident(term.lhs_label, "ratio")
        return f"纤[域纤维]({lz})", f"fiber[field_wother]({la})", {"tag": "fiber_cast", "args": ["field_wother", {"tag": "root", "args": [la, "S1"]}]}

    if isinstance(term, GradedEvidence):
        cz, ca, ct = _lower_term_to_cgg_surfaces(term.claim)
        h = max(0, term.horizon)
        dz = _cgg_ident(term.direction, "证")
        da = _cgg_ascii_ident(term.direction, "evid")
        if term.eternal_claimed:
            return f"永证[{dz}, {h}]", f"eternal_cert[{da}, {h}]", {"tag": "eternal_cert", "args": [da, h]}
        return f"验[{dz}, {h}]({cz})", f"monitor[{da}, {h}]({ca})", {"tag": "monitor", "args": [da, h, ct]}

    if isinstance(term, ScopeExtend):
        z1, a1, t1 = _lower_term_to_cgg_surfaces(term.source_scope)
        z2, a2, t2 = _lower_term_to_cgg_surfaces(term.target_scope)
        z3, a3, t3 = _lower_term_to_cgg_surfaces(term.relation)
        return f"(({z1} 而 {z3}) 与 {z2})", f"prod(seq({a1}, {a3}), {a2})", {"tag": "prod", "args": [{"tag": "seq", "args": [t1, t3]}, t2]}

    if isinstance(term, Firewall1Guard):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        mz = _cgg_ident(term.monitor, "监")
        ma = _cgg_ascii_ident(term.monitor, "mon")
        h = max(0, term.horizon)
        if term.eternal_claimed:
            return f"永证[{mz}, {h}]", f"eternal_cert[{ma}, {h}]", {"tag": "eternal_cert", "args": [ma, h]}
        return f"验[{mz}, {h}]({bz})", f"monitor[{ma}, {h}]({ba})", {"tag": "monitor", "args": [ma, h, bt]}

    if isinstance(term, Firewall2MetaDenial):
        lz, la, lt = _lower_term_to_cgg_surfaces(term.law)
        tz, ta, tt = _lower_term_to_cgg_surfaces(term.target)
        # Ensure RHS carries S3 offer marker so polarity-aware CGG5 sees meta-denial!
        return (
            f"非 (若 ({lz}) 则 愿[1, 端])",
            f"not(imp({la}, offer[1, target]))",
            {"tag": "not", "args": [{"tag": "implies", "args": [lt, {"tag": "offer_node", "args": [1, "target", False, False]}]}]},
        )

    if isinstance(term, Firewall2PositiveEntail):
        lz, la, lt = _lower_term_to_cgg_surfaces(term.law)
        tz, ta, tt = _lower_term_to_cgg_surfaces(term.target)
        return (
            f"若 ({lz}) 则 愿[1, 端]",
            f"imp({la}, offer[1, target])",
            {"tag": "implies", "args": [lt, {"tag": "offer_node", "args": [1, "target", False, False]}]},
        )

    if isinstance(term, SelfReplayRule):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        sz = _cgg_ident(term.source_log, "闭环")
        sa = _cgg_ascii_ident(term.source_log, "self_replay")
        return f"冻符[{sz}, true]({bz})", f"frozen_symbol[{sa}, true]({ba})", {"tag": "frozen_symbol", "args": [sa, True, bt]}

    if isinstance(term, AnchoredRenewalRule):
        bz, ba, bt = _lower_term_to_cgg_surfaces(term.body)
        az = _cgg_ident(term.anchor_channel, "锚")
        aa = _cgg_ascii_ident(term.anchor_channel, "anchor")
        wa = "true" if (term.requires_fresh_reread and term.revocable) else "false"
        wb = bool(term.requires_fresh_reread and term.revocable)
        return (
            f"活柄[{az}, {wa}](序读[{az}]({bz}))",
            f"live_handle[{aa}, {wa}](fresh_read[{aa}]({ba}))",
            {"tag": "live_handle", "args": [aa, wb, {"tag": "fresh_read", "args": [aa, bt]}]},
        )

    raise ChineseCodecError(f"Unsupported FormalTerm for CGG5 lowering: {type(term).__name__}")


def lower_to_cgg5_ir(doc: FormalChineseDoc) -> dict[str, Any]:
    """Lower a `FormalChineseDoc` cleanly into a `CGG5`-compatible structured dictionary."""
    zh_surface, ascii_surface, ast_tree = _lower_term_to_cgg_surfaces(doc.body)

    field_constraints: list[dict[str, Any]] = []
    classical_senses: list[dict[str, str]] = []
    obligations: list[str] = ["OBL_FIREWALL1_NO_ETERNAL", "OBL_FIREWALL2_NO_ENTAILS"]
    has_fw2_denial = False
    has_fw2_pos = False
    has_self_replay = False

    all_roots = list(doc.premises) + [doc.body]
    for r in doc.rules:
        all_roots.extend([r.precondition, r.action, r.postcondition])

    for root_term in all_roots:
        for node in walk_terms(root_term):
            if isinstance(node, RatioCmp):
                field_constraints.append({
                    "lhs_label": node.lhs_label,
                    "rhs_label": node.rhs_label,
                    "formula": f"({node.lhs_label}) {node.cmp_op} ({node.rhs_label or 'rhs'})",
                    "lhs_num": _fmt_frac(node.lhs_num),
                    "lhs_den": _fmt_frac(node.lhs_den),
                    "cmp_op": node.cmp_op,
                    "rhs_num": _fmt_frac(node.rhs_num),
                    "rhs_den": _fmt_frac(node.rhs_den),
                    "div_zero": (node.lhs_den == 0 or node.rhs_den == 0),
                })
            elif isinstance(node, SenseTagged):
                classical_senses.append({
                    "glyph": node.glyph,
                    "sense": node.sense,
                    "tradition": node.tradition,
                })
            elif isinstance(node, Quot) and "OBL_QUOTIENT_BLINDNESS" not in obligations:
                obligations.append("OBL_QUOTIENT_BLINDNESS")
            elif isinstance(node, Firewall2MetaDenial):
                has_fw2_denial = True
            elif isinstance(node, Firewall2PositiveEntail):
                has_fw2_pos = True
            elif isinstance(node, SelfReplayRule):
                has_self_replay = True
                if "OBL_SELF_REFIT_LOCK" not in obligations:
                    obligations.append("OBL_SELF_REFIT_LOCK")

    fw2_status = (
        "BLOCKED_S1_TO_S3"
        if has_fw2_pos
        else ("META_DENIAL_PERMITTED" if (has_fw2_denial or doc.firewall2.meta_denial) else "ISOLATED")
    )

    return {
        "schema": "cgg5-formal-chinese-lowering/1",
        "overall_certification": OVERALL_CERTIFICATION,
        "doc_id": doc.doc_id,
        "title_zh": doc.title_zh,
        "stratum": doc.stratum,
        "doc_class": doc.doc_class,
        "cgg_surface_zh": zh_surface,
        "cgg_surface_ascii": ascii_surface,
        "cgg_expr_tree": ast_tree,
        "field_smt_constraints": field_constraints,
        "classical_senses": classical_senses,
        "provenance_channels": [r.channel for r in doc.rules],
        "obligations": obligations,
        "firewall1_status": "ENFORCED_FINITE_ONLY" if doc.firewall1.enforced else "UNENFORCED_VIOLATION",
        "firewall2_status": fw2_status,
        "self_replay_detected": has_self_replay,
        "diagnoses": [
            {
                "tag": d.tag.value,
                "summary_zh": d.summary_zh,
                "missing_constructs": list(d.missing_constructs),
                "source_span": d.source_span,
                "remediation_zh": d.remediation_zh,
            }
            for d in doc.diagnoses
        ],
    }
