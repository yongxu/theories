#!/usr/bin/env python3
"""Mechanically audit all native (.wenz) and general (.gwen) inductive families
against the KERNEL-0 §2.3 descriptive inductive format (IndDesc).

Pure Python 3.11+ standard library only; safe under ``python3 -B -O`` (zero bare
``assert`` statements); zero host-path leaks; deterministic integer-scaled shares.

Scope:
  - All 5 native corpus files under ``wen/wen-native/*.wenz`` (66 inductive families,
    541 laws, 1,097 total declarations).
  - All general Wen corpus files under ``wen/examples/general/**/*.gwen`` (parsed via
    a proper lexer, balanced-delimiter statement splitter, and recursive-descent
    expression parser — never fragile regexes).
  - Exact ``largeElim`` classification matching ``daoli-wen-li/src/inductive.rs`` and
    symbolic universe level algebra matching ``daoli-wen-li/src/level.rs`` (note: Python
    ``level_leq`` raises ``AuditParseError`` beyond ``MAX_SPLIT_PARAMS = 20`` distinct
    ``imax``-RHS parameters, distinct from Lean ``XingDescCheck.maxSplitParams = 12``
    returning ``false`` and Rust ``daoli-wen-li/src/level.rs`` allowing up to 32 subject
    to fuel).
  - Before/after structural & dependency coverage comparison (measures structural
    conformance to ``IndDesc`` plus transitive dependency / ``Fix`` exclusion — NOT full
    Lean type-checking):
      Before (``XingUnifiedMeta``): 0-param, 0-index, non-dependent-field inductives.
      After  (``XingDesc``):        KERNEL-0 §2.3 ``IndDesc`` (dependent params +
                                    dependent indices + dependent fields + field universe
                                    bound + Eq + η, excluding non-conforming / ``Fix`` deps).
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, field
import json
from pathlib import Path
import sys
from typing import Any

SCHEMA_VERSION = "kernel0-inductive-coverage-v1"

WENZ_FILES: tuple[str, ...] = (
    "wen/wen-native/00_c0_bootstrap.wenz",
    "wen/wen-native/01_c1_four_laws.wenz",
    "wen/wen-native/02_c2_emergence_and_genesis.wenz",
    "wen/wen-native/03_c3_compression_and_iso.wenz",
    "wen/wen-native/04_c4_complete_tree.wenz",
)

GWEN_ROOT_REL = "wen/examples/general"
PUBLIC_LIBRARY_GWEN: tuple[str, ...] = ("wen/library/split.gwen",)

ROLE_KIND_LABELS: dict[tuple[str, str], str] = {
    ("体", "透"): "归纳",
    ("体", "藏"): "归纳",
    ("体", "立"): "立",
    ("用", "透"): "定义",
    ("用", "藏"): "封藏",
    ("用", "立"): "立",
    ("律", "藏"): "律",
    ("律", "透"): "律",
    ("律", "立"): "立",
}

MAX_LEVEL_DEPTH = 256
MAX_LEVEL_LIT = 256
# Distinct imax-RHS parameter split cap for Python level_leq (raises AuditParseError above 20;
# Lean XingDescCheck.maxSplitParams = 12 returns false; Rust daoli-wen-li/src/level.rs allows 32
# subject to fuel).
MAX_SPLIT_PARAMS = 20


class AuditParseError(ValueError):
    """Raised on malformed .wenz or .gwen syntax."""


# ============================================================================
# 1. Exact Universe Level Algebra (matching daoli-wen-li/src/level.rs)
# ============================================================================


@dataclass(frozen=True)
class Level:
    """Universe level AST: zero | param | succ | max | imax."""

    kind: str  # "zero", "param", "succ", "max", "imax"
    param: str = ""
    a: Level | None = None
    b: Level | None = None

    @staticmethod
    def zero() -> Level:
        return _LVL_ZERO

    @staticmethod
    def mk_param(name: str) -> Level:
        return Level(kind="param", param=name)

    @staticmethod
    def succ(inner: Level) -> Level:
        return Level(kind="succ", a=inner)

    @staticmethod
    def lit(n: int) -> Level:
        if n < 0 or n > MAX_LEVEL_LIT:
            raise AuditParseError(f"level literal out of range: {n}")
        cur = _LVL_ZERO
        for _ in range(n):
            cur = Level(kind="succ", a=cur)
        return cur

    @staticmethod
    def mk_max(a: Level, b: Level) -> Level:
        return Level(kind="max", a=a, b=b)

    @staticmethod
    def mk_imax(a: Level, b: Level) -> Level:
        return Level(kind="imax", a=a, b=b)

    def params(self) -> set[str]:
        out: set[str] = set()
        stack: list[Level] = [self]
        while stack:
            cur = stack.pop()
            if cur.kind == "param":
                out.add(cur.param)
            elif cur.kind == "succ" and cur.a is not None:
                stack.append(cur.a)
            elif cur.kind in ("max", "imax"):
                if cur.a is not None:
                    stack.append(cur.a)
                if cur.b is not None:
                    stack.append(cur.b)
        return out

    def imax_rhs_params(self) -> set[str]:
        out: set[str] = set()
        stack: list[Level] = [self]
        while stack:
            cur = stack.pop()
            if cur.kind == "succ" and cur.a is not None:
                stack.append(cur.a)
            elif cur.kind == "max":
                if cur.a is not None:
                    stack.append(cur.a)
                if cur.b is not None:
                    stack.append(cur.b)
            elif cur.kind == "imax":
                if cur.b is not None:
                    out |= cur.b.params()
                    stack.append(cur.b)
                if cur.a is not None:
                    stack.append(cur.a)
        return out

    def instantiate(self, subst: dict[str, Level]) -> Level:
        if self.kind == "zero":
            return self
        if self.kind == "param":
            return subst.get(self.param, self)
        if self.kind == "succ" and self.a is not None:
            return Level.succ(self.a.instantiate(subst))
        if self.kind == "max" and self.a is not None and self.b is not None:
            return Level.mk_max(self.a.instantiate(subst), self.b.instantiate(subst))
        if self.kind == "imax" and self.a is not None and self.b is not None:
            return Level.mk_imax(self.a.instantiate(subst), self.b.instantiate(subst))
        return self

    def normalize(self) -> Level:
        if self.kind in ("zero", "param"):
            return self
        if self.kind == "succ" and self.a is not None:
            return Level.succ(self.a.normalize())
        if self.kind == "max" and self.a is not None and self.b is not None:
            a = self.a.normalize()
            b = self.b.normalize()
            if a.kind == "zero" or a == b:
                return b
            if b.kind == "zero":
                return a
            return Level.mk_max(a, b)
        if self.kind == "imax" and self.a is not None and self.b is not None:
            a = self.a.normalize()
            b = self.b.normalize()
            if b.kind == "zero":
                return _LVL_ZERO
            if b.kind == "succ":
                if a.kind == "zero" or a == b:
                    return b
                return Level.mk_max(a, b)
            if a.kind == "zero" or a == b:
                return b
            return Level.mk_imax(a, b)
        return self

    def literal_value(self) -> int | None:
        """Return concrete natural value if this level contains no parameters."""
        if self.params():
            return None
        norm = _eval_level_branch(self, {})
        return norm.c

    def max_succ_depth(self) -> int:
        """Maximum nested ``succ`` depth on any path through this level expression."""
        if self.kind in ("zero", "param"):
            return 0
        if self.kind == "succ" and self.a is not None:
            return 1 + self.a.max_succ_depth()
        if self.kind in ("max", "imax") and self.a is not None and self.b is not None:
            return max(self.a.max_succ_depth(), self.b.max_succ_depth())
        return 0

    def render(self) -> str:
        """Canonical readable string for a level."""
        lit = self.literal_value()
        if lit is not None:
            return str(lit)
        if self.kind == "param":
            return self.param
        if self.kind == "succ" and self.a is not None:
            k = 0
            cur: Level = self
            while cur.kind == "succ" and cur.a is not None:
                k += 1
                cur = cur.a
            inner = cur.render()
            if cur.kind in ("max", "imax"):
                inner = f"({inner})"
            if k == 1:
                return f"succ {inner}"
            return f"succ^{k} {inner}"
        if self.kind in ("max", "imax") and self.a is not None and self.b is not None:
            ra = self.a.render()
            rb = self.b.render()
            if self.a.kind in ("succ", "max", "imax") and self.a.literal_value() is None:
                ra = f"({ra})"
            if self.b.kind in ("succ", "max", "imax") and self.b.literal_value() is None:
                rb = f"({rb})"
            return f"{self.kind} {ra} {rb}"
        return "0"


_LVL_ZERO = Level(kind="zero")


@dataclass(frozen=True)
class _LevelNorm:
    c: int
    ps: tuple[tuple[str, int], ...]

    @staticmethod
    def zero() -> _LevelNorm:
        return _LevelNorm(0, ())

    @staticmethod
    def param(p: str, k: int) -> _LevelNorm:
        return _LevelNorm(k, ((p, k),))

    def is_zero(self) -> bool:
        return self.c == 0 and len(self.ps) == 0

    def succ(self) -> _LevelNorm:
        return _LevelNorm(self.c + 1, tuple((p, k + 1) for p, k in self.ps))

    def join(self, other: _LevelNorm) -> _LevelNorm:
        merged = dict(self.ps)
        for p, k in other.ps:
            if p not in merged or k > merged[p]:
                merged[p] = k
        return _LevelNorm(max(self.c, other.c), tuple(sorted(merged.items())))

    def leq(self, other: _LevelNorm) -> bool:
        if self.c > other.c:
            return False
        other_map = dict(other.ps)
        for p, k in self.ps:
            if p not in other_map or k > other_map[p]:
                return False
        return True


def _eval_level_branch(lvl: Level, pos: dict[str, bool]) -> _LevelNorm:
    if lvl.kind == "zero":
        return _LevelNorm.zero()
    if lvl.kind == "param":
        if lvl.param in pos:
            return _LevelNorm.param(lvl.param, 1) if pos[lvl.param] else _LevelNorm.zero()
        return _LevelNorm.param(lvl.param, 0)
    if lvl.kind == "succ" and lvl.a is not None:
        return _eval_level_branch(lvl.a, pos).succ()
    if lvl.kind == "max" and lvl.a is not None and lvl.b is not None:
        return _eval_level_branch(lvl.a, pos).join(_eval_level_branch(lvl.b, pos))
    if lvl.kind == "imax" and lvl.a is not None and lvl.b is not None:
        vb = _eval_level_branch(lvl.b, pos)
        if vb.is_zero():
            return _LevelNorm.zero()
        return _eval_level_branch(lvl.a, pos).join(vb)
    return _LevelNorm.zero()


def level_leq(a: Level, b: Level) -> bool:
    """Semantic ``a ≤ b`` under all universe parameter assignments.

    Raises ``AuditParseError`` when more than ``MAX_SPLIT_PARAMS`` (20) distinct ``imax``-RHS
    parameters occur (distinct from Lean ``XingDescCheck.maxSplitParams = 12``, which returns
    ``false``, and Rust ``daoli-wen-li/src/level.rs``, which allows up to 32 subject to fuel).
    """
    params = sorted(a.imax_rhs_params() | b.imax_rhs_params())
    if len(params) > MAX_SPLIT_PARAMS:
        raise AuditParseError(
            f"too many imax RHS parameters: {len(params)} > {MAX_SPLIT_PARAMS}"
        )
    for mask in range(1 << len(params)):
        pos = {p: bool((mask >> idx) & 1) for idx, p in enumerate(params)}
        if not _eval_level_branch(a, pos).leq(_eval_level_branch(b, pos)):
            return False
    return True


def level_eq(a: Level, b: Level) -> bool:
    """Exact ``a = b`` under all universe parameter assignments."""
    if a == b:
        return True
    return level_leq(a, b) and level_leq(b, a)


def level_is_always_zero(lvl: Level) -> bool:
    """Exact ``lvl = 0`` under every assignment (guaranteed Prop)."""
    return level_eq(lvl, _LVL_ZERO)


def level_can_be_zero(lvl: Level) -> bool:
    """Exact ``lvl = 0`` under some assignment (all params = 0)."""
    pos = {p: False for p in lvl.params()}
    return _eval_level_branch(lvl, pos).is_zero()


def ast_level_to_level(raw: Any) -> Level:
    """Convert parsed level AST tuple to ``Level``."""
    if isinstance(raw, Level):
        return raw
    if not isinstance(raw, tuple) or not raw:
        raise AuditParseError(f"invalid level AST: {raw!r}")
    if raw[0] == "lvl":
        val = raw[1]
        if val in ("零", "0"):
            return _LVL_ZERO
        if val.isascii() and val.isdigit():
            return Level.lit(int(val))
        return Level.mk_param(val)
    if raw[0] == "lvl_op":
        op = raw[1]
        args = raw[2]
        if op in ("升", "succ") and len(args) == 1:
            return Level.succ(ast_level_to_level(args[0]))
        if op in ("大", "max") and len(args) == 2:
            return Level.mk_max(ast_level_to_level(args[0]), ast_level_to_level(args[1]))
        if op in ("极大", "imax") and len(args) == 2:
            return Level.mk_imax(ast_level_to_level(args[0]), ast_level_to_level(args[1]))
        raise AuditParseError(f"unknown level op {op!r} with {len(args)} args")
    if raw[0] == "lvl_infer":
        # `省阶(...)` / `省型阶(...)` inside .gwen notation expansions: treat as symbolic param
        return Level.mk_param("_inferred")
    raise AuditParseError(f"unexpected level AST node: {raw!r}")


def sort_term_to_level(term: Any) -> Level | None:
    """Return the ``Sort`` level of a sort term, or None if not a literal sort."""
    if not isinstance(term, tuple) or not term:
        return None
    if term[0] == "Prop":
        return _LVL_ZERO
    if term[0] == "Sort":
        kw = term[1]
        inner = ast_level_to_level(term[2])
        if kw in ("型", "Type"):
            return Level.succ(inner)
        if kw in ("界", "Sort"):
            return inner
    return None


# ============================================================================
# 2. Shared Declaration AST
# ============================================================================


@dataclass
class CtorAst:
    name: str
    en_name: str
    fields: list[tuple[str, Any]]
    ret: Any


@dataclass
class DeclAst:
    reach: str
    role: str
    body_kind: str
    kind_label: str
    name: str
    en_name: str
    rec_name: str | None
    rec_en_name: str | None
    univs: list[str]
    walls: list[str]
    params: list[tuple[str, Any]]
    ty: Any
    ctors: list[CtorAst]
    value: Any
    unit_id: str = ""
    file_rel: str = ""
    extra_refs: set[str] = field(default_factory=set)
    has_fix: bool = False


@dataclass
class UnitAst:
    uid: str
    zh_label: str
    en_label: str
    stratum: str | None
    decls: list[DeclAst]
    file_rel: str = ""


# ============================================================================
# 3. Native .wenz S-Expression Parser (matching daoli-wen-skin/src/parser.rs)
# ============================================================================

WENZ_DELIMS = frozenset("()[]:|\";@")


@dataclass(frozen=True)
class WenzToken:
    kind: str
    value: str
    pos: int


def tokenize_wenz(src: str) -> list[WenzToken]:
    """Tokenize .wenz text while stripping `;` line comments and decoding strings."""
    tokens: list[WenzToken] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
            continue
        if c == ";":
            nl = src.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
            continue
        if c in "()[]|@":
            tokens.append(WenzToken(c, c, i))
            i += 1
            continue
        if c == ":":
            if i + 1 < n and src[i + 1] == "=":
                tokens.append(WenzToken(":=", ":=", i))
                i += 2
            else:
                tokens.append(WenzToken(":", ":", i))
                i += 1
            continue
        if c == '"':
            j = i + 1
            buf: list[str] = []
            closed = False
            while j < n:
                ch = src[j]
                if ch == "\\":
                    if j + 1 < n:
                        nxt = src[j + 1]
                        buf.append("\n" if nxt == "n" else ("\t" if nxt == "t" else nxt))
                        j += 2
                    else:
                        j += 1
                elif ch == '"':
                    closed = True
                    j += 1
                    break
                else:
                    buf.append(ch)
                    j += 1
            if not closed:
                raise AuditParseError(f"unterminated .wenz string literal at offset {i}")
            tokens.append(WenzToken("STR", "".join(buf), i))
            i = j
            continue
        j = i
        while j < n and not (src[j].isspace() or src[j] in WENZ_DELIMS):
            j += 1
        tokens.append(WenzToken("ATOM", src[i:j], i))
        i = j
    return tokens


class _WenzParser:
    def __init__(self, toks: list[WenzToken]) -> None:
        self.toks = toks
        self.i = 0

    def peek(self, offset: int = 0) -> WenzToken | None:
        idx = self.i + offset
        return self.toks[idx] if idx < len(self.toks) else None

    def bump(self) -> WenzToken:
        if self.i >= len(self.toks):
            raise AuditParseError("unexpected end of .wenz input")
        tok = self.toks[self.i]
        self.i += 1
        return tok

    def expect(self, kind: str) -> WenzToken:
        tok = self.bump()
        if tok.kind != kind:
            raise AuditParseError(
                f"expected {kind!r}, found {tok.kind!r} ({tok.value!r}) at offset {tok.pos}"
            )
        return tok

    def atom(self) -> str:
        return self.expect("ATOM").value

    def dual(self) -> tuple[str, str]:
        first = self.atom()
        nxt = self.peek()
        if nxt is not None and nxt.kind == "|":
            self.bump()
            second = self.atom()
        else:
            second = first
        return first, second

    def level(self) -> Any:
        tok = self.bump()
        if tok.kind == "ATOM":
            return ("lvl", tok.value)
        if tok.kind == "(":
            op = self.atom()
            args: list[Any] = []
            while True:
                nxt = self.peek()
                if nxt is None:
                    raise AuditParseError("unterminated .wenz level expression")
                if nxt.kind == ")":
                    break
                args.append(self.level())
            self.expect(")")
            return ("lvl_op", op, args)
        raise AuditParseError(f"unexpected .wenz level token {tok.kind!r} at offset {tok.pos}")

    def binders(self) -> list[tuple[str, Any]]:
        self.expect("(")
        out: list[tuple[str, Any]] = []
        while True:
            nxt = self.peek()
            if nxt is None:
                raise AuditParseError("unterminated .wenz binder list")
            if nxt.kind == ")":
                break
            self.expect("[")
            bname = self.atom()
            self.expect(":")
            bty = self.term()
            self.expect("]")
            out.append((bname, bty))
        self.bump()
        return out

    def term(self) -> Any:
        tok = self.bump()
        if tok.kind == "ATOM":
            if tok.value in ("理境", "Prop"):
                return ("Prop",)
            return ("Ident", tok.value)
        if tok.kind == "(":
            res = self.paren_term()
            self.expect(")")
            return res
        raise AuditParseError(f"unexpected .wenz term token {tok.kind!r} at offset {tok.pos}")

    def paren_term(self) -> Any:
        nxt = self.peek()
        if nxt is None:
            raise AuditParseError("unterminated parenthesized .wenz term")
        if nxt.kind == "@":
            self.bump()
            name = self.atom()
            lvls: list[Any] = []
            while True:
                cur = self.peek()
                if cur is None:
                    raise AuditParseError("unterminated @ instantiation")
                if cur.kind == ")":
                    break
                lvls.append(self.level())
            return ("Inst", name, lvls)
        if nxt.kind == "ATOM":
            kw = nxt.value
            if kw in ("型", "Type", "界", "Sort"):
                self.bump()
                return ("Sort", kw, self.level())
            if kw in ("箭", "->"):
                self.bump()
                items: list[Any] = []
                while True:
                    cur = self.peek()
                    if cur is None:
                        raise AuditParseError("unterminated arrow term")
                    if cur.kind == ")":
                        break
                    items.append(self.term())
                return ("Arrow", items)
            if kw in ("全", "forall", "函", "fun"):
                self.bump()
                bs = self.binders()
                body = self.term()
                norm_kw = "全" if kw in ("全", "forall") else "函"
                return ("Bind", norm_kw, bs, body)
            if kw in ("若", "令", "let"):
                self.bump()
                self.expect("[")
                bname = self.atom()
                self.expect(":")
                bty = self.term()
                self.expect(":=")
                val = self.term()
                self.expect("]")
                body = self.term()
                return ("Let", bname, bty, val, body)
            if kw in ("驻", "fix"):
                self.bump()
                self.expect("[")
                bname = self.atom()
                self.expect(":")
                bty = self.term()
                self.expect("]")
                body = self.term()
                return ("Fix", bname, bty, body)
            if kw in ("析", "match"):
                self.bump()
                scrut = self.term()
                self.expect(":")
                motive = self.term()
                arms: list[tuple[str, list[str], Any]] = []
                while True:
                    cur = self.peek()
                    if cur is None:
                        raise AuditParseError("unterminated match term")
                    if cur.kind == ")":
                        break
                    self.expect("[")
                    ctor = self.atom()
                    self.expect("(")
                    arm_binders: list[str] = []
                    while True:
                        ac = self.peek()
                        if ac is None:
                            raise AuditParseError("unterminated match arm binders")
                        if ac.kind == ")":
                            break
                        arm_binders.append(self.atom())
                    self.bump()
                    arrow_tok = self.atom()
                    if arrow_tok != "=>":
                        raise AuditParseError(f"expected '=>', found {arrow_tok!r}")
                    arm_body = self.term()
                    self.expect("]")
                    arms.append((ctor, arm_binders, arm_body))
                return ("Match", scrut, motive, arms)
        head = self.term()
        args: list[Any] = []
        while True:
            cur = self.peek()
            if cur is None:
                raise AuditParseError("unterminated application")
            if cur.kind == ")":
                break
            args.append(self.term())
        if not args:
            return head
        return ("App", head, args)

    def decl(self) -> DeclAst:
        self.expect("(")
        reach = self.atom()
        role = self.atom()
        body_kind = self.atom()
        if (role, body_kind) not in ROLE_KIND_LABELS:
            raise AuditParseError(f"unknown .wenz role/body_kind ({role!r}, {body_kind!r})")
        kind_label = ROLE_KIND_LABELS[(role, body_kind)]
        name, en_name = self.dual()
        rec_name: str | None = None
        rec_en_name: str | None = None
        nxt = self.peek()
        if role == "体" and body_kind != "立" and nxt is not None and nxt.kind == "ATOM":
            rec_name, rec_en_name = self.dual()
        univs: list[str] = []
        if (nxt := self.peek()) is not None and nxt.kind == "[":
            self.bump()
            while True:
                cur = self.peek()
                if cur is None:
                    raise AuditParseError("unterminated universe binder list")
                if cur.kind == "]":
                    break
                univs.append(self.atom())
            self.bump()
        self.expect("(")
        walls: list[str] = []
        while True:
            cur = self.peek()
            if cur is None:
                raise AuditParseError("unterminated wall list")
            if cur.kind == ")":
                break
            walls.append(self.atom())
        self.bump()
        params = self.binders()
        self.expect(":")
        ty = self.term()
        ctors: list[CtorAst] = []
        value: Any = None
        if rec_name is not None:
            while True:
                p0 = self.peek(0)
                p1 = self.peek(1)
                if p0 is not None and p0.kind == "(" and p1 is not None and p1.value in ("构", "ctor"):
                    self.bump()
                    self.bump()
                    cname, cen_name = self.dual()
                    fields = self.binders()
                    self.expect(":")
                    ret = self.term()
                    self.expect(")")
                    ctors.append(CtorAst(name=cname, en_name=cen_name, fields=fields, ret=ret))
                else:
                    break
        elif body_kind != "立":
            self.expect(":=")
            value = self.term()
        self.expect(")")
        d = DeclAst(
            reach=reach,
            role=role,
            body_kind=body_kind,
            kind_label=kind_label,
            name=name,
            en_name=en_name,
            rec_name=rec_name,
            rec_en_name=rec_en_name,
            univs=univs,
            walls=walls,
            params=params,
            ty=ty,
            ctors=ctors,
            value=value,
        )
        d.has_fix = _decl_contains_fix(d)
        return d

    def unit(self) -> UnitAst:
        self.expect("(")
        kw = self.atom()
        if kw != "子":
            raise AuditParseError(f"expected top-level '子', found {kw!r}")
        uid = self.atom()
        zh_label, en_label = uid, uid
        if (nxt := self.peek()) is not None and nxt.kind == "|":
            self.bump()
            zh_label = self.expect("STR").value
            self.expect("|")
            en_label = self.expect("STR").value
        stratum: str | None = None
        p0 = self.peek(0)
        p1 = self.peek(1)
        if p0 is not None and p0.kind == "(" and p1 is not None and p1.value == "格":
            self.bump()
            self.bump()
            stratum = self.atom()
            self.expect(")")
        decls: list[DeclAst] = []
        while True:
            cur = self.peek()
            if cur is None:
                raise AuditParseError(f"unclosed unit {uid}")
            if cur.kind == ")":
                break
            decls.append(self.decl())
        self.bump()
        return UnitAst(uid=uid, zh_label=zh_label, en_label=en_label, stratum=stratum, decls=decls)

    def parse_all(self) -> list[UnitAst]:
        units: list[UnitAst] = []
        while self.i < len(self.toks):
            units.append(self.unit())
        return units


def parse_wenz_units(src: str, file_rel: str = "") -> list[UnitAst]:
    """Parse all top-level ``(子 ...)`` units from a ``.wenz`` source string."""
    units = _WenzParser(tokenize_wenz(src)).parse_all()
    for u in units:
        u.file_rel = file_rel
        for d in u.decls:
            d.unit_id = u.uid
            d.file_rel = file_rel
    return units


def parse_wenz_single_decl(src: str, file_rel: str = "<synthetic>") -> DeclAst:
    """Parse a single ``(出 ...)`` declaration from a ``.wenz`` fragment (for tests)."""
    p = _WenzParser(tokenize_wenz(src))
    d = p.decl()
    if p.i != len(p.toks):
        raise AuditParseError(f"trailing tokens after single .wenz decl at {p.toks[p.i].pos}")
    d.file_rel = file_rel
    return d


# ============================================================================
# 4. General Wen (.gwen) Lexer, Balanced-Delimiter Splitter & Recursive-Descent Parser
#    (matching daoli-wen-skin/src/classical/general/{lexer,parser/*}.rs)
# ============================================================================

STD_NOTATION_PRELUDE = """
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ∨ 〔Q〕 := 分命 〔P〕 〔Q〕。
记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。
记法 中缀 〔a〕 ≤ 〔b〕 := 不逾 〔a〕 〔b〕。
记法 中缀 〔a〕 < 〔b〕 := 严小 〔a〕 〔b〕。
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
"""

GWEN_RESERVED = frozenset(
    {
        "构",
        "ctor",
        "证",
        "证以步",
        "proof",
        "由",
        "by",
        "止",
        "为",
        "in",
        "归",
        "于",
        "名",
        "得",
        "凡",
        "forall",
        "存在",
        "exists",
        "函",
        "fun",
        "置",
        "let",
        "驻",
        "fix",
        "改",
        "change",
        "步证",
        "起",
        "拆",
        "unpack",
        "析",
        "match",
        "换",
        "逆换",
        "展",
        "成",
        "理境",
        "Prop",
        "型",
        "Type",
        "界",
        "Sort",
        "省型",
        "省境",
        "推",
        "apply_rule",
    }
)

GWEN_OPENS_FORM = frozenset(
    {
        "凡",
        "forall",
        "存在",
        "exists",
        "函",
        "fun",
        "置",
        "let",
        "驻",
        "fix",
        "改",
        "change",
        "步证",
        "起",
        "换",
        "逆换",
        "拆",
        "unpack",
    }
)

GWEN_DELIM_CHARS = frozenset("()（）[]{}⟨⟩:：,，、;；。|@\"「」〔〕→↦∀∃λ")


def _is_han(c: str) -> bool:
    cp = ord(c)
    return (
        0x3400 <= cp <= 0x4DBF
        or 0x4E00 <= cp <= 0x9FFF
        or 0xF900 <= cp <= 0xFAFF
        or 0x20000 <= cp <= 0x323AF
    )


def _is_greek(c: str) -> bool:
    cp = ord(c)
    return 0x0370 <= cp <= 0x03FF or 0x1F00 <= cp <= 0x1FFF


def _is_gwen_ident_start(c: str) -> bool:
    return (c.isascii() and c.isalpha()) or c == "_" or _is_han(c) or _is_greek(c)


def _is_gwen_ident_continue(c: str) -> bool:
    cp = ord(c)
    return (
        _is_gwen_ident_start(c)
        or (c.isascii() and c.isdigit())
        or c == "'"
        or (0x2080 <= cp <= 0x2089)
        or (0x2070 <= cp <= 0x2079)
    )


def _is_gwen_delim_or_punct(c: str) -> bool:
    return c.isspace() or c in GWEN_DELIM_CHARS


def _is_gwen_symbolic_char(c: str) -> bool:
    return not _is_gwen_delim_or_punct(c) and not _is_gwen_ident_start(c) and not (c.isascii() and c.isdigit())


@dataclass(frozen=True)
class GenToken:
    kind: str  # IDENT, SYM, NAT, STR, QUOTE, SLOT, LPAREN, RPAREN, LBRACKET, RBRACKET, ...
    value: Any
    start: int
    end: int


def split_gwen_statements(src: str) -> list[tuple[int, str]]:
    """Split a .gwen document into top-level ``。``-terminated statements with balanced delimiters."""
    out: list[tuple[int, str]] = []
    start = 0
    i = 0
    n = len(src)
    paren = bracket = brace = angle = quote_depth = 0
    in_str = False
    while i < n:
        c = src[i]
        if in_str:
            i += 1
            if c == "\\":
                if i < n:
                    i += 1
            elif c == '"':
                in_str = False
            continue
        if quote_depth > 0:
            i += 1
            if c == "「":
                quote_depth += 1
            elif c == "」":
                quote_depth -= 1
            continue
        if src[i : i + 2] in ("//", "--"):
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if c == '"':
            in_str = True
            i += 1
        elif c == "「":
            quote_depth = 1
            i += 1
        elif c in "(（":
            paren += 1
            i += 1
        elif c in ")）":
            if paren == 0:
                raise AuditParseError(f"unmatched closing paren at offset {i}")
            paren -= 1
            i += 1
        elif c == "[":
            bracket += 1
            i += 1
        elif c == "]":
            if bracket == 0:
                raise AuditParseError(f"unmatched closing bracket at offset {i}")
            bracket -= 1
            i += 1
        elif c == "{":
            brace += 1
            i += 1
        elif c == "}":
            if brace == 0:
                raise AuditParseError(f"unmatched closing brace at offset {i}")
            brace -= 1
            i += 1
        elif c == "⟨":
            angle += 1
            i += 1
        elif c == "⟩":
            if angle == 0:
                raise AuditParseError(f"unmatched closing angle at offset {i}")
            angle -= 1
            i += 1
        elif c == "。" and paren == 0 and bracket == 0 and brace == 0 and angle == 0:
            end = i + 1
            raw_slice = src[start:end]
            stripped = raw_slice.strip()
            if stripped:
                lead = len(raw_slice) - len(raw_slice.lstrip())
                out.append((start + lead, stripped))
            i = end
            start = end
        else:
            i += 1
    if in_str or quote_depth != 0 or paren != 0 or bracket != 0 or brace != 0 or angle != 0:
        raise AuditParseError(
            f"unbalanced delimiters in .gwen input (paren={paren}, bracket={bracket}, brace={brace}, angle={angle}, quote={quote_depth}, str={in_str})"
        )
    tail = src[start:].strip()
    if tail:
        tail_toks = lex_gwen(tail, set())
        if tail_toks:
            raise AuditParseError(f"trailing .gwen tokens without terminating '。' at offset {start}")
    return out


_GWEN_SINGLE_CHAR_TOKS: dict[str, str] = {
    "(": "LPAREN",
    "（": "LPAREN",
    ")": "RPAREN",
    "）": "RPAREN",
    "[": "LBRACKET",
    "]": "RBRACKET",
    "{": "LBRACE",
    "}": "RBRACE",
    "⟨": "LANGLE",
    "⟩": "RANGLE",
    ":": "COLON",
    "：": "COLON",
    ",": "COMMA",
    "，": "COMMA",
    "、": "PAUSE",
    ";": "SEMI",
    "；": "SEMI",
    "。": "STOP",
    "|": "PIPE",
    "@": "AT",
    "→": "ARROW",
    "↦": "MAPSTO",
    "∀": "FORALL",
    "∃": "EXISTS",
    "λ": "LAMBDA",
}

_GWEN_TWO_CHAR_SYMS: tuple[str, ...] = (
    "<->",
    "==",
    "!=",
    "<=",
    ">=",
    "++",
    "::",
    "<>",
    "&&",
    "||",
    "**",
)


def lex_gwen(src: str, extra_symbols: set[str]) -> list[GenToken]:
    """Tokenize general Wen (.gwen) source matching ``daoli-wen-skin``'s ``lex_general``."""
    out: list[GenToken] = []
    i = 0
    n = len(src)
    sorted_extra = sorted(
        (s for s in extra_symbols if s and all(_is_gwen_symbolic_char(ch) for ch in s)),
        key=len,
        reverse=True,
    )
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
            continue
        if src[i : i + 2] in ("//", "--"):
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        start = i
        if c == '"':
            i += 1
            buf: list[str] = []
            closed = False
            while i < n:
                ch = src[i]
                i += 1
                if ch == '"':
                    closed = True
                    break
                if ch == "\\":
                    if i >= n:
                        raise AuditParseError(f"incomplete string escape at offset {start}")
                    esc = src[i]
                    i += 1
                    buf.append("\n" if esc == "n" else ("\t" if esc == "t" else esc))
                else:
                    buf.append(ch)
            if not closed:
                raise AuditParseError(f"unclosed string literal at offset {start}")
            out.append(GenToken("STR", "".join(buf), start, i))
            continue
        if c == "「":
            i += 1
            buf = []
            depth = 1
            while i < n:
                ch = src[i]
                i += 1
                if ch == "「":
                    depth += 1
                    buf.append(ch)
                elif ch == "」":
                    depth -= 1
                    if depth == 0:
                        break
                    buf.append(ch)
                else:
                    buf.append(ch)
            if depth != 0:
                raise AuditParseError(f"unclosed corner quote at offset {start}")
            out.append(GenToken("QUOTE", "".join(buf), start, i))
            continue
        if c == "〔":
            i += 1
            buf = []
            closed = False
            while i < n:
                ch = src[i]
                i += 1
                if ch == "〕":
                    closed = True
                    break
                buf.append(ch)
            if not closed:
                raise AuditParseError(f"unclosed slot placeholder at offset {start}")
            out.append(GenToken("SLOT", "".join(buf).strip(), start, i))
            continue
        two = src[i : i + 2]
        if two == ":=":
            i += 2
            out.append(GenToken("ASSIGN", ":=", start, i))
            continue
        if two == "=>":
            i += 2
            out.append(GenToken("FATARROW", "=>", start, i))
            continue
        if two == "->":
            i += 2
            out.append(GenToken("ARROW", "->", start, i))
            continue
        matched_sym: str | None = None
        for sym in sorted_extra:
            if src.startswith(sym, i):
                matched_sym = sym
                break
        if matched_sym is not None:
            i += len(matched_sym)
            out.append(GenToken("SYM", matched_sym, start, i))
            continue
        if c in _GWEN_SINGLE_CHAR_TOKS:
            i += 1
            out.append(GenToken(_GWEN_SINGLE_CHAR_TOKS[c], c, start, i))
            continue
        if c.isascii() and c.isdigit():
            while i < n and src[i].isascii() and src[i].isdigit():
                i += 1
            out.append(GenToken("NAT", int(src[start:i]), start, i))
            continue
        if _is_gwen_ident_start(c):
            i += 1
            while i < n:
                ch = src[i]
                if ch == ".":
                    if i + 1 < n and _is_gwen_ident_start(src[i + 1]):
                        i += 1
                        continue
                    break
                if _is_gwen_ident_continue(ch):
                    i += 1
                else:
                    break
            out.append(GenToken("IDENT", src[start:i], start, i))
            continue
        if _is_gwen_symbolic_char(c):
            if not c.isascii():
                i += 1
                out.append(GenToken("SYM", c, start, i))
            else:
                adv = False
                for pat in _GWEN_TWO_CHAR_SYMS:
                    if src.startswith(pat, i):
                        i += len(pat)
                        out.append(GenToken("SYM", pat, start, i))
                        adv = True
                        break
                if not adv:
                    i += 1
                    out.append(GenToken("SYM", c, start, i))
            continue
        raise AuditParseError(f"unrecognized .gwen char {c!r} at offset {start}")
    return out


@dataclass
class GwenNotationEnv:
    prefix_ops: dict[str, set[str]] = field(default_factory=dict)
    infix_ops: dict[str, set[str]] = field(default_factory=dict)
    postfix_ops: dict[str, set[str]] = field(default_factory=dict)
    prefix_head: dict[str, str | None] = field(default_factory=dict)
    infix_head: dict[str, str | None] = field(default_factory=dict)
    postfix_head: dict[str, str | None] = field(default_factory=dict)
    mixfix_lit_refs: dict[str, set[str]] = field(default_factory=dict)
    # Leading literal -> (separator_literal, kind, has_typed_slot, default_ty_ast)
    # where kind in {"forall", "exists", "not_exists", "lambda"}.
    binder_mixfix: dict[str, tuple[str, str, bool, Any]] = field(default_factory=dict)
    extra_symbols: set[str] = field(default_factory=set)

    def register_op(self, fixity: str, sym: str, rhs_refs: set[str], rhs_head: str | None) -> None:
        self.extra_symbols.add(sym)
        if fixity == "prefix":
            self.prefix_ops[sym] = set(rhs_refs)
            self.prefix_head[sym] = rhs_head
        elif fixity == "infix":
            self.infix_ops[sym] = set(rhs_refs)
            self.infix_head[sym] = rhs_head
        elif fixity == "postfix":
            self.postfix_ops[sym] = set(rhs_refs)
            self.postfix_head[sym] = rhs_head

    def register_mixfix(self, lits: list[str], rhs_refs: set[str]) -> None:
        for lit in lits:
            if lit:
                self.mixfix_lit_refs.setdefault(lit, set()).update(rhs_refs)


def _extract_rhs_refs_and_head(toks: list[GenToken], notations: GwenNotationEnv) -> tuple[set[str], str | None]:
    """Extract referenced global symbol names and outermost head from a notation RHS."""
    refs: set[str] = set()
    head: str | None = None
    i = 0
    n = len(toks)
    while i < n:
        tk = toks[i]
        if tk.kind == "AT" and i + 1 < n and toks[i + 1].kind == "IDENT":
            sym = toks[i + 1].value
            refs.add(sym)
            if head is None:
                head = sym
            i += 2
            continue
        if tk.kind == "EXISTS":
            refs.add("有")
            if head is None:
                head = "有"
        elif tk.kind == "IDENT":
            w = tk.value
            if w in ("存在", "exists"):
                refs.add("有")
                if head is None:
                    head = "有"
            elif w in ("展", "换", "逆换", "步证", "起"):
                refs.add("同")
            elif w not in GWEN_RESERVED and w not in ("零", "升", "大", "极大", "省阶", "省型阶"):
                refs.add(w)
                if head is None:
                    head = w
                if w in notations.prefix_ops:
                    refs |= notations.prefix_ops[w]
                if w in notations.infix_ops:
                    refs |= notations.infix_ops[w]
                if w in notations.postfix_ops:
                    refs |= notations.postfix_ops[w]
        elif tk.kind == "SYM":
            s = tk.value
            if s in notations.infix_ops:
                refs |= notations.infix_ops[s]
                if head is None:
                    head = notations.infix_head.get(s)
            if s in notations.prefix_ops:
                refs |= notations.prefix_ops[s]
                if head is None:
                    head = notations.prefix_head.get(s)
            if s in notations.postfix_ops:
                refs |= notations.postfix_ops[s]
                if head is None:
                    head = notations.postfix_head.get(s)
        elif tk.kind == "NAT":
            refs.add("数")
        i += 1
    return refs, head


class _GwenStmtParser:
    """Recursive-descent parser for a single tokenized .gwen statement."""

    def __init__(self, toks: list[GenToken], notations: GwenNotationEnv, active_univs: list[str] | None = None) -> None:
        self.toks = toks
        self.i = 0
        self.notations = notations
        self.active_univs: list[str] = list(active_univs or [])

    def peek(self, offset: int = 0) -> GenToken | None:
        idx = self.i + offset
        return self.toks[idx] if idx < len(self.toks) else None

    def at(self, kind: str) -> bool:
        tk = self.peek()
        return tk is not None and tk.kind == kind

    def at_ident(self, word: str) -> bool:
        tk = self.peek()
        return tk is not None and tk.kind == "IDENT" and tk.value == word

    def eat(self, kind: str) -> bool:
        if self.at(kind):
            self.i += 1
            return True
        return False

    def eat_ident(self, word: str) -> bool:
        if self.at_ident(word):
            self.i += 1
            return True
        return False

    def bump(self) -> GenToken:
        if self.i >= len(self.toks):
            raise AuditParseError("unexpected end of .gwen statement")
        tk = self.toks[self.i]
        self.i += 1
        return tk

    def expect(self, kind: str) -> GenToken:
        tk = self.bump()
        if tk.kind != kind:
            raise AuditParseError(
                f"expected .gwen token {kind}, got {tk.kind} ({tk.value!r}) at offset {tk.start}"
            )
        return tk

    def expect_ident(self) -> str:
        return self.expect("IDENT").value

    def parse_dual_name(self) -> tuple[str, str]:
        first = self.expect_ident()
        if self.eat("PIPE"):
            second = self.expect_ident()
            return first, second
        return first, first

    def parse_optional_univs(self) -> list[str]:
        univs: list[str] = []
        if self.eat_ident("设阶") or self.eat_ident("univ"):
            if self.eat("LBRACKET"):
                while not self.at("RBRACKET"):
                    univs.append(self.expect_ident())
                    self.eat("COMMA")
                    self.eat("PAUSE")
                self.expect("RBRACKET")
            else:
                while True:
                    tk = self.peek()
                    if tk is None or tk.kind != "IDENT":
                        break
                    if tk.value in ("壁", "wall", "归", "rec", "构", "ctor"):
                        break
                    univs.append(self.expect_ident())
                    if not (self.eat("PAUSE") or self.eat("COMMA")):
                        nxt = self.peek()
                        if nxt is None or nxt.kind in ("LPAREN", "LBRACKET", "LBRACE", "COLON", "ASSIGN"):
                            break
        return univs

    def parse_optional_walls(self) -> list[str]:
        wall_map = {
            "理": "理",
            "li": "理",
            "验": "验",
            "yan": "验",
            "愿": "愿",
            "yuan": "愿",
            "闻": "闻",
            "wen": "闻",
            "运": "运",
            "yun": "运",
        }
        walls: list[str] = []
        if self.eat_ident("壁") or self.eat_ident("wall"):
            grouped = self.eat("LPAREN")
            while True:
                tk = self.peek()
                if tk is not None and tk.kind == "IDENT" and tk.value in wall_map:
                    walls.append(wall_map[tk.value])
                    self.i += 1
                    self.eat("PAUSE")
                    self.eat("COMMA")
                else:
                    break
            if grouped:
                self.expect("RPAREN")
        if not walls:
            walls.append("理")
        return walls

    def looks_like_binder_group(self, open_k: str, close_k: str) -> bool:
        if not self.at(open_k):
            return False
        j = self.i + 1
        count = 0
        while j < len(self.toks):
            tk = self.toks[j]
            if tk.kind == "IDENT":
                if (
                    count == 0
                    and tk.value in GWEN_OPENS_FORM
                    and not (j + 1 < len(self.toks) and self.toks[j + 1].kind == "COLON")
                ):
                    return False
                count += 1
                j += 1
            elif tk.kind in ("PAUSE", "COMMA"):
                j += 1
            elif tk.kind == "COLON" and count > 0:
                depth = 1
                k = j + 1
                while k < len(self.toks):
                    t2 = self.toks[k]
                    if t2.kind == open_k:
                        depth += 1
                    elif t2.kind == close_k:
                        depth -= 1
                        if depth == 0:
                            return True
                    k += 1
                return False
            else:
                return False
        return False

    def parse_binder_group_inner(self, close_k: str) -> list[tuple[str, Any]]:
        names: list[str] = []
        while self.at("IDENT"):
            names.append(self.expect_ident())
            if self.eat("COMMA") or self.eat("PAUSE"):
                if not self.at("IDENT"):
                    raise AuditParseError("trailing separator in .gwen binder group")
        if not names:
            raise AuditParseError("empty .gwen binder group")
        self.expect("COLON")
        ty = self.parse_expr(stop_kinds=frozenset({close_k}))
        self.expect(close_k)
        return [(nm, ty) for nm in names]

    def parse_param_list(self) -> list[tuple[str, Any]]:
        out: list[tuple[str, Any]] = []
        while True:
            if self.at("LPAREN") and self.looks_like_binder_group("LPAREN", "RPAREN"):
                self.i += 1
                out.extend(self.parse_binder_group_inner("RPAREN"))
            elif self.at("LBRACE") and self.looks_like_binder_group("LBRACE", "RBRACE"):
                self.i += 1
                out.extend(self.parse_binder_group_inner("RBRACE"))
            elif self.at("LBRACKET") and self.looks_like_binder_group("LBRACKET", "RBRACKET"):
                self.i += 1
                out.extend(self.parse_binder_group_inner("RBRACKET"))
            else:
                break
        return out

    def parse_quant_binders(self) -> list[tuple[str, Any]]:
        out = self.parse_param_list()
        if not out:
            # Untyped binders followed by comma: `∀ x y, body`
            j = self.i
            names: list[str] = []
            while j < len(self.toks) and self.toks[j].kind == "IDENT" and self.toks[j].value not in GWEN_RESERVED:
                names.append(self.toks[j].value)
                j += 1
            if names and j < len(self.toks) and self.toks[j].kind == "COMMA":
                self.i = j
                return [(nm, ("Omitted",)) for nm in names]
        return out

    def parse_level(self) -> Any:
        if self.eat_ident("省阶") or self.eat_ident("省型阶"):
            self.expect("LPAREN")
            inner = self.parse_expr(stop_kinds=frozenset({"RPAREN"}))
            self.expect("RPAREN")
            return ("lvl_infer", inner)
        tk = self.peek()
        if tk is None:
            raise AuditParseError("unexpected EOF in .gwen level")
        if tk.kind == "NAT":
            self.i += 1
            return ("lvl", str(tk.value))
        if tk.kind == "IDENT":
            self.i += 1
            return ("lvl", tk.value)
        if tk.kind == "LPAREN":
            self.i += 1
            op = self.expect_ident()
            if op in ("升", "succ"):
                a = self.parse_level()
                self.expect("RPAREN")
                return ("lvl_op", op, [a])
            if op in ("大", "max", "极大", "imax"):
                a = self.parse_level()
                b = self.parse_level()
                self.expect("RPAREN")
                return ("lvl_op", op, [a, b])
            raise AuditParseError(f"unknown .gwen level op {op!r}")
        raise AuditParseError(f"unexpected .gwen level token {tk.kind} ({tk.value!r})")

    def _at_stop(self, stop_kinds: frozenset[str], stop_idents: frozenset[str]) -> bool:
        tk = self.peek()
        if tk is None:
            return True
        if tk.kind in stop_kinds:
            return True
        if tk.kind == "IDENT" and tk.value in stop_idents:
            return True
        return False

    def _can_start_arg(self, stop_kinds: frozenset[str], stop_idents: frozenset[str]) -> bool:
        if self._at_stop(stop_kinds, stop_idents):
            return False
        tk = self.peek()
        if tk is None:
            return False
        if tk.kind in ("LPAREN", "LANGLE", "NAT"):
            return True
        if tk.kind == "IDENT":
            w = tk.value
            if w in ("理境", "Prop", "型", "Type", "界", "Sort", "成", "省型", "省境", "展"):
                return True
            if w in GWEN_RESERVED:
                return False
            if w in self.notations.infix_ops or w in self.notations.postfix_ops:
                return False
            return True
        return False

    def parse_expr(
        self,
        stop_kinds: frozenset[str] = frozenset({"STOP"}),
        stop_idents: frozenset[str] = frozenset(),
    ) -> Any:
        tk = self.peek()
        if tk is None:
            raise AuditParseError("unexpected EOF in .gwen expression")
        # User-defined binder-slot `句曰` mixfix templates (e.g. `存证 (y : S) 使 P`)
        if tk.kind == "IDENT" and tk.value in self.notations.binder_mixfix:
            sep_lit, kind, has_typed_slot, default_ty = self.notations.binder_mixfix[tk.value]
            self.i += 1
            if has_typed_slot:
                bs = self.parse_param_list()
                if not bs:
                    raise AuditParseError(
                        f"expected binder group after mixfix {tk.value!r} at offset {tk.start}"
                    )
            else:
                bs = self.parse_param_list()
                if not bs:
                    nm = self.expect_ident()
                    bs = [(nm, default_ty)]
            if not self.eat_ident(sep_lit):
                raise AuditParseError(
                    f"expected mixfix separator {sep_lit!r} after {tk.value!r} binders"
                )
            body = self.parse_expr(stop_kinds, stop_idents)
            if kind == "forall":
                return ("Bind", "全", bs, body)
            if kind == "exists":
                return ("Exists", bs, body)
            if kind == "not_exists":
                return ("PrefixOp", "¬", ("Exists", bs, body))
            return ("Bind", "函", bs, body)
        # Quantifiers: ∀ / 凡 / forall
        if tk.kind == "FORALL" or (tk.kind == "IDENT" and tk.value in ("凡", "forall")):
            self.i += 1
            bs = self.parse_quant_binders()
            self.eat("COMMA")
            body = self.parse_expr(stop_kinds, stop_idents)
            return ("Bind", "全", bs, body)
        # Existential: ∃ / 存在 / exists
        if tk.kind == "EXISTS" or (tk.kind == "IDENT" and tk.value in ("存在", "exists")):
            self.i += 1
            bs = self.parse_quant_binders()
            self.eat("COMMA")
            body = self.parse_expr(stop_kinds, stop_idents)
            return ("Exists", bs, body)
        # Lambda: λ / 函 / fun
        if tk.kind == "LAMBDA" or (tk.kind == "IDENT" and tk.value in ("函", "fun")):
            self.i += 1
            bs = self.parse_param_list()
            while self.at("IDENT") and self.peek().value not in GWEN_RESERVED:  # type: ignore[union-attr]
                bs.append((self.expect_ident(), ("Omitted",)))
            if not (self.eat("FATARROW") or self.eat("MAPSTO") or self.eat("COMMA")):
                raise AuditParseError("expected '=>', '↦', or ',' after lambda binders")
            body = self.parse_expr(stop_kinds, stop_idents)
            return ("Bind", "函", bs, body)
        # Fix: 驻 / fix
        if tk.kind == "IDENT" and tk.value in ("驻", "fix"):
            self.i += 1
            bs = self.parse_param_list()
            bname, bty = bs[0] if bs else (self.expect_ident(), ("Omitted",))
            self.eat("FATARROW")
            self.eat("MAPSTO")
            self.eat("COMMA")
            body = self.parse_expr(stop_kinds, stop_idents)
            return ("Fix", bname, bty, body)
        # Let: 置 / let
        if tk.kind == "IDENT" and tk.value in ("置", "let"):
            self.i += 1
            bname = self.expect_ident()
            bty: Any = ("Omitted",)
            if self.eat("COLON"):
                bty = self.parse_expr(frozenset({"ASSIGN", "SEMI", "COMMA"}) | stop_kinds, frozenset({"为", "in"}) | stop_idents)
            if not (self.eat("ASSIGN") or self.eat_ident("为")):
                raise AuditParseError("expected ':=' or '为' in let expression")
            val = self.parse_expr(frozenset({"SEMI", "COMMA"}) | stop_kinds, frozenset({"in"}) | stop_idents)
            self.eat("SEMI")
            self.eat("COMMA")
            self.eat_ident("in")
            body = self.parse_expr(stop_kinds, stop_idents)
            return ("Let", bname, bty, val, body)
        # Dependent binder-then-arrow: `(x : T) → B`
        if (self.at("LPAREN") and self.looks_like_binder_group("LPAREN", "RPAREN")) or (
            self.at("LBRACE") and self.looks_like_binder_group("LBRACE", "RBRACE")
        ):
            save = self.i
            bs = self.parse_param_list()
            if self.eat("ARROW"):
                body = self.parse_expr(stop_kinds, stop_idents)
                return ("Bind", "全", bs, body)
            self.i = save

        return self.parse_arrow_expr(stop_kinds, stop_idents)

    def parse_arrow_expr(self, stop_kinds: frozenset[str], stop_idents: frozenset[str]) -> Any:
        first = self.parse_infix_expr(stop_kinds, stop_idents)
        if not self.eat("ARROW"):
            return first
        doms = [first]
        cod = self.parse_expr(stop_kinds, stop_idents)
        if isinstance(cod, tuple) and cod[0] == "Arrow":
            doms.extend(cod[1][:-1])
            final_cod = cod[1][-1]
            return ("Arrow", doms + [final_cod])
        return ("Arrow", doms + [cod])

    def parse_infix_expr(self, stop_kinds: frozenset[str], stop_idents: frozenset[str]) -> Any:
        lhs = self.parse_prefix_app(stop_kinds, stop_idents)
        while not self._at_stop(stop_kinds, stop_idents):
            tk = self.peek()
            if tk is None:
                break
            op_sym: str | None = None
            if tk.kind == "SYM" and (tk.value in self.notations.infix_ops or tk.value in ("=", "∧", "∨", "↔", "≤", "<", "+", "-", "×", "∘")):
                op_sym = tk.value
            elif tk.kind == "IDENT" and tk.value in self.notations.infix_ops:
                op_sym = tk.value
            if op_sym is None:
                break
            self.i += 1
            rhs = self.parse_prefix_app(stop_kinds, stop_idents)
            lhs = ("BinOp", op_sym, lhs, rhs)
        return lhs

    def parse_prefix_app(self, stop_kinds: frozenset[str], stop_idents: frozenset[str]) -> Any:
        tk = self.peek()
        if tk is not None:
            if (tk.kind == "SYM" and (tk.value in self.notations.prefix_ops or tk.value == "¬")) or (
                tk.kind == "IDENT" and tk.value in self.notations.prefix_ops
            ):
                op_sym = tk.value
                self.i += 1
                arg = self.parse_prefix_app(stop_kinds, stop_idents)
                return ("PrefixOp", op_sym, arg)
        head = self.parse_atom(stop_kinds, stop_idents)
        args: list[Any] = []
        while self._can_start_arg(stop_kinds, stop_idents):
            args.append(self.parse_atom(stop_kinds, stop_idents))
        res = ("App", head, args) if args else head
        while not self._at_stop(stop_kinds, stop_idents):
            nxt = self.peek()
            if nxt is not None and (
                (nxt.kind == "SYM" and nxt.value in self.notations.postfix_ops)
                or (nxt.kind == "IDENT" and nxt.value in self.notations.postfix_ops)
            ):
                op_sym = nxt.value
                self.i += 1
                res = ("PostfixOp", op_sym, res)
            else:
                break
        return res

    def parse_atom(self, stop_kinds: frozenset[str], stop_idents: frozenset[str]) -> Any:
        tk = self.peek()
        if tk is None:
            raise AuditParseError("unexpected EOF in .gwen atom")
        if tk.kind == "LPAREN":
            self.i += 1
            if self.eat("AT"):
                name = self.expect_ident()
                lvls: list[Any] = []
                while not self.at("RPAREN"):
                    lvls.append(self.parse_level())
                self.expect("RPAREN")
                return ("Inst", name, lvls)
            inner = self.parse_expr(stop_kinds=frozenset({"RPAREN"}))
            self.expect("RPAREN")
            return inner
        if tk.kind == "LANGLE":
            self.i += 1
            elems: list[Any] = []
            if not self.at("RANGLE"):
                while True:
                    elems.append(self.parse_expr(stop_kinds=frozenset({"COMMA", "RANGLE"})))
                    if not self.eat("COMMA"):
                        break
            self.expect("RANGLE")
            return ("Construct", elems)
        if tk.kind == "NAT":
            self.i += 1
            return ("NatLit", tk.value)
        if tk.kind == "IDENT":
            w = tk.value
            if w in ("理境", "Prop"):
                self.i += 1
                return ("Prop",)
            if w in ("型", "Type"):
                self.i += 1
                nxt = self.peek()
                if nxt is not None and (
                    nxt.kind in ("NAT", "LPAREN")
                    or (
                        nxt.kind == "IDENT"
                        and (nxt.value in ("零", "省阶", "省型阶") or nxt.value in self.active_univs)
                    )
                ):
                    lvl = self.parse_level()
                else:
                    lvl = ("lvl", "0")
                return ("Sort", "型", lvl)
            if w in ("界", "Sort"):
                self.i += 1
                lvl = self.parse_level()
                return ("Sort", "界", lvl)
            if w in ("省型", "省境"):
                self.i += 1
                self.expect("LPAREN")
                inner = self.parse_expr(stop_kinds=frozenset({"RPAREN"}))
                self.expect("RPAREN")
                return ("InferHelper", w, inner)
            if w == "成" and self.peek(1) is not None and self.peek(1).kind == "LPAREN":  # type: ignore[union-attr]
                self.i += 2
                elems = []
                if not self.at("RPAREN"):
                    while True:
                        elems.append(self.parse_expr(stop_kinds=frozenset({"COMMA", "RPAREN"})))
                        if not self.eat("COMMA"):
                            break
                self.expect("RPAREN")
                return ("Construct", elems)
            self.i += 1
            return ("Ident", w)
        raise AuditParseError(f"unexpected .gwen atom token {tk.kind} ({tk.value!r}) at offset {tk.start}")


def _scan_gwen_tokens_for_refs_and_fix(
    toks: list[GenToken],
    locals_set: set[str],
    notations: GwenNotationEnv,
) -> tuple[set[str], bool]:
    """Scan a token slice of a .gwen declaration (body/type) for global symbol references
    and any ``Fix`` (``驻`` / ``fix``) construct without fragile regexes."""
    refs: set[str] = set()
    has_fix = False
    i = 0
    n = len(toks)
    while i < n:
        tk = toks[i]
        if tk.kind == "AT" and i + 1 < n and toks[i + 1].kind == "IDENT":
            sym = toks[i + 1].value
            if sym not in locals_set:
                refs.add(sym)
            i += 2
            continue
        if tk.kind == "EXISTS":
            refs.add("有")
        elif tk.kind == "NAT":
            refs.add("数")
        elif tk.kind == "IDENT":
            w = tk.value
            if w in ("驻", "fix"):
                has_fix = True
            elif w in ("存在", "exists"):
                refs.add("有")
            elif w in ("展", "换", "逆换", "步证", "起"):
                refs.add("同")
            else:
                if w in notations.mixfix_lit_refs:
                    refs |= notations.mixfix_lit_refs[w]
                if w in notations.prefix_ops:
                    refs |= notations.prefix_ops[w]
                if w in notations.infix_ops:
                    refs |= notations.infix_ops[w]
                if w in notations.postfix_ops:
                    refs |= notations.postfix_ops[w]
                if w not in locals_set and w not in GWEN_RESERVED and w not in ("零", "升", "大", "极大", "省阶", "省型阶"):
                    refs.add(w)
        elif tk.kind == "SYM":
            s = tk.value
            if s in notations.infix_ops:
                refs |= notations.infix_ops[s]
            if s in notations.prefix_ops:
                refs |= notations.prefix_ops[s]
            if s in notations.postfix_ops:
                refs |= notations.postfix_ops[s]
            if s in notations.mixfix_lit_refs:
                refs |= notations.mixfix_lit_refs[s]
        i += 1
    return refs, has_fix


@dataclass
class GwenFileAst:
    file_rel: str
    chapters: list[str]
    imports: list[str]
    inductives: list[DeclAst]
    defs: list[DeclAst]
    theorems: list[DeclAst]
    examples: list[DeclAst]
    states: list[tuple[list[str], str | None, set[str], bool]]
    derived_rules: dict[str, set[str]]
    notations: GwenNotationEnv
    stmt_counts: dict[str, int]


def _apply_notation_stmt(toks: list[GenToken], notations: GwenNotationEnv) -> None:
    """Register a ``记法`` / ``notation`` declaration into ``notations``."""
    # Pattern: 记法 (前缀|中缀|后缀|prefix|infix|postfix) ... := <rhs> 。
    assign_idx = next((idx for idx, t in enumerate(toks) if t.kind == "ASSIGN"), None)
    if assign_idx is None:
        return
    header = toks[1:assign_idx]
    rhs = [t for t in toks[assign_idx + 1 :] if t.kind != "STOP"]
    if not header:
        return
    fix_raw = header[0].value if header[0].kind == "IDENT" else ""
    fix_map = {
        "前缀": "prefix",
        "prefix": "prefix",
        "中缀": "infix",
        "infix": "infix",
        "后缀": "postfix",
        "postfix": "postfix",
    }
    fixity = fix_map.get(fix_raw)
    if fixity is None:
        return
    op_toks = [t for t in header[1:] if t.kind in ("SYM", "IDENT", "QUOTE")]
    if not op_toks:
        return
    sym = str(op_toks[0].value).strip()
    rhs_refs, rhs_head = _extract_rhs_refs_and_head(rhs, notations)
    notations.register_op(fixity, sym, rhs_refs, rhs_head)


def _classify_binder_mixfix_rhs(
    rhs: list[GenToken],
) -> tuple[str, Any] | None:
    """Classify standard binder-slot `句曰` RHS shapes (`∀`, `∃`, `¬ (∃ ...)`, `λ`)."""
    if not rhs:
        return None
    i = 0
    negated = False
    if (rhs[i].kind == "SYM" and rhs[i].value == "¬") or (
        rhs[i].kind == "IDENT" and rhs[i].value in ("非", "Not")
    ):
        negated = True
        i += 1
        while i < len(rhs) and rhs[i].kind == "LPAREN":
            i += 1
    if i >= len(rhs):
        return None
    head = rhs[i]
    kind: str | None = None
    if head.kind == "FORALL" or (head.kind == "IDENT" and head.value in ("凡", "forall")):
        kind = "forall" if not negated else None
    elif head.kind == "EXISTS" or (head.kind == "IDENT" and head.value in ("存在", "exists")):
        kind = "not_exists" if negated else "exists"
    elif head.kind == "LAMBDA" or (head.kind == "IDENT" and head.value in ("函", "fun")):
        kind = "lambda" if not negated else None
    if kind is None:
        return None
    default_ty: Any = ("Omitted",)
    for j in range(i + 1, len(rhs) - 1):
        if rhs[j].kind == "COLON" and rhs[j + 1].kind == "IDENT":
            default_ty = ("Ident", str(rhs[j + 1].value))
            break
    return kind, default_ty


def _apply_mixfix_stmt(toks: list[GenToken], notations: GwenNotationEnv) -> None:
    """Register a ``句曰`` / ``mixfix`` declaration into ``notations``."""
    assign_idx = next((idx for idx, t in enumerate(toks) if t.kind == "ASSIGN"), None)
    if assign_idx is None or len(toks) < 2:
        return
    pat_tok = toks[1]
    rhs = [t for t in toks[assign_idx + 1 :] if t.kind != "STOP"]
    rhs_refs, _ = _extract_rhs_refs_and_head(rhs, notations)
    if pat_tok.kind == "QUOTE":
        pat_toks = lex_gwen(pat_tok.value, notations.extra_symbols)
        lits = [str(t.value) for t in pat_toks if t.kind in ("IDENT", "SYM")]
        notations.register_mixfix(lits, rhs_refs)
        # Binder-slot mixfix shape: `<lead_ident> 〔定 x (: T)?〕 <sep_ident> 〔P〕`
        if (
            len(pat_toks) == 4
            and pat_toks[0].kind == "IDENT"
            and pat_toks[1].kind == "SLOT"
            and pat_toks[2].kind == "IDENT"
            and pat_toks[3].kind == "SLOT"
        ):
            slot_val = str(pat_toks[1].value).strip()
            if slot_val.startswith("定 ") or slot_val.startswith("bind "):
                classified = _classify_binder_mixfix_rhs(rhs)
                if classified is not None:
                    kind, default_ty = classified
                    has_typed = ":" in slot_val or "：" in slot_val
                    notations.binder_mixfix[str(pat_toks[0].value)] = (
                        str(pat_toks[2].value),
                        kind,
                        has_typed,
                        default_ty,
                    )


def _load_std_notations(notations: GwenNotationEnv) -> None:
    for _, stmt_src in split_gwen_statements(STD_NOTATION_PRELUDE):
        toks = lex_gwen(stmt_src, notations.extra_symbols)
        if toks and toks[0].kind == "IDENT" and toks[0].value == "记法":
            _apply_notation_stmt(toks, notations)


def parse_gwen_file(src: str, file_rel: str = "") -> GwenFileAst:
    """Parse an entire ``.gwen`` file accurately using balanced-delimiter splitting,
    exact tokenization, and recursive-descent parsing for all ``立型`` declarations."""
    notations = GwenNotationEnv()
    chapters: list[str] = []
    imports: list[str] = []
    inductives: list[DeclAst] = []
    defs: list[DeclAst] = []
    theorems: list[DeclAst] = []
    examples: list[DeclAst] = []
    states: list[tuple[list[str], str | None, set[str], bool]] = []
    derived_rules: dict[str, set[str]] = {}
    stmt_counts: Counter[str] = Counter()

    for _, stmt_src in split_gwen_statements(src):
        toks = lex_gwen(stmt_src, notations.extra_symbols)
        if not toks:
            continue
        p = _GwenStmtParser(toks, notations)
        reach = "出"
        explicit_body: str | None = None
        while True:
            if p.eat_ident("出") or p.eat_ident("out"):
                reach = "出"
            elif p.eat_ident("内") or p.eat_ident("in"):
                reach = "内"
            elif p.eat_ident("透") or p.eat_ident("shown"):
                explicit_body = "透"
            elif p.eat_ident("藏") or p.eat_ident("hidden"):
                explicit_body = "藏"
            elif p.eat_ident("立") or p.eat_ident("posited"):
                explicit_body = "立"
            else:
                break

        if p.eat_ident("篇") or p.eat_ident("续篇"):
            stmt_counts["篇/续篇"] += 1
            cid = p.expect_ident()
            while p.peek() is not None and p.peek().kind == "SYM" and p.peek().value == "-":  # type: ignore[union-attr]
                p.i += 1
                nxt = p.bump()
                cid += "-" + str(nxt.value)
            chapters.append(cid)
            continue

        if p.eat_ident("引") or p.eat_ident("import"):
            stmt_counts["引"] += 1
            tk = p.bump()
            target = str(tk.value)
            while p.peek() is not None and p.peek().kind == "SYM" and p.peek().value in ("/", "-"):  # type: ignore[union-attr]
                sep = p.bump().value
                nxt = p.bump()
                target += str(sep) + str(nxt.value)
            imports.append(target)
            if target == "通用记法":
                _load_std_notations(notations)
            continue

        if p.eat_ident("记法") or p.eat_ident("notation"):
            stmt_counts["记法"] += 1
            _apply_notation_stmt(toks[p.i - 1 :], notations)
            continue

        if p.eat_ident("句曰") or p.eat_ident("mixfix"):
            stmt_counts["句曰"] += 1
            _apply_mixfix_stmt(toks[p.i - 1 :], notations)
            continue

        if p.eat_ident("定读") or p.eat_ident("precedence"):
            stmt_counts["定读"] += 1
            continue

        if p.eat_ident("推曰") or p.eat_ident("rule"):
            stmt_counts["推曰"] += 1
            rule_name = p.expect_ident()
            rule_refs: set[str] = set()
            if p.eat_ident("依") or p.eat_ident("by"):
                rule_refs.add(p.expect_ident())
            assign_idx = next((idx for idx, t in enumerate(toks[p.i :], start=p.i) if t.kind == "ASSIGN"), None)
            if assign_idx is not None:
                rhs_toks = [t for t in toks[assign_idx + 1 :] if t.kind != "STOP"]
                extra_r, _ = _scan_gwen_tokens_for_refs_and_fix(rhs_toks, set(), notations)
                rule_refs |= extra_r
            derived_rules[rule_name] = rule_refs
            continue

        if p.eat_ident("问读") or p.eat_ident("readings"):
            stmt_counts["问读"] += 1
            continue

        if p.eat_ident("回填核对") or p.eat_ident("fillback"):
            stmt_counts["回填核对"] += 1
            continue

        if p.eat_ident("立型") or p.eat_ident("型曰") or p.eat_ident("inductive"):
            stmt_counts["立型"] += 1
            body_kind = explicit_body or "透"
            name, en_name = p.parse_dual_name()
            if p.eat_ident("归") or p.eat_ident("rec"):
                rec_name, rec_en_name = p.parse_dual_name()
            else:
                rec_name, rec_en_name = f"{name}归", f"{en_name}.rec"
            univs = p.parse_optional_univs()
            p.active_univs = list(univs)
            walls = p.parse_optional_walls()
            params = p.parse_param_list()
            p.expect("COLON")
            arity = p.parse_expr(stop_kinds=frozenset({"STOP", "PIPE"}), stop_idents=frozenset({"构", "ctor"}))
            ctors: list[CtorAst] = []
            while p.eat("PIPE") or p.at_ident("构") or p.at_ident("ctor"):
                p.eat_ident("构")
                p.eat_ident("ctor")
                cname, cen_name = p.parse_dual_name()
                fields = p.parse_param_list()
                p.expect("COLON")
                ret = p.parse_expr(stop_kinds=frozenset({"STOP", "PIPE"}), stop_idents=frozenset({"构", "ctor"}))
                ctors.append(CtorAst(name=cname, en_name=cen_name, fields=fields, ret=ret))
            p.expect("STOP")
            if p.i != len(toks):
                raise AuditParseError(f"trailing tokens in .gwen 立型 {name} ({file_rel})")
            d = DeclAst(
                reach=reach,
                role="体",
                body_kind=body_kind,
                kind_label="归纳",
                name=name,
                en_name=en_name,
                rec_name=rec_name,
                rec_en_name=rec_en_name,
                univs=univs,
                walls=walls,
                params=params,
                ty=arity,
                ctors=ctors,
                value=None,
                unit_id=chapters[-1] if chapters else file_rel,
                file_rel=file_rel,
            )
            d.has_fix = _decl_contains_fix(d)
            inductives.append(d)
            continue

        if (
            p.eat_ident("定义")
            or p.eat_ident("立定")
            or p.eat_ident("def")
            or p.eat_ident("典例")
            or p.eat_ident("inst_def")
            or p.eat_ident("立据")
            or p.eat_ident("立公")
        ):
            head_tok = toks[p.i - 1].value
            is_posited = head_tok in ("立据", "立公") or explicit_body == "立"
            is_inst_def = head_tok in ("典例", "inst_def")
            stmt_counts["立据" if is_posited else ("典例" if is_inst_def else "定义")] += 1
            body_kind = "立" if is_posited else (explicit_body or "透")
            name, en_name = p.parse_dual_name()
            univs = p.parse_optional_univs()
            p.active_univs = list(univs)
            walls = p.parse_optional_walls()
            params_start = p.i
            # Parse parameter binder names safely while avoiding full mixfix parsing on bodies
            param_names: set[str] = set(univs)
            rest_toks = [t for t in toks[params_start:] if t.kind != "STOP"]
            # Extract param binder names before the first top-level `:`
            depth = 0
            colon_pos = None
            for idx_t, t in enumerate(rest_toks):
                if t.kind in ("LPAREN", "LBRACKET", "LBRACE", "LANGLE"):
                    depth += 1
                elif t.kind in ("RPAREN", "RBRACKET", "RBRACE", "RANGLE"):
                    depth = max(0, depth - 1)
                elif t.kind == "COLON" and depth == 0:
                    colon_pos = idx_t
                    break
            # Scan parameter binders for local names (names before `:` inside each group)
            if colon_pos is not None:
                _collect_param_header_names(rest_toks[:colon_pos], param_names)
            refs, has_fix = _scan_gwen_tokens_for_refs_and_fix(rest_toks, param_names, notations)
            d = DeclAst(
                reach=reach,
                role="用",
                body_kind=body_kind,
                kind_label="立" if is_posited else ("封藏" if body_kind == "藏" else "定义"),
                name=name,
                en_name=en_name,
                rec_name=None,
                rec_en_name=None,
                univs=univs,
                walls=walls,
                params=[],
                ty=("OpaqueGwen",),
                ctors=[],
                value=None,
                unit_id=chapters[-1] if chapters else file_rel,
                file_rel=file_rel,
                extra_refs=refs,
                has_fix=has_fix,
            )
            defs.append(d)
            continue

        if p.eat_ident("律曰") or p.eat_ident("立律") or p.eat_ident("theorem") or p.eat_ident("例曰") or p.eat_ident("instance"):
            is_ex = toks[p.i - 1].value in ("例曰", "instance")
            stmt_counts["例曰" if is_ex else "律曰"] += 1
            body_kind = explicit_body or "藏"
            name, en_name = p.parse_dual_name()
            univs = p.parse_optional_univs()
            p.active_univs = list(univs)
            walls = p.parse_optional_walls()
            rest_toks = [t for t in toks[p.i :] if t.kind != "STOP"]
            param_names = set(univs)
            depth = 0
            colon_pos = None
            for idx_t, t in enumerate(rest_toks):
                if t.kind in ("LPAREN", "LBRACKET", "LBRACE", "LANGLE"):
                    depth += 1
                elif t.kind in ("RPAREN", "RBRACKET", "RBRACE", "RANGLE"):
                    depth = max(0, depth - 1)
                elif t.kind == "COLON" and depth == 0:
                    colon_pos = idx_t
                    break
            if colon_pos is not None:
                _collect_param_header_names(rest_toks[:colon_pos], param_names)
            refs, has_fix = _scan_gwen_tokens_for_refs_and_fix(rest_toks, param_names, notations)
            d = DeclAst(
                reach=reach,
                role="律",
                body_kind=body_kind,
                kind_label="例" if is_ex else "律",
                name=name,
                en_name=en_name,
                rec_name=None,
                rec_en_name=None,
                univs=univs,
                walls=walls,
                params=[],
                ty=("OpaqueGwen",),
                ctors=[],
                value=None,
                unit_id=chapters[-1] if chapters else file_rel,
                file_rel=file_rel,
                extra_refs=refs,
                has_fix=has_fix,
            )
            if is_ex:
                examples.append(d)
            else:
                theorems.append(d)
            continue

        if p.eat_ident("设") or p.eat_ident("given"):
            stmt_counts["设"] += 1
            snames: list[str] = [p.expect_ident()]
            while p.eat("PAUSE"):
                snames.append(p.expect_ident())
            src_label: str | None = None
            if p.at("QUOTE") or p.at("STR"):
                src_label = str(p.bump().value)
            p.expect("COLON")
            ty_toks = [t for t in toks[p.i :] if t.kind != "STOP"]
            refs, has_fix = _scan_gwen_tokens_for_refs_and_fix(ty_toks, set(), notations)
            states.append((snames, src_label, refs, has_fix))
            continue

        raise AuditParseError(
            f"unrecognized .gwen statement head {toks[p.i].value!r} in {file_rel} at offset {toks[p.i].start}"
        )

    return GwenFileAst(
        file_rel=file_rel,
        chapters=chapters,
        imports=imports,
        inductives=inductives,
        defs=defs,
        theorems=theorems,
        examples=examples,
        states=states,
        derived_rules=derived_rules,
        notations=notations,
        stmt_counts=dict(sorted(stmt_counts.items())),
    )


def _collect_param_header_names(toks: list[GenToken], out: set[str]) -> None:
    """Collect binder variable names from top-level ``(a b : T)`` / ``{a : T}`` groups."""
    i = 0
    n = len(toks)
    pairs = {"LPAREN": "RPAREN", "LBRACE": "RBRACE", "LBRACKET": "RBRACKET"}
    while i < n:
        if toks[i].kind in pairs:
            open_k = toks[i].kind
            close_k = pairs[open_k]
            j = i + 1
            if open_k == "LBRACE" and j < n and toks[j].kind == "LBRACE":
                j += 1
            group_names: list[str] = []
            while j < n and toks[j].kind in ("IDENT", "COMMA", "PAUSE"):
                if toks[j].kind == "IDENT":
                    group_names.append(toks[j].value)
                j += 1
            if j < n and toks[j].kind == "COLON":
                out.update(group_names)
            depth = 1
            k = i + 1
            while k < n and depth > 0:
                if toks[k].kind == open_k:
                    depth += 1
                elif toks[k].kind == close_k:
                    depth -= 1
                k += 1
            i = k
        else:
            i += 1


# ============================================================================
# 5. Term Traversal, SelfInd Analysis, Sort Inference & KERNEL-0 §2.3 IndDesc Audit
# ============================================================================


def _lookup_depth(scope: list[str], name: str) -> int | None:
    for idx in range(len(scope) - 1, -1, -1):
        if scope[idx] == name:
            return idx
    return None


def _is_self_ref(name: str, self_names: frozenset[str], scope: list[str]) -> bool:
    """Uninstantiated `Ident` resolves locals first, then `SelfInd` (elab.rs:181-189)."""
    return (name in self_names) and (_lookup_depth(scope, name) is None)


def _is_self_inst(name: str, self_names: frozenset[str]) -> bool:
    """Explicit `(@ name ...)` `Inst` bypasses local shadowing and resolves `SelfInd` directly
    (matching `wen/crates/daoli-wen-skin/src/elab.rs:195-210`)."""
    return name in self_names


def _term_contains_fix(term: Any) -> bool:
    if not isinstance(term, tuple) or not term:
        return False
    k = term[0]
    if k == "Fix":
        return True
    if k in ("Prop", "Sort", "Ident", "Inst", "NatLit", "Omitted", "OpaqueGwen"):
        return False
    if k == "Arrow":
        return any(_term_contains_fix(x) for x in term[1])
    if k == "Bind":
        _, _, bs, body = term
        return any(_term_contains_fix(bt) for _, bt in bs) or _term_contains_fix(body)
    if k == "Exists":
        _, bs, body = term
        return any(_term_contains_fix(bt) for _, bt in bs) or _term_contains_fix(body)
    if k == "Let":
        _, _, bt, val, body = term
        return _term_contains_fix(bt) or _term_contains_fix(val) or _term_contains_fix(body)
    if k == "Match":
        _, scrut, motive, arms = term
        return (
            _term_contains_fix(scrut)
            or _term_contains_fix(motive)
            or any(_term_contains_fix(ab) for _, _, ab in arms)
        )
    if k == "App":
        return _term_contains_fix(term[1]) or any(_term_contains_fix(a) for a in term[2])
    if k == "BinOp":
        return _term_contains_fix(term[2]) or _term_contains_fix(term[3])
    if k in ("PrefixOp", "PostfixOp", "InferHelper"):
        return _term_contains_fix(term[2])
    if k == "Construct":
        return any(_term_contains_fix(e) for e in term[1])
    return False


def _decl_contains_fix(decl: DeclAst) -> bool:
    if any(_term_contains_fix(bt) for _, bt in decl.params):
        return True
    if _term_contains_fix(decl.ty):
        return True
    for c in decl.ctors:
        if any(_term_contains_fix(ft) for _, ft in c.fields) or _term_contains_fix(c.ret):
            return True
    if decl.value is not None and _term_contains_fix(decl.value):
        return True
    return False


def mentions_self(term: Any, self_names: frozenset[str], scope: list[str]) -> bool:
    """Return True iff ``term`` syntactically mentions ``SelfInd`` (unshadowed)."""
    if not isinstance(term, tuple) or not term:
        return False
    k = term[0]
    if k in ("Prop", "Sort", "NatLit", "Omitted", "OpaqueGwen"):
        return False
    if k == "Ident":
        return _is_self_ref(term[1], self_names, scope)
    if k == "Inst":
        return _is_self_inst(term[1], self_names)
    if k == "Arrow":
        return any(mentions_self(it, self_names, scope) for it in term[1])
    if k in ("Bind", "Exists"):
        bs = term[2] if k == "Bind" else term[1]
        body = term[3] if k == "Bind" else term[2]
        sc = list(scope)
        for bn, bt in bs:
            if mentions_self(bt, self_names, sc):
                return True
            sc.append(bn)
        return mentions_self(body, self_names, sc)
    if k == "Let":
        _, bn, bt, val, body = term
        return (
            mentions_self(bt, self_names, scope)
            or mentions_self(val, self_names, scope)
            or mentions_self(body, self_names, scope + [bn])
        )
    if k == "Fix":
        _, bn, bt, body = term
        return mentions_self(bt, self_names, scope) or mentions_self(body, self_names, scope + [bn])
    if k == "Match":
        _, scrut, motive, arms = term
        if mentions_self(scrut, self_names, scope) or mentions_self(motive, self_names, scope):
            return True
        return any(mentions_self(abody, self_names, scope + list(ab)) for _, ab, abody in arms)
    if k == "App":
        return mentions_self(term[1], self_names, scope) or any(
            mentions_self(a, self_names, scope) for a in term[2]
        )
    if k == "BinOp":
        return mentions_self(term[2], self_names, scope) or mentions_self(term[3], self_names, scope)
    if k in ("PrefixOp", "PostfixOp", "InferHelper"):
        return mentions_self(term[2], self_names, scope)
    if k == "Construct":
        return any(mentions_self(e, self_names, scope) for e in term[1])
    raise AuditParseError(f"unsupported term node in mentions_self: {k!r}")


def collect_term_free_refs(
    term: Any,
    locals_set: frozenset[str],
    notations: GwenNotationEnv | None = None,
) -> set[str]:
    """Iteratively collect free symbol names referenced in a parsed term."""
    refs: set[str] = set()
    stack: list[tuple[Any, frozenset[str]]] = [(term, locals_set)]
    while stack:
        cur, locs = stack.pop()
        if not isinstance(cur, tuple) or not cur:
            continue
        k = cur[0]
        if k in ("Prop", "Sort", "Omitted", "OpaqueGwen"):
            continue
        if k == "NatLit":
            refs.add("数")
            continue
        if k == "Ident":
            ident = cur[1]
            if ident not in locs:
                refs.add(ident)
            continue
        if k == "Inst":
            # Explicit `(@ name ...)` bypasses local binder shadowing (elab.rs:195).
            refs.add(cur[1])
            continue
        if k == "Arrow":
            for it in cur[1]:
                stack.append((it, locs))
            continue
        if k == "Bind":
            _, _, bs, body = cur
            nl = set(locs)
            for bn, bt in bs:
                stack.append((bt, frozenset(nl)))
                nl.add(bn)
            stack.append((body, frozenset(nl)))
            continue
        if k == "Exists":
            _, bs, body = cur
            refs.add("有")
            nl = set(locs)
            for bn, bt in bs:
                stack.append((bt, frozenset(nl)))
                nl.add(bn)
            stack.append((body, frozenset(nl)))
            continue
        if k == "Let":
            _, bn, bt, val, body = cur
            stack.append((bt, locs))
            stack.append((val, locs))
            stack.append((body, locs | {bn}))
            continue
        if k == "Fix":
            _, bn, bt, body = cur
            stack.append((bt, locs))
            stack.append((body, locs | {bn}))
            continue
        if k == "Match":
            _, scrut, motive, arms = cur
            stack.append((scrut, locs))
            stack.append((motive, locs))
            for ctor, ab, abody in arms:
                refs.add(ctor)
                stack.append((abody, locs | frozenset(ab)))
            continue
        if k == "App":
            stack.append((cur[1], locs))
            for a in cur[2]:
                stack.append((a, locs))
            continue
        if k == "BinOp":
            op = cur[1]
            if notations is not None and op in notations.infix_ops:
                refs |= notations.infix_ops[op]
            elif op == "=":
                refs.add("同")
            elif op in ("∧", "↔"):
                refs.add("合")
            elif op == "∨":
                refs.add("分命")
            elif op == "≤":
                refs.add("不逾")
            elif op == "<":
                refs.add("严小")
            elif op == "+":
                refs.add("数加")
            elif op == "-":
                refs.add("数减")
            elif op == "×":
                refs.add("数乘")
            stack.append((cur[2], locs))
            stack.append((cur[3], locs))
            continue
        if k in ("PrefixOp", "PostfixOp"):
            op = cur[1]
            if notations is not None:
                if k == "PrefixOp" and op in notations.prefix_ops:
                    refs |= notations.prefix_ops[op]
                elif k == "PostfixOp" and op in notations.postfix_ops:
                    refs |= notations.postfix_ops[op]
            elif op == "¬":
                refs.add("非")
            stack.append((cur[2], locs))
            continue
        if k == "InferHelper":
            stack.append((cur[2], locs))
            continue
        if k == "Construct":
            for e in cur[1]:
                stack.append((e, locs))
            continue
        raise AuditParseError(f"unsupported term node in collect_term_free_refs: {k!r}")
    return refs


def collect_term_levels(term: Any) -> list[Level]:
    """Collect every ``Level`` expression occurring inside ``Sort`` or ``Inst`` nodes."""
    out: list[Level] = []
    stack: list[Any] = [term]
    while stack:
        cur = stack.pop()
        if not isinstance(cur, tuple) or not cur:
            continue
        k = cur[0]
        if k == "Prop":
            out.append(_LVL_ZERO)
        elif k == "Sort":
            lvl = sort_term_to_level(cur)
            if lvl is not None:
                out.append(lvl)
        elif k == "Inst":
            for raw_l in cur[2]:
                if isinstance(raw_l, tuple) and raw_l[0] != "lvl_infer":
                    out.append(ast_level_to_level(raw_l))
        elif k == "Arrow":
            stack.extend(cur[1])
        elif k == "Bind":
            for _, bt in cur[2]:
                stack.append(bt)
            stack.append(cur[3])
        elif k == "Exists":
            for _, bt in cur[1]:
                stack.append(bt)
            stack.append(cur[2])
        elif k == "Let":
            stack.extend([cur[2], cur[3], cur[4]])
        elif k == "Fix":
            stack.extend([cur[2], cur[3]])
        elif k == "Match":
            stack.extend([cur[1], cur[2]])
            for _, _, ab in cur[3]:
                stack.append(ab)
        elif k == "App":
            stack.append(cur[1])
            stack.extend(cur[2])
        elif k == "BinOp":
            stack.extend([cur[2], cur[3]])
        elif k in ("PrefixOp", "PostfixOp", "InferHelper"):
            stack.append(cur[2])
        elif k == "Construct":
            stack.extend(cur[1])
    return out


def _flatten_app(term: Any) -> tuple[Any, list[Any]]:
    args: list[Any] = []
    cur = term
    while isinstance(cur, tuple) and cur and cur[0] == "App":
        args = list(cur[2]) + args
        cur = cur[1]
    return cur, args


def _peel_pi_telescope(term: Any) -> tuple[list[tuple[str, Any]], Any]:
    """Peel literal ``Arrow`` and ``Bind('全', ...)`` binders without any reduction."""
    binders: list[tuple[str, Any]] = []
    cur = term
    while isinstance(cur, tuple) and cur:
        if cur[0] == "Arrow":
            items = cur[1]
            for dom in items[:-1]:
                binders.append(("_", dom))
            cur = items[-1]
        elif cur[0] == "Bind" and cur[1] == "全":
            for bn, bt in cur[2]:
                binders.append((bn, bt))
            cur = cur[3]
        else:
            break
    return binders, cur


def _check_self_head(
    head: Any,
    self_names: frozenset[str],
    univs: list[str],
    scope: list[str],
) -> tuple[bool, str | None, str | None]:
    """Verify ``head`` is literally ``SelfInd`` (bare or ``(@ SelfInd u₁ … u_r)`` matching ``univs``)."""
    if not isinstance(head, tuple) or not head:
        return False, "bad_self_head", f"non-term head {head!r}"
    if head[0] == "Ident":
        if _is_self_ref(head[1], self_names, scope):
            return True, None, None
        return False, "bad_self_head", f"head {head[1]!r} is not SelfInd"
    if head[0] == "Inst":
        if not _is_self_inst(head[1], self_names):
            return False, "bad_self_head", f"instantiated head {head[1]!r} is not SelfInd"
        lvls = head[2]
        if len(lvls) != len(univs):
            return (
                False,
                "self_univ_mismatch",
                f"SelfInd universe arity mismatch: got {len(lvls)}, expected {len(univs)}",
            )
        for idx, (raw_l, u_name) in enumerate(zip(lvls, univs)):
            if raw_l != ("lvl", u_name):
                return (
                    False,
                    "self_univ_mismatch",
                    f"SelfInd universe arg #{idx} is {raw_l!r}, expected param {u_name!r}",
                )
        return True, None, None
    return False, "bad_self_head", f"head kind {head[0]!r} is not SelfInd"


def _check_self_app(
    term: Any,
    self_names: frozenset[str],
    univs: list[str],
    p_count: int,
    m_count: int,
    scope: list[str],
    context_label: str,
) -> tuple[bool, list[dict[str, str]], list[Any]]:
    """Verify ``term`` is literally ``SelfInd literal_params retIndices`` with:
      - exact universe params (if ``@``-instantiated),
      - exact arity ``p_count + m_count``,
      - ZERO ``SelfInd`` inside any argument (param or retIndex),
      - ``DE-29`` parameter uniformity: ``args[i]`` is literally parameter variable ``i``
        at scope depth ``i`` (not shadowed, not swapped, not a compound term).
    """
    head, args = _flatten_app(term)
    ok_h, code_h, msg_h = _check_self_head(head, self_names, univs, scope)
    if not ok_h:
        return False, [{"code": code_h or "bad_self_head", "where": context_label, "detail": msg_h or ""}], []
    if len(args) != p_count + m_count:
        code = "rec_field_arity_mismatch" if "rec_field" in context_label else "ctor_return_arity_mismatch"
        return (
            False,
            [
                {
                    "code": code,
                    "where": context_label,
                    "detail": f"expected {p_count} params + {m_count} indices = {p_count + m_count} args, got {len(args)}",
                }
            ],
            [],
        )
    errors: list[dict[str, str]] = []
    # Check SelfInd does not appear in any parameter arg or return index arg
    for idx, arg in enumerate(args):
        if mentions_self(arg, self_names, scope):
            if idx < p_count:
                code = (
                    "self_in_rec_field_param_arg"
                    if "rec_field" in context_label
                    else "self_in_ctor_return_param_arg"
                )
            else:
                code = (
                    "self_in_rec_field_ret_indices"
                    if "rec_field" in context_label
                    else "self_in_ctor_return_indices"
                )
            errors.append(
                {
                    "code": code,
                    "where": context_label,
                    "detail": f"SelfInd occurs in SelfInd argument #{idx}",
                }
            )
    # Check DE-29 parameter uniformity: literal parameter variable i in exact order
    for i in range(p_count):
        arg = args[i]
        is_exact_param = (
            isinstance(arg, tuple)
            and len(arg) == 2
            and arg[0] == "Ident"
            and _lookup_depth(scope, arg[1]) == i
        )
        if not is_exact_param:
            code = (
                "non_uniform_param_in_rec_field"
                if "rec_field" in context_label
                else "non_uniform_param_in_ctor_return"
            )
            errors.append(
                {
                    "code": code,
                    "where": context_label,
                    "detail": f"DE-29 non-uniform parameter #{i}: got {arg!r}, expected parameter {scope[i]!r} at depth {i}",
                }
            )
    if errors:
        return False, errors, []
    return True, [], args[p_count:]


# ----------------------------------------------------------------------------
# Sort / Prop Inference for Exact `largeElim` (`all_prop_fields`)
# ----------------------------------------------------------------------------


@dataclass
class DeclSigInfo:
    """Minimal signature info needed to compute ``sort_of(field_type)`` accurately."""

    univs: list[str]
    param_types: list[Any]
    ty: Any
    transparent_body: Any | None = None


def _build_decl_sig_env(decls: list[DeclAst]) -> dict[str, DeclSigInfo]:
    env: dict[str, DeclSigInfo] = {}
    for d in decls:
        info = DeclSigInfo(
            univs=list(d.univs),
            param_types=[bt for _, bt in d.params],
            ty=d.ty,
            transparent_body=d.value if (d.role == "用" and d.body_kind == "透") else None,
        )
        env[d.name] = info
        if d.en_name != d.name:
            env[d.en_name] = info
    return env


def _infer_sort_level(
    term: Any,
    local_env: dict[str, Any],
    decl_env: dict[str, DeclSigInfo],
    self_names: frozenset[str],
    self_result_lvl: Level,
    notations: GwenNotationEnv | None = None,
    depth: int = 0,
) -> Level | None:
    """Infer the universe ``Level`` of the sort of ``term`` (so ``term : Sort level``).

    Returns ``None`` only when an opaque/unknown external symbol prevents determining the sort.
    """
    if depth > 32 or not isinstance(term, tuple) or not term:
        return None
    k = term[0]
    if k == "Prop":
        return Level.succ(_LVL_ZERO)
    if k == "Sort":
        inner = sort_term_to_level(term)
        return Level.succ(inner) if inner is not None else None
    if k == "Arrow":
        items = term[1]
        cod_lvl = _infer_sort_level(items[-1], local_env, decl_env, self_names, self_result_lvl, notations, depth + 1)
        if cod_lvl is None:
            return None
        acc = cod_lvl
        for dom in reversed(items[:-1]):
            dom_lvl = _infer_sort_level(dom, local_env, decl_env, self_names, self_result_lvl, notations, depth + 1)
            if dom_lvl is None:
                if level_is_always_zero(acc):
                    acc = _LVL_ZERO
                    continue
                return None
            acc = Level.mk_imax(dom_lvl, acc).normalize()
        return acc
    if k == "Bind" and term[1] == "全":
        _, _, bs, body = term
        sub_env = dict(local_env)
        dom_lvls: list[Level | None] = []
        for bn, bt in bs:
            dom_lvls.append(_infer_sort_level(bt, sub_env, decl_env, self_names, self_result_lvl, notations, depth + 1))
            sub_env[bn] = bt
        cod_lvl = _infer_sort_level(body, sub_env, decl_env, self_names, self_result_lvl, notations, depth + 1)
        if cod_lvl is None:
            return None
        acc = cod_lvl
        for dl in reversed(dom_lvls):
            if dl is None:
                if level_is_always_zero(acc):
                    acc = _LVL_ZERO
                    continue
                return None
            acc = Level.mk_imax(dl, acc).normalize()
        return acc
    if k == "Exists":
        # `∃ x, P` elaborates to `有|Exists`, whose sort is `Prop` (Sort 0).
        return _LVL_ZERO
    if k == "Let":
        _, bn, bt, _, body = term
        sub_env = dict(local_env)
        sub_env[bn] = bt
        return _infer_sort_level(body, sub_env, decl_env, self_names, self_result_lvl, notations, depth + 1)
    if k == "BinOp":
        op = term[1]
        head_name = notations.infix_head.get(op) if notations is not None else None
        if head_name is None:
            head_name = {"=": "同", "∧": "合", "∨": "分命", "↔": "合", "≤": "不逾", "<": "严小"}.get(op)
        if head_name in ("同", "合", "分命", "不逾", "严小"):
            return _LVL_ZERO
        if head_name and head_name in decl_env:
            return _result_sort_of_decl(decl_env[head_name], None)
        return None
    if k == "PrefixOp":
        op = term[1]
        head_name = notations.prefix_head.get(op) if notations is not None else None
        if head_name is None and op == "¬":
            head_name = "非"
        if head_name == "非":
            return _LVL_ZERO
        if head_name and head_name in decl_env:
            return _result_sort_of_decl(decl_env[head_name], None)
        return None

    head, args = _flatten_app(term)
    if not isinstance(head, tuple) or not head:
        return None
    if head[0] == "Ident":
        name = head[1]
        if name in local_env:
            ty = local_env[name]
            return _peel_type_for_app_sort(ty, len(args), decl_env, depth + 1)
        if name in self_names:
            return self_result_lvl
        if name in decl_env:
            info = decl_env[name]
            return _result_sort_of_decl(info, None)
    if head[0] == "Inst":
        # Explicit `(@ name ...)` resolves SelfInd / global declarations, never shadowed locals.
        name = head[1]
        lvl_args = [ast_level_to_level(x) for x in head[2]]
        if name in self_names:
            return self_result_lvl
        if name in decl_env:
            info = decl_env[name]
            return _result_sort_of_decl(info, lvl_args)
    return None


def _result_sort_of_decl(info: DeclSigInfo, lvl_args: list[Level] | None) -> Level | None:
    _, sort_term = _peel_pi_telescope(info.ty)
    lvl = sort_term_to_level(sort_term)
    if lvl is None:
        return None
    if lvl_args is not None and len(lvl_args) == len(info.univs):
        subst = dict(zip(info.univs, lvl_args))
        lvl = lvl.instantiate(subst).normalize()
    return lvl


def _peel_type_for_app_sort(
    ty: Any,
    n_args: int,
    decl_env: dict[str, DeclSigInfo],
    depth: int,
) -> Level | None:
    """Given ``f : ty``, peel ``n_args`` arrows/Pis (unfolding transparent type aliases if
    needed, e.g. ``动|Rel S := S → S → Prop``) and return the final ``Sort`` level."""
    if depth > 32:
        return None
    cur = ty
    rem = n_args
    while rem > 0:
        if isinstance(cur, tuple) and cur:
            if cur[0] == "Arrow":
                items = cur[1]
                k = len(items) - 1
                if rem <= k:
                    cur = ("Arrow", items[rem:]) if rem < k else items[-1]
                    rem = 0
                else:
                    rem -= k
                    cur = items[-1]
                continue
            if cur[0] == "Bind" and cur[1] == "全":
                bs = cur[2]
                k = len(bs)
                if rem <= k:
                    cur = ("Bind", "全", bs[rem:], cur[3]) if rem < k else cur[3]
                    rem = 0
                else:
                    rem -= k
                    cur = cur[3]
                continue
            # Unfold transparent type alias like `(@ 动 u) S` -> `S → S → 理境`
            head, hargs = _flatten_app(cur)
            if isinstance(head, tuple) and head and head[0] in ("Ident", "Inst") and head[1] in decl_env:
                info = decl_env[head[1]]
                if info.transparent_body is not None:
                    cur = info.transparent_body
                    continue
        return None
    # Unfold transparent alias at 0 remaining args too if needed
    if isinstance(cur, tuple) and cur:
        s = sort_term_to_level(cur)
        if s is not None:
            return s
        head, _ = _flatten_app(cur)
        if isinstance(head, tuple) and head and head[0] in ("Ident", "Inst") and head[1] in decl_env:
            info = decl_env[head[1]]
            if info.transparent_body is not None:
                return _peel_type_for_app_sort(info.transparent_body, 0, decl_env, depth + 1)
    return sort_term_to_level(cur)


# ----------------------------------------------------------------------------
# Full KERNEL-0 §2.3 IndDesc Audit for One Inductive Declaration
# ----------------------------------------------------------------------------


def audit_inductive_decl(
    decl: DeclAst,
    decl_env: dict[str, DeclSigInfo],
    notations: GwenNotationEnv | None = None,
) -> dict[str, Any]:
    """Mechanically audit one inductive declaration against KERNEL-0 §2.3 ``IndDesc``."""
    self_names = frozenset({decl.name, decl.en_name})
    errors: list[dict[str, str]] = []

    if decl.has_fix or _decl_contains_fix(decl):
        errors.append(
            {
                "code": "fix_in_inductive",
                "where": decl.name,
                "detail": "Fix term occurs inside inductive declaration",
            }
        )

    # 1. Dependent `params` telescope: NO SelfInd in any param domain.
    scope: list[str] = []
    local_types: dict[str, Any] = {}
    params_dependent = False
    for p_idx, (pname, pty) in enumerate(decl.params):
        if mentions_self(pty, self_names, scope):
            errors.append(
                {
                    "code": "self_in_param",
                    "where": f"param[{p_idx}]:{pname}",
                    "detail": f"SelfInd leaks into parameter domain {pname!r}",
                }
            )
        p_refs = collect_term_free_refs(pty, frozenset(), notations)
        if any(prev != "_" and prev in p_refs for prev in scope):
            params_dependent = True
        scope.append(pname)
        local_types[pname] = pty

    # 2. Dependent `indices` telescope + result sort: NO SelfInd in any index domain.
    index_binders, result_sort_term = _peel_pi_telescope(decl.ty)
    idx_scope = list(scope)
    indices_dependent = False
    for i_idx, (iname, ity) in enumerate(index_binders):
        if mentions_self(ity, self_names, idx_scope):
            errors.append(
                {
                    "code": "self_in_index",
                    "where": f"index[{i_idx}]:{iname}",
                    "detail": f"SelfInd leaks into index domain #{i_idx} ({iname!r})",
                }
            )
        i_refs = collect_term_free_refs(ity, frozenset(), notations)
        if any(prev != "_" and prev in i_refs for prev in idx_scope[len(scope) :]):
            indices_dependent = True
        idx_scope.append(iname)

    result_lvl = sort_term_to_level(result_sort_term)
    if result_lvl is None:
        errors.append(
            {
                "code": "bad_arity_sort",
                "where": "arity",
                "detail": f"arity does not end in a literal Sort: {result_sort_term!r}",
            }
        )
        result_lvl = _LVL_ZERO

    can_prop = level_can_be_zero(result_lvl)
    always_prop = level_is_always_zero(result_lvl)

    p_count = len(decl.params)
    m_count = len(index_binders)

    # 3. Constructor fields & return heads
    ctor_reports: list[dict[str, Any]] = []
    any_dependent_fields = False
    total_plain_fields = 0
    total_rec_fields = 0
    max_rec_binders = 0
    all_ctor_prop_flags: list[bool | None] = []
    all_ctor_subsingleton_flags: list[tuple[bool | None, bool]] = []

    for c_idx, ctor in enumerate(decl.ctors):
        c_scope = list(scope)
        c_local_types = dict(local_types)
        prev_field_names: set[str] = set()
        field_reports: list[dict[str, Any]] = []
        ctor_all_prop: bool | None = True
        non_prop_field_indices: list[int] = []
        has_unknown_prop_field = False

        for f_idx, (fname, fty) in enumerate(ctor.fields):
            where_f = f"ctor[{c_idx}]:{ctor.name}.field[{f_idx}]:{fname}"
            f_refs = collect_term_free_refs(fty, frozenset(), notations)
            depends_on_prior_field = bool(f_refs & prev_field_names)
            if depends_on_prior_field:
                any_dependent_fields = True

            f_sort_lvl = _infer_sort_level(
                fty, c_local_types, decl_env, self_names, result_lvl, notations
            )
            f_is_prop: bool | None = (
                level_is_always_zero(f_sort_lvl) if f_sort_lvl is not None else None
            )
            if f_is_prop is False:
                ctor_all_prop = False
                non_prop_field_indices.append(f_idx)
            elif f_is_prop is None:
                has_unknown_prop_field = True
                if ctor_all_prop is True:
                    ctor_all_prop = None

            # Enforce field universe bound (`f_sort_lvl <= result_lvl` unless result is always Prop),
            # matching `daoli-wen-li/src/inductive.rs:214` and `XingDesc.CtorUnivOk`.
            if not always_prop and f_sort_lvl is not None:
                if not level_leq(f_sort_lvl, result_lvl):
                    errors.append(
                        {
                            "code": "field_universe_exceeds_result",
                            "where": where_f,
                            "detail": (
                                f"field sort {f_sort_lvl.render()} exceeds inductive result sort "
                                f"{result_lvl.render()}"
                            ),
                        }
                    )

            if not mentions_self(fty, self_names, c_scope):
                total_plain_fields += 1
                field_reports.append(
                    {
                        "name": fname,
                        "kind": "plain",
                        "depends_on_prior_field": depends_on_prior_field,
                        "is_prop": f_is_prop,
                    }
                )
            else:
                # Must be literal Π b₁ … b_k, SelfInd literal_params retIndices
                inner_binders, inner_cod = _peel_pi_telescope(fty)
                inner_scope = list(c_scope)
                inner_prev: set[str] = set()
                dom_failed = False
                inner_dep = False
                for b_idx, (bname, bty) in enumerate(inner_binders):
                    if mentions_self(bty, self_names, inner_scope):
                        errors.append(
                            {
                                "code": "non_positive_rec_field",
                                "where": f"{where_f}.binder[{b_idx}]:{bname}",
                                "detail": f"SelfInd occurs in recursive field binder domain (negative/non-strictly-positive occurrence)",
                            }
                        )
                        dom_failed = True
                    b_refs = collect_term_free_refs(bty, frozenset(), notations)
                    if b_refs & (prev_field_names | inner_prev):
                        inner_dep = True
                        any_dependent_fields = True
                    inner_scope.append(bname)
                    if bname != "_":
                        inner_prev.add(bname)
                if not dom_failed:
                    ok_app, app_errs, ret_idx = _check_self_app(
                        inner_cod,
                        self_names,
                        decl.univs,
                        p_count,
                        m_count,
                        inner_scope,
                        f"rec_field:{where_f}",
                    )
                    if not ok_app:
                        errors.extend(app_errs)
                        field_reports.append(
                            {
                                "name": fname,
                                "kind": "invalid_rec_field",
                                "binders": len(inner_binders),
                                "depends_on_prior_field": depends_on_prior_field or inner_dep,
                                "is_prop": f_is_prop,
                            }
                        )
                    else:
                        total_rec_fields += 1
                        if len(inner_binders) > max_rec_binders:
                            max_rec_binders = len(inner_binders)
                        field_reports.append(
                            {
                                "name": fname,
                                "kind": "recField",
                                "binders": len(inner_binders),
                                "ret_indices_count": len(ret_idx),
                                "depends_on_prior_field": depends_on_prior_field or inner_dep,
                                "is_prop": f_is_prop,
                            }
                        )
                else:
                    field_reports.append(
                        {
                            "name": fname,
                            "kind": "invalid_rec_field",
                            "binders": len(inner_binders),
                            "depends_on_prior_field": depends_on_prior_field or inner_dep,
                            "is_prop": f_is_prop,
                        }
                    )

            c_scope.append(fname)
            c_local_types[fname] = fty
            if fname != "_":
                prev_field_names.add(fname)

        # Constructor return head check
        ok_ret, ret_errs, ret_indices = _check_self_app(
            ctor.ret,
            self_names,
            decl.univs,
            p_count,
            m_count,
            c_scope,
            f"ctor_return:{ctor.name}",
        )
        if not ok_ret:
            errors.extend(ret_errs)

        # Lean-4 / daoli-wen-li aligned subsingleton large elimination:
        # a non-Prop field is harmless when it appears literally as a return index
        # variable (e.g. `x` in `Acc.intro : (x : A) -> ... -> Acc r x`).
        if not non_prop_field_indices:
            ctor_subsingleton_ok: bool | None = None if has_unknown_prop_field else True
            used_indexed_non_prop = False
        elif ok_ret:
            all_indexed = all(
                any(
                    isinstance(idx_arg, tuple)
                    and len(idx_arg) == 2
                    and idx_arg[0] == "Ident"
                    and _lookup_depth(c_scope, idx_arg[1]) == len(scope) + f_idx
                    for idx_arg in ret_indices
                )
                for f_idx in non_prop_field_indices
            )
            if not all_indexed:
                ctor_subsingleton_ok = False
                used_indexed_non_prop = False
            else:
                ctor_subsingleton_ok = None if has_unknown_prop_field else True
                used_indexed_non_prop = True
        else:
            ctor_subsingleton_ok = False
            used_indexed_non_prop = False

        all_ctor_prop_flags.append(ctor_all_prop)
        all_ctor_subsingleton_flags.append((ctor_subsingleton_ok, used_indexed_non_prop))
        ctor_reports.append(
            {
                "name": ctor.name,
                "en_name": ctor.en_name,
                "field_count": len(ctor.fields),
                "plain_fields": sum(1 for f in field_reports if f["kind"] == "plain"),
                "rec_fields": sum(1 for f in field_reports if f["kind"] == "recField"),
                "all_prop_fields": ctor_all_prop,
                "subsingleton_ok": ctor_subsingleton_ok,
                "ret_indices_count": len(ret_indices) if ok_ret else None,
                "fields": field_reports,
            }
        )

    # 4. Exact `largeElim` matching daoli-wen-li/src/inductive.rs:
    #    large = !can_prop || ctors.is_empty() || (ctors.len() == 1 && subsingleton_ok[0])
    if not can_prop:
        large_elim: bool | None = True
        large_elim_reason = "non_prop_sort"
    elif len(decl.ctors) == 0:
        large_elim = True
        large_elim_reason = "empty_prop"
    elif len(decl.ctors) == 1:
        sub_ok, used_idx = all_ctor_subsingleton_flags[0]
        if sub_ok is True:
            large_elim = True
            large_elim_reason = (
                "subsingleton_indexed_non_prop_fields"
                if used_idx
                else "subsingleton_all_prop_fields"
            )
        elif sub_ok is False:
            large_elim = False
            large_elim_reason = "prop_singleton_non_prop_field"
        else:
            large_elim = None
            large_elim_reason = "undetermined_singleton_prop_field_sort"
    else:
        large_elim = False
        large_elim_reason = "prop_multi_ctor"

    # 5. Universe level metrics for this declaration
    all_decl_levels: list[Level] = [result_lvl]
    for _, bt in decl.params:
        all_decl_levels.extend(collect_term_levels(bt))
    all_decl_levels.extend(collect_term_levels(decl.ty))
    for ctor in decl.ctors:
        for _, ft in ctor.fields:
            all_decl_levels.extend(collect_term_levels(ft))
        all_decl_levels.extend(collect_term_levels(ctor.ret))

    result_lit = result_lvl.literal_value()
    decl_max_succ = max((lv.max_succ_depth() for lv in all_decl_levels), default=0)

    conforms_ind_desc = len(errors) == 0
    fits_xing_unified_meta_local = (
        conforms_ind_desc and p_count == 0 and m_count == 0 and not any_dependent_fields
    )

    return {
        "name": decl.name,
        "en_name": decl.en_name,
        "rec_name": decl.rec_name,
        "rec_en_name": decl.rec_en_name,
        "file": decl.file_rel,
        "unit": decl.unit_id,
        "body_kind": decl.body_kind,
        "walls": list(decl.walls),
        "univ_params": list(decl.univs),
        "univ_param_count": len(decl.univs),
        "params_count": p_count,
        "params_dependent": params_dependent,
        "indices_count": m_count,
        "indices_dependent": indices_dependent,
        "ctor_count": len(decl.ctors),
        "plain_fields_count": total_plain_fields,
        "rec_fields_count": total_rec_fields,
        "max_rec_field_binders": max_rec_binders,
        "has_dependent_fields": any_dependent_fields,
        "result_sort": f"Sort ({result_lvl.render()})",
        "result_sort_is_literal": result_lit is not None,
        "result_sort_literal_level": result_lit,
        "result_sort_max_succ_depth": result_lvl.max_succ_depth(),
        "decl_max_succ_depth": decl_max_succ,
        "can_prop": can_prop,
        "always_prop": always_prop,
        "large_elim": large_elim,
        "large_elim_reason": large_elim_reason,
        "conforms_ind_desc": conforms_ind_desc,
        "fits_xing_unified_meta_local": fits_xing_unified_meta_local,
        "errors": errors,
        "ctors": ctor_reports,
    }


def audit_wenz_decl_source(
    src: str, decl_env: dict[str, DeclSigInfo] | None = None
) -> dict[str, Any]:
    """Parse and audit a single ``.wenz`` inductive declaration string against ``IndDesc``."""
    decl = parse_wenz_single_decl(src)
    return audit_inductive_decl(decl, decl_env or {})


def audit_gwen_inductive_source(
    src: str, decl_env: dict[str, DeclSigInfo] | None = None
) -> list[dict[str, Any]]:
    """Parse a ``.gwen`` fragment and audit all ``立型`` declarations inside it."""
    gast = parse_gwen_file(src, "<synthetic.gwen>")
    env = dict(decl_env or {})
    for d in gast.inductives:
        info = DeclSigInfo(univs=list(d.univs), param_types=[bt for _, bt in d.params], ty=d.ty)
        env[d.name] = info
        if d.en_name != d.name:
            env[d.en_name] = info
    return [audit_inductive_decl(d, env, gast.notations) for d in gast.inductives]


# ============================================================================
# 6. Corpus-Wide Coverage & Summary Computation
# ============================================================================


def _format_share(num: int, den: int) -> dict[str, Any]:
    """Exact integer-scaled percentage (basis points, 0..10000) with zero floats."""
    if den == 0:
        return {"count": num, "total": den, "pct_bps": 0, "pct": "0.00%"}
    # Round half-up in integer basis points: (num * 10000 + den // 2) // den
    bps = (num * 10000 + den // 2) // den
    return {
        "count": num,
        "total": den,
        "pct_bps": bps,
        "pct": f"{bps // 100}.{bps % 100:02d}%",
    }


def _summarize_inductive_reports(reports: list[dict[str, Any]]) -> dict[str, Any]:
    total = len(reports)
    conforming = [r for r in reports if r["conforms_ind_desc"]]
    non_conforming = [r for r in reports if not r["conforms_ind_desc"]]

    large_elim_true = sum(1 for r in reports if r["large_elim"] is True)
    large_elim_false = sum(1 for r in reports if r["large_elim"] is False)
    large_elim_unknown = sum(1 for r in reports if r["large_elim"] is None)
    large_elim_reasons = Counter(r["large_elim_reason"] for r in reports)

    lit_sort_hist = Counter(
        f"Sort {r['result_sort_literal_level']}"
        for r in reports
        if r["result_sort_is_literal"]
    )
    poly_sort_hist = Counter(
        r["result_sort"]
        for r in reports
        if not r["result_sort_is_literal"]
    )
    univ_param_hist = Counter(str(r["univ_param_count"]) for r in reports)

    return {
        "total_families": total,
        "ind_desc_conforming": _format_share(len(conforming), total),
        "ind_desc_non_conforming_count": len(non_conforming),
        "ind_desc_non_conforming": [
            {"name": r["name"], "en_name": r["en_name"], "file": r["file"], "errors": r["errors"]}
            for r in non_conforming
        ],
        "shape_breakdown": {
            "with_params": sum(1 for r in reports if r["params_count"] > 0),
            "with_dependent_params": sum(1 for r in reports if r["params_dependent"]),
            "with_indices": sum(1 for r in reports if r["indices_count"] > 0),
            "with_dependent_indices": sum(1 for r in reports if r["indices_dependent"]),
            "with_dependent_fields": sum(1 for r in reports if r["has_dependent_fields"]),
            "with_rec_fields": sum(1 for r in reports if r["rec_fields_count"] > 0),
            "with_higher_order_rec_fields": sum(1 for r in reports if r["max_rec_field_binders"] > 0),
            "total_ctors": sum(r["ctor_count"] for r in reports),
            "total_plain_fields": sum(r["plain_fields_count"] for r in reports),
            "total_rec_fields": sum(r["rec_fields_count"] for r in reports),
            "max_params": max((r["params_count"] for r in reports), default=0),
            "max_indices": max((r["indices_count"] for r in reports), default=0),
            "max_rec_field_binders": max((r["max_rec_field_binders"] for r in reports), default=0),
        },
        "large_elim": {
            "large_elim_true": large_elim_true,
            "large_elim_false": large_elim_false,
            "large_elim_undetermined": large_elim_unknown,
            "by_reason": dict(sorted(large_elim_reasons.items())),
            "non_large_elim_families": [
                {"name": r["name"], "en_name": r["en_name"], "file": r["file"], "reason": r["large_elim_reason"]}
                for r in reports
                if r["large_elim"] is False
            ],
        },
        "universe_levels": {
            "literal_sort_families": sum(1 for r in reports if r["result_sort_is_literal"]),
            "polymorphic_sort_families": sum(1 for r in reports if not r["result_sort_is_literal"]),
            "literal_sort_histogram": dict(sorted(lit_sort_hist.items())),
            "polymorphic_sort_histogram": dict(sorted(poly_sort_hist.items())),
            "univ_param_count_histogram": dict(sorted(univ_param_hist.items(), key=lambda kv: int(kv[0]))),
            "max_univ_params": max((r["univ_param_count"] for r in reports), default=0),
            "max_result_sort_succ_depth": max((r["result_sort_max_succ_depth"] for r in reports), default=0),
            "max_decl_succ_depth": max((r["decl_max_succ_depth"] for r in reports), default=0),
        },
    }


def _compute_transitive_deps(
    nodes: list[str], direct_deps: dict[str, set[str]]
) -> dict[str, set[str]]:
    trans: dict[str, set[str]] = {}
    for node in nodes:
        seen: set[str] = set()
        stack = list(direct_deps.get(node, ()))
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            stack.extend(direct_deps.get(cur, ()))
        trans[node] = seen
    return trans


def audit_wenz_corpus(repo_root: Path) -> tuple[dict[str, Any], dict[str, DeclAst], dict[str, set[str]], set[str], dict[str, DeclSigInfo]]:
    """Audit all 5 ``wen/wen-native/*.wenz`` files."""
    units: list[UnitAst] = []
    for rel in WENZ_FILES:
        src = (repo_root / rel).read_text(encoding="utf-8")
        units.extend(parse_wenz_units(src, rel))

    decls = [d for u in units for d in u.decls]
    sym_to_decl: dict[str, DeclAst] = {}
    name_to_canonical: dict[str, str] = {}
    for d in decls:
        sym_to_decl[d.name] = d
        name_to_canonical[d.name] = d.name
        name_to_canonical[d.en_name] = d.name
        if d.rec_name is not None:
            name_to_canonical[d.rec_name] = d.name
        if d.rec_en_name is not None:
            name_to_canonical[d.rec_en_name] = d.name
        for c in d.ctors:
            name_to_canonical[c.name] = d.name
            name_to_canonical[c.en_name] = d.name

    decl_env = _build_decl_sig_env(decls)

    # Audit every inductive family against KERNEL-0 §2.3 IndDesc
    ind_decls = [d for d in decls if d.role == "体"]
    ind_reports = [audit_inductive_decl(d, decl_env) for d in ind_decls]
    ind_report_by_name = {r["name"]: r for r in ind_reports}

    # Build direct & transitive declaration dependency graph
    direct_deps: dict[str, set[str]] = {}
    for d in decls:
        refs: set[str] = set()
        locs: set[str] = set()
        for bn, bt in d.params:
            refs |= collect_term_free_refs(bt, frozenset(locs))
            locs.add(bn)
        refs |= collect_term_free_refs(d.ty, frozenset(locs))
        for c in d.ctors:
            clocs = set(locs)
            for fn, ft in c.fields:
                refs |= collect_term_free_refs(ft, frozenset(clocs))
                clocs.add(fn)
            refs |= collect_term_free_refs(c.ret, frozenset(clocs))
        if d.value is not None:
            refs |= collect_term_free_refs(d.value, frozenset(locs))
        targets = {name_to_canonical[r] for r in refs if r in name_to_canonical}
        targets.discard(d.name)
        direct_deps[d.name] = targets

    trans_deps = _compute_transitive_deps([d.name for d in decls], direct_deps)

    local_plain_inds = {r["name"] for r in ind_reports if r["fits_xing_unified_meta_local"]}
    non_plain_inds = {r["name"] for r in ind_reports if not r["fits_xing_unified_meta_local"]}
    trans_plain_inds = {
        nm for nm in local_plain_inds if not (trans_deps[nm] & non_plain_inds)
    }
    plain_inds_blocked_by_deps = {
        nm: sorted(trans_deps[nm] & non_plain_inds)
        for nm in sorted(local_plain_inds - trans_plain_inds)
    }

    non_conforming_inds = {r["name"] for r in ind_reports if not r["conforms_ind_desc"]}
    fix_items = [
        {"name": d.name, "en_name": d.en_name, "kind": d.kind_label, "file": d.file_rel}
        for d in decls
        if d.has_fix
    ]
    fix_names = {x["name"] for x in fix_items}

    laws = [d for d in decls if d.kind_label == "律"]
    defs = [d for d in decls if d.kind_label == "定义"]
    sealed = [d for d in decls if d.kind_label == "封藏"]
    posited = [d for d in decls if d.kind_label == "立"]
    non_li_wall_items = [
        {"name": d.name, "en_name": d.en_name, "kind": d.kind_label, "walls": d.walls, "file": d.file_rel}
        for d in decls
        if d.walls != ["理"]
    ]

    # Before (XingUnifiedMeta): stays strictly inside 0-param, 0-index, non-dependent-field inductives (transitively)
    laws_before = [
        d for d in laws if not (trans_deps[d.name] & non_plain_inds) and not d.has_fix and not (trans_deps[d.name] & fix_names)
    ]
    laws_before_direct_only = [
        d for d in laws if not (direct_deps[d.name] & non_plain_inds) and not d.has_fix
    ]
    items_before = [
        d
        for d in decls
        if (d.name not in non_plain_inds)
        and not (trans_deps[d.name] & non_plain_inds)
        and not d.has_fix
        and not (trans_deps[d.name] & fix_names)
    ]

    # Top blocking non-plain inductive families across the 541 laws
    blocking_ind_counter: Counter[str] = Counter()
    for d in laws:
        for b in trans_deps[d.name] & non_plain_inds:
            blocking_ind_counter[b] += 1
    top_blockers = [
        {
            "name": nm,
            "en_name": sym_to_decl[nm].en_name,
            "params": ind_report_by_name[nm]["params_count"],
            "indices": ind_report_by_name[nm]["indices_count"],
            "has_dependent_fields": ind_report_by_name[nm]["has_dependent_fields"],
            "laws_requiring_transitively": cnt,
        }
        for nm, cnt in blocking_ind_counter.most_common(15)
    ]

    # After (XingDesc): conforms to IndDesc (and no Fix)
    laws_after = [
        d
        for d in laws
        if not (trans_deps[d.name] & non_conforming_inds)
        and not d.has_fix
        and not (trans_deps[d.name] & fix_names)
    ]
    items_after = [
        d
        for d in decls
        if (d.name not in non_conforming_inds)
        and not (trans_deps[d.name] & non_conforming_inds)
        and not d.has_fix
        and not (trans_deps[d.name] & fix_names)
    ]

    # Check whether any of the 12 Before laws depend transitively on hidden laws/defs or non-LI walls
    laws_before_details = [
        {
            "name": d.name,
            "en_name": d.en_name,
            "file": d.file_rel,
            "walls": d.walls,
            "trans_inductives": sorted(x for x in trans_deps[d.name] if sym_to_decl[x].role == "体"),
            "trans_hidden_deps": sorted(
                x for x in trans_deps[d.name] if sym_to_decl[x].body_kind == "藏"
            ),
        }
        for d in laws_before
    ]

    # Per-file breakdown (aligned with aggregate transitive Fix + non-conforming exclusions)
    per_file: list[dict[str, Any]] = []
    for rel in WENZ_FILES:
        f_decls = [d for d in decls if d.file_rel == rel]
        f_inds = [r for r in ind_reports if r["file"] == rel]
        f_laws = [d for d in f_decls if d.kind_label == "律"]
        f_laws_before = [
            d
            for d in f_laws
            if not (trans_deps[d.name] & non_plain_inds)
            and not d.has_fix
            and not (trans_deps[d.name] & fix_names)
        ]
        f_laws_after = [
            d
            for d in f_laws
            if not (trans_deps[d.name] & non_conforming_inds)
            and not d.has_fix
            and not (trans_deps[d.name] & fix_names)
        ]
        per_file.append(
            {
                "file": rel,
                "declarations": len(f_decls),
                "inductives": len(f_inds),
                "inductives_ind_desc": sum(1 for r in f_inds if r["conforms_ind_desc"]),
                "inductives_plain_local": sum(1 for r in f_inds if r["fits_xing_unified_meta_local"]),
                "inductives_plain_transitive": sum(1 for r in f_inds if r["name"] in trans_plain_inds),
                "laws_total": len(f_laws),
                "laws_before_xing_unified_meta": len(f_laws_before),
                "laws_after_xing_desc": len(f_laws_after),
            }
        )

    # Corpus-wide max succ depth across ALL declarations (not just inductives)
    all_corpus_levels: list[Level] = []
    for d in decls:
        for _, bt in d.params:
            all_corpus_levels.extend(collect_term_levels(bt))
        all_corpus_levels.extend(collect_term_levels(d.ty))
        for c in d.ctors:
            for _, ft in c.fields:
                all_corpus_levels.extend(collect_term_levels(ft))
            all_corpus_levels.extend(collect_term_levels(c.ret))
        if d.value is not None:
            all_corpus_levels.extend(collect_term_levels(d.value))
    corpus_max_succ_depth = max((lv.max_succ_depth() for lv in all_corpus_levels), default=0)

    ind_summary = _summarize_inductive_reports(ind_reports)
    ind_summary["universe_levels"]["corpus_all_items_max_succ_depth"] = corpus_max_succ_depth

    result = {
        "files": list(WENZ_FILES),
        "units_count": len(units),
        "declarations_count": len(decls),
        "kind_counts": dict(sorted(Counter(d.kind_label for d in decls).items())),
        "fix_items_count": len(fix_items),
        "fix_items": fix_items,
        "posited_items": [
            {"name": d.name, "en_name": d.en_name, "walls": d.walls, "file": d.file_rel}
            for d in posited
        ],
        "sealed_items": [
            {"name": d.name, "en_name": d.en_name, "walls": d.walls, "file": d.file_rel}
            for d in sealed
        ],
        "non_li_wall_items": non_li_wall_items,
        "inductives_summary": ind_summary,
        "coverage_comparison": {
            "before_xing_unified_meta": {
                "plain_inductive_families_local": _format_share(len(local_plain_inds), len(ind_decls)),
                "plain_inductive_families_transitive": _format_share(len(trans_plain_inds), len(ind_decls)),
                "locally_plain_but_transitively_blocked": plain_inds_blocked_by_deps,
                "laws_covered_transitive": _format_share(len(laws_before), len(laws)),
                "laws_covered_direct_refs_only": _format_share(len(laws_before_direct_only), len(laws)),
                "all_items_covered_transitive": _format_share(len(items_before), len(decls)),
                "items_covered_by_kind": dict(sorted(Counter(d.kind_label for d in items_before).items())),
                "laws_in_plain_fragment": laws_before_details,
                "top_blocking_inductives_for_laws": top_blockers,
            },
            "after_xing_desc": {
                "inductive_families_covered": _format_share(
                    sum(
                        1
                        for d in ind_decls
                        if (d.name not in non_conforming_inds)
                        and not (trans_deps[d.name] & non_conforming_inds)
                        and not d.has_fix
                        and not (trans_deps[d.name] & fix_names)
                    ),
                    len(ind_decls),
                ),
                "laws_covered": _format_share(len(laws_after), len(laws)),
                "laws_pure_li": _format_share(
                    sum(1 for d in laws_after if d.walls == ["理"]), len(laws)
                ),
                "laws_non_li_walled": _format_share(
                    sum(1 for d in laws_after if d.walls != ["理"]), len(laws)
                ),
                "defs_covered": _format_share(
                    sum(
                        1
                        for d in defs
                        if not (trans_deps[d.name] & non_conforming_inds)
                        and not d.has_fix
                        and not (trans_deps[d.name] & fix_names)
                    ),
                    len(defs),
                ),
                "all_items_covered": _format_share(len(items_after), len(decls)),
                "all_items_pure_li": _format_share(
                    sum(1 for d in items_after if d.walls == ["理"]), len(decls)
                ),
                "non_conforming_families": ind_summary["ind_desc_non_conforming"],
                "fix_items": fix_items,
            },
        },
        "per_file": per_file,
        "families": ind_reports,
    }
    return result, sym_to_decl, trans_deps, non_plain_inds, non_conforming_inds, fix_names, decl_env


def audit_gwen_corpus(
    repo_root: Path,
    wenz_sym_to_decl: dict[str, DeclAst],
    wenz_trans_deps: dict[str, set[str]],
    wenz_non_plain_inds: set[str],
    wenz_decl_env: dict[str, DeclSigInfo],
    wenz_non_conforming_inds: set[str] | None = None,
    wenz_fix_names: set[str] | None = None,
) -> dict[str, Any]:
    """Audit all ``wen/examples/general/**/*.gwen`` files using our balanced-delimiter +
    recursive-descent ``.gwen`` parser."""
    wenz_nc = set(wenz_non_conforming_inds or ())
    wenz_fix = set(wenz_fix_names or ())
    gwen_root = repo_root / GWEN_ROOT_REL
    gwen_paths = sorted(gwen_root.rglob("*.gwen"))

    # Parse public library chapters (e.g. wen/library/split.gwen) so `引 限裂` / `引 「分裂」`
    # resolves accurately to its transitive native inductive & Fix dependencies.
    lib_symbol_non_plain: dict[str, set[str]] = {}
    lib_symbol_non_conforming: dict[str, set[str]] = {}
    lib_symbol_fix: dict[str, set[str]] = {}
    wenz_alias_map: dict[str, str] = {}
    for d in wenz_sym_to_decl.values():
        wenz_alias_map[d.name] = d.name
        wenz_alias_map[d.en_name] = d.name
        if d.rec_name:
            wenz_alias_map[d.rec_name] = d.name
        if d.rec_en_name:
            wenz_alias_map[d.rec_en_name] = d.name
        for c in d.ctors:
            wenz_alias_map[c.name] = d.name
            wenz_alias_map[c.en_name] = d.name

    for lib_rel in PUBLIC_LIBRARY_GWEN:
        lib_path = repo_root / lib_rel
        if not lib_path.exists():
            continue
        lib_ast = parse_gwen_file(lib_path.read_text(encoding="utf-8"), lib_rel)
        lib_items = lib_ast.defs + lib_ast.theorems + lib_ast.examples
        lib_alias: dict[str, str] = {}
        for it in lib_items:
            lib_alias[it.name] = it.name
            lib_alias[it.en_name] = it.name
        lib_direct_local: dict[str, set[str]] = {}
        lib_direct_wenz_np: dict[str, set[str]] = {}
        lib_direct_wenz_nc: dict[str, set[str]] = {}
        lib_direct_fix: dict[str, set[str]] = {}
        for it in lib_items:
            loc_deps: set[str] = set()
            np_deps: set[str] = set()
            nc_deps: set[str] = set()
            fx_deps: set[str] = set()
            if it.has_fix:
                fx_deps.add(f"lib:{it.name}")
            for r in it.extra_refs:
                if r in lib_alias and lib_alias[r] != it.name:
                    loc_deps.add(lib_alias[r])
                elif r in wenz_alias_map:
                    canon = wenz_alias_map[r]
                    if canon in wenz_non_plain_inds:
                        np_deps.add(canon)
                    np_deps |= wenz_trans_deps.get(canon, set()) & wenz_non_plain_inds
                    if canon in wenz_nc:
                        nc_deps.add(canon)
                    nc_deps |= wenz_trans_deps.get(canon, set()) & wenz_nc
                    if canon in wenz_fix:
                        fx_deps.add(canon)
                    fx_deps |= wenz_trans_deps.get(canon, set()) & wenz_fix
            lib_direct_local[it.name] = loc_deps
            lib_direct_wenz_np[it.name] = np_deps
            lib_direct_wenz_nc[it.name] = nc_deps
            lib_direct_fix[it.name] = fx_deps
        lib_trans = _compute_transitive_deps([it.name for it in lib_items], lib_direct_local)
        for it in lib_items:
            tot_np = set(lib_direct_wenz_np[it.name])
            tot_nc = set(lib_direct_wenz_nc[it.name])
            tot_fx = set(lib_direct_fix[it.name])
            for dep in lib_trans[it.name]:
                tot_np |= lib_direct_wenz_np.get(dep, set())
                tot_nc |= lib_direct_wenz_nc.get(dep, set())
                tot_fx |= lib_direct_fix.get(dep, set())
            lib_symbol_non_plain[it.name] = tot_np
            lib_symbol_non_plain[it.en_name] = tot_np
            lib_symbol_non_conforming[it.name] = tot_nc
            lib_symbol_non_conforming[it.en_name] = tot_nc
            lib_symbol_fix[it.name] = tot_fx
            lib_symbol_fix[it.en_name] = tot_fx

    all_ind_reports: list[dict[str, Any]] = []
    per_file_reports: list[dict[str, Any]] = []
    all_fix_items: list[dict[str, Any]] = []
    stmt_totals: Counter[str] = Counter()

    total_defs = 0
    total_laws = 0
    total_examples = 0
    total_states = 0
    total_inds_local_plain = 0
    total_inds_trans_plain = 0
    total_inds_after = 0
    total_laws_before = 0
    total_laws_after = 0
    total_defs_before = 0
    total_defs_after = 0
    total_examples_before = 0
    total_examples_after = 0
    laws_before_list: list[dict[str, Any]] = []
    locally_plain_but_blocked: list[dict[str, Any]] = []

    for path in gwen_paths:
        rel = path.relative_to(repo_root).as_posix()
        gast = parse_gwen_file(path.read_text(encoding="utf-8"), rel)
        stmt_totals.update(gast.stmt_counts)

        # Build file-local signature env layered on top of native .wenz env
        file_decl_env = dict(wenz_decl_env)
        for d in gast.inductives:
            info = DeclSigInfo(
                univs=list(d.univs),
                param_types=[bt for _, bt in d.params],
                ty=d.ty,
                transparent_body=None,
            )
            file_decl_env[d.name] = info
            if d.en_name != d.name:
                file_decl_env[d.en_name] = info

        file_ind_reports: list[dict[str, Any]] = []
        file_ind_by_name: dict[str, dict[str, Any]] = {}
        file_local_alias: dict[str, str] = {}
        for d in gast.inductives:
            rep = audit_inductive_decl(d, file_decl_env, gast.notations)
            file_ind_reports.append(rep)
            file_ind_by_name[d.name] = rep
            all_ind_reports.append(rep)
            file_local_alias[d.name] = d.name
            file_local_alias[d.en_name] = d.name
            if d.rec_name:
                file_local_alias[d.rec_name] = d.name
            if d.rec_en_name:
                file_local_alias[d.rec_en_name] = d.name
            for c in d.ctors:
                file_local_alias[c.name] = d.name
                file_local_alias[c.en_name] = d.name

        for d in gast.defs + gast.theorems + gast.examples:
            file_local_alias[d.name] = d.name
            file_local_alias[d.en_name] = d.name

        # File-local dependency graph for exact Before (XingUnifiedMeta) vs After (XingDesc)
        file_all_decls = gast.inductives + gast.defs + gast.theorems + gast.examples
        local_non_plain_inds = {
            r["name"] for r in file_ind_reports if not r["fits_xing_unified_meta_local"]
        }
        local_non_conforming_inds = {
            r["name"] for r in file_ind_reports if not r["conforms_ind_desc"]
        }
        # State (`设`) assumptions can also introduce dependencies (e.g. `设 鱼 : 型`, `设 本有鱼 : 今年 有鱼`)
        state_non_plain_deps: set[str] = set()
        state_name_to_np: dict[str, set[str]] = {}
        state_non_conforming_deps: set[str] = set()
        state_name_to_nc: dict[str, set[str]] = {}
        state_fix_deps: set[str] = set()
        state_name_to_fix: dict[str, set[str]] = {}
        for snames, _, srefs, shas_fix in gast.states:
            snp: set[str] = set()
            snc: set[str] = set()
            sfx: set[str] = set()
            if shas_fix:
                sfx.add(f"state:{','.join(snames)}")
            for r in srefs:
                if r in wenz_alias_map:
                    canon = wenz_alias_map[r]
                    if canon in wenz_non_plain_inds:
                        snp.add(canon)
                    snp |= wenz_trans_deps.get(canon, set()) & wenz_non_plain_inds
                    if canon in wenz_nc:
                        snc.add(canon)
                    snc |= wenz_trans_deps.get(canon, set()) & wenz_nc
                    if canon in wenz_fix:
                        sfx.add(canon)
                    sfx |= wenz_trans_deps.get(canon, set()) & wenz_fix
                elif r in lib_symbol_non_plain:
                    snp |= lib_symbol_non_plain[r]
                    snc |= lib_symbol_non_conforming.get(r, set())
                    sfx |= lib_symbol_fix.get(r, set())
                elif r in state_name_to_np:
                    snp |= state_name_to_np[r]
                    snc |= state_name_to_nc.get(r, set())
                    sfx |= state_name_to_fix.get(r, set())
            state_non_plain_deps |= snp
            state_non_conforming_deps |= snc
            state_fix_deps |= sfx
            for sn in snames:
                state_name_to_np[sn] = set(snp)
                state_name_to_nc[sn] = set(snc)
                state_name_to_fix[sn] = set(sfx)
            if shas_fix:
                all_fix_items.append(
                    {"name": ",".join(snames), "en_name": ",".join(snames), "kind": "设", "file": rel}
                )

        local_fix_names = {d.name for d in file_all_decls if d.has_fix}
        local_edges: dict[str, set[str]] = {}
        direct_ext_non_plain: dict[str, set[str]] = {}
        direct_ext_non_conforming: dict[str, set[str]] = {}
        direct_ext_fix: dict[str, set[str]] = {}
        for d in file_all_decls:
            if d.role == "体":
                refs: set[str] = set()
                locs: set[str] = set()
                for bn, bt in d.params:
                    refs |= collect_term_free_refs(bt, frozenset(locs), gast.notations)
                    locs.add(bn)
                refs |= collect_term_free_refs(d.ty, frozenset(locs), gast.notations)
                for c in d.ctors:
                    clocs = set(locs)
                    for fn, ft in c.fields:
                        refs |= collect_term_free_refs(ft, frozenset(clocs), gast.notations)
                        clocs.add(fn)
                    refs |= collect_term_free_refs(c.ret, frozenset(clocs), gast.notations)
            else:
                refs = set(d.extra_refs)
            # Expand any `推曰` derived rule references to their underlying theorem/body refs.
            expanded_refs = set(refs)
            for r in refs:
                if r in gast.derived_rules:
                    expanded_refs |= gast.derived_rules[r]

            loc_deps: set[str] = set()
            ext_np: set[str] = set()
            ext_nc: set[str] = set()
            ext_fx: set[str] = set()
            for r in expanded_refs:
                if r in file_local_alias:
                    target = file_local_alias[r]
                    if target != d.name:
                        loc_deps.add(target)
                elif r in state_name_to_np:
                    ext_np |= state_name_to_np[r]
                    ext_nc |= state_name_to_nc.get(r, set())
                    ext_fx |= state_name_to_fix.get(r, set())
                elif r in lib_symbol_non_plain:
                    ext_np |= lib_symbol_non_plain[r]
                    ext_nc |= lib_symbol_non_conforming.get(r, set())
                    ext_fx |= lib_symbol_fix.get(r, set())
                elif r in wenz_alias_map:
                    canon = wenz_alias_map[r]
                    if canon in wenz_non_plain_inds:
                        ext_np.add(canon)
                    ext_np |= wenz_trans_deps.get(canon, set()) & wenz_non_plain_inds
                    if canon in wenz_nc:
                        ext_nc.add(canon)
                    ext_nc |= wenz_trans_deps.get(canon, set()) & wenz_nc
                    if canon in wenz_fix:
                        ext_fx.add(canon)
                    ext_fx |= wenz_trans_deps.get(canon, set()) & wenz_fix
            # Note: in a chapter with active `设` statements (e.g. `jie_ze_er_yu.gwen`),
            # `例曰` witnesses all active `设` parameters.
            if d.kind_label == "例":
                ext_np |= state_non_plain_deps
                ext_nc |= state_non_conforming_deps
                ext_fx |= state_fix_deps
            local_edges[d.name] = loc_deps
            direct_ext_non_plain[d.name] = ext_np
            direct_ext_non_conforming[d.name] = ext_nc
            direct_ext_fix[d.name] = ext_fx
            if d.has_fix:
                all_fix_items.append(
                    {"name": d.name, "en_name": d.en_name, "kind": d.kind_label, "file": rel}
                )

        local_trans = _compute_transitive_deps([d.name for d in file_all_decls], local_edges)

        def non_plain_blockers(decl_name: str) -> set[str]:
            blockers = set(direct_ext_non_plain.get(decl_name, set()))
            if decl_name in local_non_plain_inds:
                blockers.add(f"local:{decl_name}")
            for dep in local_trans.get(decl_name, set()):
                blockers |= direct_ext_non_plain.get(dep, set())
                if dep in local_non_plain_inds:
                    blockers.add(f"local:{dep}")
            return blockers

        def non_conforming_blockers(decl_name: str) -> set[str]:
            blockers = set(direct_ext_non_conforming.get(decl_name, set()))
            if decl_name in local_non_conforming_inds:
                blockers.add(f"local:{decl_name}")
            for dep in local_trans.get(decl_name, set()):
                blockers |= direct_ext_non_conforming.get(dep, set())
                if dep in local_non_conforming_inds:
                    blockers.add(f"local:{dep}")
            return blockers

        def fix_blockers(decl_name: str) -> set[str]:
            blockers = set(direct_ext_fix.get(decl_name, set()))
            if decl_name in local_fix_names:
                blockers.add(f"local:{decl_name}")
            for dep in local_trans.get(decl_name, set()):
                blockers |= direct_ext_fix.get(dep, set())
                if dep in local_fix_names:
                    blockers.add(f"local:{dep}")
            return blockers

        f_inds_local_plain = sum(1 for r in file_ind_reports if r["fits_xing_unified_meta_local"])
        f_inds_trans_plain = 0
        f_inds_after = 0
        for r in file_ind_reports:
            if r["conforms_ind_desc"] and not non_conforming_blockers(r["name"]) and not fix_blockers(r["name"]):
                f_inds_after += 1
            if r["fits_xing_unified_meta_local"]:
                blk = non_plain_blockers(r["name"]) | fix_blockers(r["name"])
                if not blk:
                    f_inds_trans_plain += 1
                else:
                    locally_plain_but_blocked.append(
                        {"name": r["name"], "en_name": r["en_name"], "file": rel, "blocked_by": sorted(blk)}
                    )

        f_laws_before = [
            d for d in gast.theorems if not non_plain_blockers(d.name) and not fix_blockers(d.name)
        ]
        f_laws_after = [
            d for d in gast.theorems if not non_conforming_blockers(d.name) and not fix_blockers(d.name)
        ]
        f_defs_before = [
            d for d in gast.defs if not non_plain_blockers(d.name) and not fix_blockers(d.name)
        ]
        f_defs_after = [
            d for d in gast.defs if not non_conforming_blockers(d.name) and not fix_blockers(d.name)
        ]
        f_ex_before = [
            d for d in gast.examples if not non_plain_blockers(d.name) and not fix_blockers(d.name)
        ]
        f_ex_after = [
            d for d in gast.examples if not non_conforming_blockers(d.name) and not fix_blockers(d.name)
        ]

        for d in f_laws_before:
            laws_before_list.append({"name": d.name, "en_name": d.en_name, "file": rel})

        total_defs += len(gast.defs)
        total_laws += len(gast.theorems)
        total_examples += len(gast.examples)
        total_states += sum(len(s[0]) for s in gast.states)
        total_inds_local_plain += f_inds_local_plain
        total_inds_trans_plain += f_inds_trans_plain
        total_inds_after += f_inds_after
        total_laws_before += len(f_laws_before)
        total_laws_after += len(f_laws_after)
        total_defs_before += len(f_defs_before)
        total_defs_after += len(f_defs_after)
        total_examples_before += len(f_ex_before)
        total_examples_after += len(f_ex_after)

        per_file_reports.append(
            {
                "file": rel,
                "inductives": len(file_ind_reports),
                "inductives_ind_desc": sum(1 for r in file_ind_reports if r["conforms_ind_desc"]),
                "inductives_plain_local": f_inds_local_plain,
                "inductives_plain_transitive": f_inds_trans_plain,
                "defs": len(gast.defs),
                "laws": len(gast.theorems),
                "laws_before_xing_unified_meta": len(f_laws_before),
                "laws_after_xing_desc": len(f_laws_after),
                "examples": len(gast.examples),
                "states": sum(len(s[0]) for s in gast.states),
            }
        )

    ind_summary = _summarize_inductive_reports(all_ind_reports)
    total_inds = len(all_ind_reports)
    total_decls = total_inds + total_defs + total_laws + total_examples
    total_items_before = total_inds_trans_plain + total_defs_before + total_laws_before + total_examples_before
    total_items_after = (
        total_inds_after
        + total_defs_after
        + total_laws_after
        + total_examples_after
    )

    return {
        "files_count": len(gwen_paths),
        "files_with_inductives": sum(1 for r in per_file_reports if r["inductives"] > 0),
        "statement_counts": dict(sorted(stmt_totals.items())),
        "declarations_count": total_decls,
        "inductives_count": total_inds,
        "defs_count": total_defs,
        "laws_count": total_laws,
        "examples_count": total_examples,
        "state_binders_count": total_states,
        "fix_items_count": len(all_fix_items),
        "fix_items": all_fix_items,
        "inductives_summary": ind_summary,
        "coverage_comparison": {
            "before_xing_unified_meta": {
                "plain_inductive_families_local": _format_share(total_inds_local_plain, total_inds),
                "plain_inductive_families_transitive": _format_share(total_inds_trans_plain, total_inds),
                "locally_plain_but_transitively_blocked": locally_plain_but_blocked,
                "defs_covered_transitive": _format_share(total_defs_before, total_defs),
                "laws_covered_transitive": _format_share(total_laws_before, total_laws),
                "examples_covered_transitive": _format_share(total_examples_before, total_examples),
                "all_decls_covered_transitive": _format_share(total_items_before, total_decls),
                "laws_in_plain_fragment": laws_before_list,
            },
            "after_xing_desc": {
                "inductive_families_covered": _format_share(
                    total_inds_after, total_inds
                ),
                "defs_covered": _format_share(total_defs_after, total_defs),
                "laws_covered": _format_share(total_laws_after, total_laws),
                "examples_covered": _format_share(total_examples_after, total_examples),
                "all_decls_covered": _format_share(total_items_after, total_decls),
                "non_conforming_families": ind_summary["ind_desc_non_conforming"],
                "fix_items": all_fix_items,
            },
        },
        "per_file": per_file_reports,
        "families": all_ind_reports,
    }


def run_full_audit(repo_root: Path) -> dict[str, Any]:
    """Run the complete KERNEL-0 §2.3 IndDesc audit across both .wenz and .gwen corpora."""
    (
        wenz_res,
        wenz_sym_to_decl,
        wenz_trans_deps,
        wenz_non_plain_inds,
        wenz_non_conforming_inds,
        wenz_fix_names,
        wenz_decl_env,
    ) = audit_wenz_corpus(repo_root)
    gwen_res = audit_gwen_corpus(
        repo_root,
        wenz_sym_to_decl,
        wenz_trans_deps,
        wenz_non_plain_inds,
        wenz_decl_env,
        wenz_non_conforming_inds=wenz_non_conforming_inds,
        wenz_fix_names=wenz_fix_names,
    )

    combined_families = wenz_res["families"] + gwen_res["families"]
    combined_ind_summary = _summarize_inductive_reports(combined_families)
    total_laws = wenz_res["kind_counts"].get("律", 0) + gwen_res["laws_count"]
    laws_before = (
        wenz_res["coverage_comparison"]["before_xing_unified_meta"]["laws_covered_transitive"]["count"]
        + gwen_res["coverage_comparison"]["before_xing_unified_meta"]["laws_covered_transitive"]["count"]
    )
    laws_after = (
        wenz_res["coverage_comparison"]["after_xing_desc"]["laws_covered"]["count"]
        + gwen_res["coverage_comparison"]["after_xing_desc"]["laws_covered"]["count"]
    )

    all_ok = (
        wenz_res["inductives_summary"]["ind_desc_non_conforming_count"] == 0
        and gwen_res["inductives_summary"]["ind_desc_non_conforming_count"] == 0
        and wenz_res["fix_items_count"] == 0
        and gwen_res["fix_items_count"] == 0
        and wenz_res["inductives_summary"]["large_elim"]["large_elim_undetermined"] == 0
        and gwen_res["inductives_summary"]["large_elim"]["large_elim_undetermined"] == 0
    )

    return {
        "schema_version": SCHEMA_VERSION,
        "ok": all_ok,
        "combined_summary": {
            "total_inductive_families": len(combined_families),
            "ind_desc_conforming": combined_ind_summary["ind_desc_conforming"],
            "ind_desc_non_conforming_count": combined_ind_summary["ind_desc_non_conforming_count"],
            "fix_items_count": wenz_res["fix_items_count"] + gwen_res["fix_items_count"],
            "large_elim": combined_ind_summary["large_elim"],
            "universe_levels": combined_ind_summary["universe_levels"],
            "laws_before_xing_unified_meta": _format_share(laws_before, total_laws),
            "laws_after_xing_desc": _format_share(laws_after, total_laws),
        },
        "wenz": wenz_res,
        "gwen": gwen_res,
    }


def render_markdown_table(report: dict[str, Any]) -> str:
    """Render a compact Markdown summary table of the full audit."""
    w = report["wenz"]
    g = report["gwen"]
    c = report["combined_summary"]
    wb = w["coverage_comparison"]["before_xing_unified_meta"]
    wa = w["coverage_comparison"]["after_xing_desc"]
    gb = g["coverage_comparison"]["before_xing_unified_meta"]
    ga = g["coverage_comparison"]["after_xing_desc"]
    wi = w["inductives_summary"]
    gi = g["inductives_summary"]

    lines = [
        "# KERNEL-0 §2.3 `IndDesc` Corpus Coverage Audit",
        "",
        f"- Overall `ok`: `{report['ok']}` (non-conforming families: `{c['ind_desc_non_conforming_count']}`, `Fix` items: `{c['fix_items_count']}`; measures structural/dependency conformance to `IndDesc`, not full Lean type-checking)",
        "",
        "| Metric | `.wenz` (5 native files) | `.gwen` (21 general files) | Combined |",
        "|---|---:|---:|---:|",
        f"| Total inductive families | {wi['total_families']} | {gi['total_families']} | {c['total_inductive_families']} |",
        f"| `IndDesc`-conforming (`After`) | {wi['ind_desc_conforming']['count']}/{wi['ind_desc_conforming']['total']} ({wi['ind_desc_conforming']['pct']}) | {gi['ind_desc_conforming']['count']}/{gi['ind_desc_conforming']['total']} ({gi['ind_desc_conforming']['pct']}) | {c['ind_desc_conforming']['count']}/{c['ind_desc_conforming']['total']} ({c['ind_desc_conforming']['pct']}) |",
        f"| Plain families locally (`0p/0i/non-dep`) | {wb['plain_inductive_families_local']['count']}/{wb['plain_inductive_families_local']['total']} ({wb['plain_inductive_families_local']['pct']}) | {gb['plain_inductive_families_local']['count']}/{gb['plain_inductive_families_local']['total']} ({gb['plain_inductive_families_local']['pct']}) | {wb['plain_inductive_families_local']['count'] + gb['plain_inductive_families_local']['count']}/{c['total_inductive_families']} |",
        f"| Plain families transitively (`Before`) | {wb['plain_inductive_families_transitive']['count']}/{wb['plain_inductive_families_transitive']['total']} ({wb['plain_inductive_families_transitive']['pct']}) | {gb['plain_inductive_families_transitive']['count']}/{gb['plain_inductive_families_transitive']['total']} ({gb['plain_inductive_families_transitive']['pct']}) | {wb['plain_inductive_families_transitive']['count'] + gb['plain_inductive_families_transitive']['count']}/{c['total_inductive_families']} |",
        f"| `largeElim = true` / `false` | {wi['large_elim']['large_elim_true']} / {wi['large_elim']['large_elim_false']} | {gi['large_elim']['large_elim_true']} / {gi['large_elim']['large_elim_false']} | {c['large_elim']['large_elim_true']} / {c['large_elim']['large_elim_false']} |",
        f"| Laws (`律`/`律曰`) `Before` (`XingUnifiedMeta`) | {wb['laws_covered_transitive']['count']}/{wb['laws_covered_transitive']['total']} ({wb['laws_covered_transitive']['pct']}) | {gb['laws_covered_transitive']['count']}/{gb['laws_covered_transitive']['total']} ({gb['laws_covered_transitive']['pct']}) | {c['laws_before_xing_unified_meta']['count']}/{c['laws_before_xing_unified_meta']['total']} ({c['laws_before_xing_unified_meta']['pct']}) |",
        f"| Laws (`律`/`律曰`) `After` (`XingDesc`) | {wa['laws_covered']['count']}/{wa['laws_covered']['total']} ({wa['laws_covered']['pct']}) | {ga['laws_covered']['count']}/{ga['laws_covered']['total']} ({ga['laws_covered']['pct']}) | {c['laws_after_xing_desc']['count']}/{c['laws_after_xing_desc']['total']} ({c['laws_after_xing_desc']['pct']}) |",
        f"| All items `Before` → `After` | {wb['all_items_covered_transitive']['count']} → {wa['all_items_covered']['count']} / {w['declarations_count']} | {gb['all_decls_covered_transitive']['count']} → {ga['all_decls_covered']['count']} / {g['declarations_count']} | {wb['all_items_covered_transitive']['count'] + gb['all_decls_covered_transitive']['count']} → {wa['all_items_covered']['count'] + ga['all_decls_covered']['count']} / {w['declarations_count'] + g['declarations_count']} |",
        f"| `Fix` (`驻`/`fix`) items | {w['fix_items_count']} | {g['fix_items_count']} | {c['fix_items_count']} |",
        f"| Max univ params / max `succ` depth | {wi['universe_levels']['max_univ_params']} / {wi['universe_levels']['max_decl_succ_depth']} | {gi['universe_levels']['max_univ_params']} / {gi['universe_levels']['max_decl_succ_depth']} | {c['universe_levels']['max_univ_params']} / {c['universe_levels']['max_decl_succ_depth']} |",
    ]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Mechanically audit all .wenz and .gwen inductive families against KERNEL-0 §2.3 IndDesc."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory (defaults to two levels above this script).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full deterministic JSON report to stdout.",
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="When combined with --json, omit the per-family detailed lists.",
    )
    args = parser.parse_args(argv)
    report = run_full_audit(args.repo_root.resolve())
    if args.json:
        out_obj = dict(report)
        if args.summary_only:
            out_obj["wenz"] = {k: v for k, v in report["wenz"].items() if k != "families"}
            out_obj["gwen"] = {k: v for k, v in report["gwen"].items() if k != "families"}
        print(json.dumps(out_obj, ensure_ascii=False, indent=2))
    else:
        print(render_markdown_table(report))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
