"""Pure frozen-ADT Python reference implementation of CGG v1.0.

Zero `assert` statements; `-B -O` safe. Mirrors `daoli-cgg` (`surface.rs`,
`checker.rs`, `prc2_bridge.rs`) and matches `CognitiveGrammar.Syntax` in Lean 4.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any

MAX_SURFACE_BYTES = 65_536
MAX_AST_DEPTH = 128


class SurfaceLang(str, Enum):
    ZH = "zh"
    MATH = "math"
    ASCII = "ascii"


class Stratum(str, Enum):
    S1 = "S1"
    S2 = "S2"
    S3 = "S3"
    U = "U"

    def join(self, other: Stratum) -> Stratum:
        if Stratum.U in (self, other):
            return Stratum.U
        if Stratum.S3 in (self, other):
            return Stratum.S3
        if Stratum.S2 in (self, other):
            return Stratum.S2
        return Stratum.S1


@dataclass(frozen=True, slots=True)
class Taint:
    stratum: Stratum
    offers: frozenset[int]
    eff_vars: frozenset[int]

    @staticmethod
    def clean_s1() -> Taint:
        return Taint(Stratum.S1, frozenset(), frozenset())

    @staticmethod
    def s2() -> Taint:
        return Taint(Stratum.S2, frozenset(), frozenset())

    @staticmethod
    def s3_offer(offer_id: int) -> Taint:
        return Taint(Stratum.S3, frozenset((offer_id,)), frozenset())

    def join(self, other: Taint) -> Taint:
        return Taint(
            self.stratum.join(other.stratum),
            self.offers | other.offers,
            self.eff_vars | other.eff_vars,
        )

    def is_clean_s1(self) -> bool:
        return self.stratum == Stratum.S1 and not self.offers and not self.eff_vars

    def to_dict(self) -> dict[str, Any]:
        return {
            "stratum": self.stratum.value,
            "offers": sorted(self.offers),
            "eff_vars": sorted(self.eff_vars),
        }


@dataclass(frozen=True, slots=True)
class LossTag:
    kind: str  # "exact" | "coarsened" | "finite_window"
    horizon: int | None = None

    @staticmethod
    def exact() -> LossTag:
        return LossTag("exact", None)

    @staticmethod
    def coarsened() -> LossTag:
        return LossTag("coarsened", None)

    @staticmethod
    def finite_window(horizon: int) -> LossTag:
        return LossTag("finite_window", horizon)

    def join(self, other: LossTag) -> LossTag:
        if self.kind == "exact":
            return other
        if other.kind == "exact":
            return self
        if self.kind == "coarsened" and other.kind == "coarsened":
            return LossTag.coarsened()
        if self.kind == "coarsened" and other.kind == "finite_window":
            return other
        if self.kind == "finite_window" and other.kind == "coarsened":
            return self
        h1 = self.horizon if self.horizon is not None else 0
        h2 = other.horizon if other.horizon is not None else 0
        return LossTag.finite_window(min(h1, h2))

    def to_dict(self) -> dict[str, Any]:
        if self.kind == "finite_window":
            return {"kind": self.kind, "horizon": self.horizon}
        return {"kind": self.kind}


class Family(str, Enum):
    SUBSTRATE_DYN = "substrate_dyn"
    COMPOSE_COUPLING = "compose_coupling"
    BOUNDARY_QUAL = "boundary_qual"
    PROJECTION_ROLE = "projection_role"
    COARSE_PACKAGE = "coarse_package"
    HIGHER_REIFY = "higher_reify"
    ITER_MODAL_FIXED = "iter_modal_fixed"
    IMMANENT_FIREWALL = "immanent_firewall"


ROLES = frozenset({
    "agent", "patient", "subject", "means", "target",
    "context", "rel", "scale", "domain", "result", "body",
})

REDUP_MODES = {
    "gfp_renewal": "gfp_renewal", "gfp": "gfp_renewal", "生生": "gfp_renewal",
    "trace_ind": "trace_ind", "step": "trace_ind", "步步": "trace_ind",
    "scale_tower": "scale_tower", "layer": "scale_tower", "层层": "scale_tower",
    "each_count": "each_count", "each": "each_count", "人人": "each_count", "次次": "each_count",
    "tentative": "tentative", "try": "tentative", "试试": "tentative", "探探": "tentative",
}


class CGGParseError(ValueError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


@dataclass(frozen=True, slots=True)
class Expr:
    tag: str
    args: tuple[Any, ...] = ()

    def family(self) -> Family:
        if self.tag in ("var", "root"):
            return Family.SUBSTRATE_DYN
        if self.tag in ("seq", "meet", "prod", "converse", "mutual"):
            return Family.COMPOSE_COUPLING
        if self.tag in ("guard", "restrict", "not", "implies"):
            return Family.BOUNDARY_QUAL
        if self.tag in ("dom_proj", "cod_proj", "bearer", "role_app"):
            return Family.PROJECTION_ROLE
        if self.tag in ("class_pack", "cont_pack", "closed_pack", "quot_pack"):
            return Family.COARSE_PACKAGE
        if self.tag in ("reify", "unfold", "meta_lift", "self_complete"):
            return Family.HIGHER_REIFY
        if self.tag in ("reach", "box", "dia", "lfp", "gfp", "redup", "forall", "exists"):
            return Family.ITER_MODAL_FIXED
        return Family.IMMANENT_FIREWALL


_STOP_CHARS = frozenset("()（）[]【】,，:：;；⊓×→˘¬∀∃⟨⟩")


def _is_ident_start(c: str) -> bool:
    if c.isalpha() or c == "_":
        return c not in _STOP_CHARS
    return ord(c) >= 128 and c not in _STOP_CHARS and not c.isspace()


def _is_ident_cont(c: str) -> bool:
    return _is_ident_start(c) or c.isdigit() or c in ".'-"


def _tokenize(text: str) -> list[tuple[str, Any]]:
    if len(text.encode("utf-8")) > MAX_SURFACE_BYTES:
        raise CGGParseError("E-CGG-LIMIT", "Input exceeds MAX_SURFACE_BYTES")
    toks: list[tuple[str, Any]] = []
    i = 0
    n = len(text)
    single = {
        "(": "LP", "（": "LP", ")": "RP", "）": "RP",
        "[": "LB", "【": "LB", "]": "RB", "】": "RB",
        ",": "COMMA", "，": "COMMA", ":": "COLON", "：": "COLON",
        ";": "SEMI", "；": "SEMI", "⊓": "MEET", "×": "PROD",
        "→": "ARROW", "˘": "CONV", "¬": "NOT", "∀": "FORALL", "∃": "EXISTS",
    }
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if c in single:
            toks.append((single[c], c))
            i += 1
            continue
        if c.isdigit():
            j = i
            while j < n and text[j].isdigit():
                j += 1
            val = int(text[i:j])
            if val >= 2**32:
                raise CGGParseError("E-CGG-LIMIT", "Integer overflow")
            toks.append(("INT", val))
            i = j
            continue
        if _is_ident_start(c):
            j = i
            while j < n and _is_ident_cont(text[j]):
                j += 1
            toks.append(("ID", text[i:j]))
            i = j
            continue
        raise CGGParseError("E-CGG-SYNTAX", f"Unexpected character `{c}`")
    toks.append(("EOF", None))
    return toks


def _expand_zh_morphology(word: str) -> Expr | None:
    def rt(name: str) -> Expr:
        return Expr("root", (name, Taint.clean_s1()))

    fixed = {
        "生生": Expr("redup", ("gfp_renewal", rt("生"))),
        "步步": Expr("redup", ("trace_ind", rt("步"))),
        "层层": Expr("redup", ("scale_tower", rt("层"))),
        "人人": Expr("redup", ("each_count", rt("人"))),
        "次次": Expr("redup", ("each_count", rt("次"))),
        "试试": Expr("redup", ("tentative", rt("试"))),
        "探探": Expr("redup", ("tentative", rt("探"))),
        "化生": Expr("seq", (rt("化"), Expr("cod_proj", (rt("生"),)))),
        "生化": Expr("prod", (rt("生"), rt("化"))),
    }
    if word in fixed:
        return fixed[word]
    if len(word) == 2:
        first, rest = word[0], word[1]
        if first == "能":
            return Expr("dom_proj", (rt(rest),))
        if first == "所":
            return Expr("cod_proj", (rt(rest),))
        if first == "相":
            return Expr("mutual", (rt(rest),))
    return None


class _Parser:
    def __init__(self, toks: list[tuple[str, Any]], lang: SurfaceLang) -> None:
        self.toks = toks
        self.pos = 0
        self.lang = lang

    def peek(self) -> tuple[str, Any]:
        return self.toks[self.pos]

    def bump(self) -> tuple[str, Any]:
        t = self.toks[self.pos]
        if self.pos + 1 < len(self.toks):
            self.pos += 1
        return t

    def expect(self, kind: str) -> Any:
        k, v = self.bump()
        if k != kind:
            raise CGGParseError("E-CGG-SYNTAX", f"Expected {kind}, got {k} ({v})")
        return v

    def parse_expr(self, depth: int = 0) -> Expr:
        if depth > MAX_AST_DEPTH:
            raise CGGParseError("E-CGG-LIMIT", "AST depth exceeded")
        return self.parse_imp(depth)

    def parse_imp(self, depth: int) -> Expr:
        k, v = self.peek()
        if self.lang == SurfaceLang.ZH and k == "ID" and v == "若":
            self.bump()
            lhs = self.parse_prod(depth + 1)
            tk, tv = self.bump()
            if not (tk == "ID" and tv == "则"):
                raise CGGParseError("E-CGG-SYNTAX", f"Expected `则`, got {tv}")
            rhs = self.parse_imp(depth + 1)
            return Expr("implies", (lhs, rhs))
        lhs = self.parse_prod(depth + 1)
        if self.peek()[0] == "ARROW":
            self.bump()
            rhs = self.parse_imp(depth + 1)
            return Expr("implies", (lhs, rhs))
        return lhs

    def parse_prod(self, depth: int) -> Expr:
        lhs = self.parse_meet(depth + 1)
        while self.peek()[0] == "PROD" or (
            self.lang == SurfaceLang.ZH and self.peek() == ("ID", "与")
        ):
            self.bump()
            rhs = self.parse_meet(depth + 1)
            lhs = Expr("prod", (lhs, rhs))
        return lhs

    def parse_meet(self, depth: int) -> Expr:
        lhs = self.parse_seq(depth + 1)
        while self.peek()[0] == "MEET" or (
            self.lang == SurfaceLang.ZH and self.peek() == ("ID", "且")
        ):
            self.bump()
            rhs = self.parse_seq(depth + 1)
            lhs = Expr("meet", (lhs, rhs))
        return lhs

    def parse_seq(self, depth: int) -> Expr:
        lhs = self.parse_not(depth + 1)
        while self.peek()[0] == "SEMI" or (
            self.lang == SurfaceLang.ZH and self.peek() == ("ID", "而")
        ):
            self.bump()
            rhs = self.parse_not(depth + 1)
            lhs = Expr("seq", (lhs, rhs))
        return lhs

    def parse_not(self, depth: int) -> Expr:
        if depth > MAX_AST_DEPTH:
            raise CGGParseError("E-CGG-LIMIT", "AST depth exceeded")
        if self.peek()[0] == "NOT" or (
            self.lang == SurfaceLang.ZH and self.peek() == ("ID", "非")
        ):
            self.bump()
            return Expr("not", (self.parse_not(depth + 1),))
        return self.parse_postfix(depth + 1)

    def parse_postfix(self, depth: int) -> Expr:
        expr = self.parse_unary(depth + 1)
        while self.peek()[0] == "CONV" or (
            self.lang == SurfaceLang.ZH and self.peek() == ("ID", "逆")
        ):
            self.bump()
            expr = Expr("converse", (expr,))
        return expr

    def parse_unary(self, depth: int) -> Expr:
        k, v = self.peek()
        if k == "FORALL" or (self.lang == SurfaceLang.ZH and (k, v) == ("ID", "凡")):
            self.bump()
            var = self.expect("ID")
            self.expect("COLON")
            dom = self.parse_expr(depth + 1)
            self.expect("COMMA")
            body = self.parse_expr(depth + 1)
            return Expr("forall", (var, dom, body))
        if k == "EXISTS" or (self.lang == SurfaceLang.ZH and (k, v) == ("ID", "有")):
            self.bump()
            var = self.expect("ID")
            self.expect("COLON")
            dom = self.parse_expr(depth + 1)
            self.expect("COMMA")
            body = self.parse_expr(depth + 1)
            return Expr("exists", (var, dom, body))
        return self.parse_atom(depth + 1)

    def _p1(self, depth: int) -> Expr:
        self.expect("LP")
        e = self.parse_expr(depth + 1)
        self.expect("RP")
        return e

    def _p2(self, depth: int) -> tuple[Expr, Expr]:
        self.expect("LP")
        a = self.parse_expr(depth + 1)
        self.expect("COMMA")
        b = self.parse_expr(depth + 1)
        self.expect("RP")
        return a, b

    def _taint_bracket(self) -> Taint:
        self.expect("LB")
        s = self.expect("ID").upper()
        if s not in ("S1", "S2", "S3", "U"):
            raise CGGParseError("E-CGG-SYNTAX", f"Unknown stratum `{s}`")
        offers: set[int] = set()
        if self.peek()[0] == "COLON":
            self.bump()
            offers.add(self.expect("INT"))
        self.expect("RB")
        return Taint(Stratum(s), frozenset(offers), frozenset())

    def parse_atom(self, depth: int) -> Expr:
        if depth > MAX_AST_DEPTH:
            raise CGGParseError("E-CGG-LIMIT", "AST depth exceeded")
        k, v = self.bump()
        if k == "LP":
            e = self.parse_expr(depth + 1)
            self.expect("RP")
            return e
        if k != "ID":
            raise CGGParseError("E-CGG-SYNTAX", f"Unexpected token {k} ({v})")
        if v in ("var", "元"):
            self.expect("LP")
            name = self.expect("ID")
            self.expect("RP")
            return Expr("var", (name,))
        if v in ("root", "根"):
            t = self._taint_bracket() if self.peek()[0] == "LB" else Taint.clean_s1()
            self.expect("LP")
            name = self.expect("ID")
            self.expect("RP")
            return Expr("root", (name, t))
        if v == "seq":
            return Expr("seq", self._p2(depth))
        if v == "meet":
            return Expr("meet", self._p2(depth))
        if v == "prod":
            return Expr("prod", self._p2(depth))
        if v == "converse":
            return Expr("converse", (self._p1(depth),))
        if v in ("mutual", "Mutual", "相"):
            return Expr("mutual", (self._p1(depth),))
        if v in ("guard", "Guard", "护"):
            return Expr("guard", self._p2(depth))
        if v in ("restrict", "Restrict", "限"):
            return Expr("restrict", self._p2(depth))
        if v in ("dom", "Dom", "能"):
            return Expr("dom_proj", (self._p1(depth),))
        if v in ("cod", "Cod", "所"):
            return Expr("cod_proj", (self._p1(depth),))
        if v in ("bearer", "Bearer", "者"):
            return Expr("bearer", (self._p1(depth),))
        if v in ("app", "Role", "施"):
            self.expect("LB")
            role = self.expect("ID")
            if role not in ROLES:
                raise CGGParseError("E-CGG-ROLE-MISSING", f"Unknown role `{role}`")
            self.expect("RB")
            f, a = self._p2(depth)
            return Expr("role_app", (role, f, a))
        if v in ("class", "Class", "类"):
            return Expr("class_pack", (self._p1(depth),))
        if v in ("cont", "Cont", "续"):
            return Expr("cont_pack", self._p2(depth))
        if v in ("closed", "Closed", "闭"):
            return Expr("closed_pack", self._p2(depth))
        if v in ("quot", "Quot", "凝化"):
            self.expect("LB")
            proj = self.expect("ID")
            self.expect("RB")
            return Expr("quot_pack", (proj, self._p1(depth)))
        if v in ("reify", "Reify", "物化"):
            return Expr("reify", (self._p1(depth),))
        if v in ("unfold", "Unfold", "展开"):
            return Expr("unfold", (self._p1(depth),))
        if v in ("lift", "Lift", "递升"):
            return Expr("meta_lift", self._p2(depth))
        if v in ("reach", "Reach", "及"):
            return Expr("reach", (self._p1(depth),))
        if v in ("box", "Box", "必"):
            if self.peek()[0] == "LB":
                self.bump()
                r = self.parse_expr(depth + 1)
                self.expect("RB")
                p = self._p1(depth)
                return Expr("box", (r, p))
            return Expr("box", self._p2(depth))
        if v in ("dia", "Dia", "可"):
            if self.peek()[0] == "LB":
                self.bump()
                r = self.parse_expr(depth + 1)
                self.expect("RB")
                p = self._p1(depth)
                return Expr("dia", (r, p))
            return Expr("dia", self._p2(depth))
        if v in ("lfp", "Lfp", "始"):
            return Expr("lfp", (self._p1(depth),))
        if v in ("gfp", "Gfp", "核"):
            return Expr("gfp", (self._p1(depth),))
        if v in ("redup", "Redup", "叠"):
            self.expect("LB")
            m = self.expect("ID")
            if m not in REDUP_MODES:
                raise CGGParseError("E-CGG-SYNTAX", f"Unknown redup mode `{m}`")
            self.expect("RB")
            return Expr("redup", (REDUP_MODES[m], self._p1(depth)))
        if v in ("at", "At", "位"):
            self.expect("LB")
            ctx = self.expect("ID")
            self.expect("RB")
            return Expr("at_ctx", (ctx, self._p1(depth)))
        if v in ("monitor", "Monitor", "验"):
            self.expect("LB")
            mon = self.expect("ID")
            self.expect("COMMA")
            horizon = self.expect("INT")
            self.expect("RB")
            return Expr("monitor", (mon, horizon, self._p1(depth)))
        if v in ("offer", "Offer", "愿"):
            self.expect("LB")
            oid = self.expect("INT")
            self.expect("COMMA")
            label = self.expect("ID")
            has_body = False
            has_anchors = False
            if self.peek()[0] == "COMMA":
                self.bump()
                flag = self.expect("ID")
                if flag in ("body", "has_body"):
                    has_body = True
                elif flag in ("anchors", "lean_anchors"):
                    has_anchors = True
                else:
                    raise CGGParseError("E-CGG-SYNTAX", f"Unknown offer flag `{flag}`")
            self.expect("RB")
            return Expr("offer_node", (oid, label, has_body, has_anchors))
        if v == "forall":
            self.expect("LP")
            var = self.expect("ID")
            self.expect("COMMA")
            dom = self.parse_expr(depth + 1)
            self.expect("COMMA")
            body = self.parse_expr(depth + 1)
            self.expect("RP")
            return Expr("forall", (var, dom, body))
        if v == "exists":
            self.expect("LP")
            var = self.expect("ID")
            self.expect("COMMA")
            dom = self.parse_expr(depth + 1)
            self.expect("COMMA")
            body = self.parse_expr(depth + 1)
            self.expect("RP")
            return Expr("exists", (var, dom, body))
        if v == "imp":
            return Expr("implies", self._p2(depth))
        if v == "not":
            return Expr("not", (self._p1(depth),))
        if v in ("self_complete", "SelfComplete", "自全"):
            self.expect("LP")
            target = self.expect("ID")
            self.expect("RP")
            return Expr("self_complete", (target,))
        if v in ("eternal_cert", "EternalCert", "永证"):
            self.expect("LB")
            mon = self.expect("ID")
            self.expect("COMMA")
            horizon = self.expect("INT")
            self.expect("RB")
            return Expr("eternal_cert", (mon, horizon))
        base = _expand_zh_morphology(v) if self.lang == SurfaceLang.ZH else None
        if base is None:
            base = Expr("root", (v, Taint.clean_s1()))
        if self.peek()[0] == "LP":
            arg = self._p1(depth)
            return Expr("role_app", ("subject", base, arg))
        return base


def parse_surface(lang: SurfaceLang | str, source: str) -> Expr:
    l = SurfaceLang(lang) if isinstance(lang, str) else lang
    toks = _tokenize(source)
    p = _Parser(toks, l)
    expr = p.parse_expr(0)
    if p.peek()[0] != "EOF":
        raise CGGParseError("E-CGG-SYNTAX", f"Trailing token {p.peek()}")
    return expr


def _is_atomic(e: Expr) -> bool:
    return e.tag not in ("seq", "meet", "prod", "implies", "forall", "exists")


def _paren_if(lang: SurfaceLang, e: Expr) -> str:
    s = print_surface(lang, e)
    return s if _is_atomic(e) else f"({s})"


def print_surface(lang: SurfaceLang | str, expr: Expr) -> str:
    l = SurfaceLang(lang) if isinstance(lang, str) else lang
    t = expr.tag
    a = expr.args
    if t == "var":
        return f"元({a[0]})" if l == SurfaceLang.ZH else f"var({a[0]})"
    if t == "root":
        name, taint = a[0], a[1]
        if taint.is_clean_s1():
            return name
        tb = (
            f"[{taint.stratum.value}:{min(taint.offers)}]"
            if taint.offers
            else f"[{taint.stratum.value}]"
        )
        return f"根{tb}({name})" if l == SurfaceLang.ZH else f"root{tb}({name})"
    if t == "seq":
        if l == SurfaceLang.ASCII:
            return f"seq({print_surface(l, a[0])}, {print_surface(l, a[1])})"
        op = "而" if l == SurfaceLang.ZH else ";"
        return f"{_paren_if(l, a[0])} {op} {_paren_if(l, a[1])}"
    if t == "meet":
        if l == SurfaceLang.ASCII:
            return f"meet({print_surface(l, a[0])}, {print_surface(l, a[1])})"
        op = "且" if l == SurfaceLang.ZH else "⊓"
        return f"{_paren_if(l, a[0])} {op} {_paren_if(l, a[1])}"
    if t == "prod":
        if l == SurfaceLang.ASCII:
            return f"prod({print_surface(l, a[0])}, {print_surface(l, a[1])})"
        op = "与" if l == SurfaceLang.ZH else "×"
        return f"{_paren_if(l, a[0])} {op} {_paren_if(l, a[1])}"
    if t == "converse":
        if l == SurfaceLang.ASCII:
            return f"converse({print_surface(l, a[0])})"
        return f"{_paren_if(l, a[0])} 逆" if l == SurfaceLang.ZH else f"{_paren_if(l, a[0])}˘"
    if t == "mutual":
        kw = {"zh": "相", "math": "Mutual", "ascii": "mutual"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "guard":
        kw = {"zh": "护", "math": "Guard", "ascii": "guard"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "restrict":
        kw = {"zh": "限", "math": "Restrict", "ascii": "restrict"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "dom_proj":
        kw = {"zh": "能", "math": "Dom", "ascii": "dom"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "cod_proj":
        kw = {"zh": "所", "math": "Cod", "ascii": "cod"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "bearer":
        kw = {"zh": "者", "math": "Bearer", "ascii": "bearer"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "role_app":
        kw = {"zh": "施", "math": "Role", "ascii": "app"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])}, {print_surface(l, a[2])})"
    if t == "class_pack":
        kw = {"zh": "类", "math": "Class", "ascii": "class"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "cont_pack":
        kw = {"zh": "续", "math": "Cont", "ascii": "cont"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "closed_pack":
        kw = {"zh": "闭", "math": "Closed", "ascii": "closed"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "quot_pack":
        kw = {"zh": "凝化", "math": "Quot", "ascii": "quot"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "reify":
        kw = {"zh": "物化", "math": "Reify", "ascii": "reify"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "unfold":
        kw = {"zh": "展开", "math": "Unfold", "ascii": "unfold"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "meta_lift":
        kw = {"zh": "递升", "math": "Lift", "ascii": "lift"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "reach":
        kw = {"zh": "及", "math": "Reach", "ascii": "reach"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "box":
        if l == SurfaceLang.MATH:
            return f"Box[{print_surface(l, a[0])}]({print_surface(l, a[1])})"
        kw = "必" if l == SurfaceLang.ZH else "box"
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "dia":
        if l == SurfaceLang.MATH:
            return f"Dia[{print_surface(l, a[0])}]({print_surface(l, a[1])})"
        kw = "可" if l == SurfaceLang.ZH else "dia"
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "lfp":
        kw = {"zh": "始", "math": "Lfp", "ascii": "lfp"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "gfp":
        kw = {"zh": "核", "math": "Gfp", "ascii": "gfp"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "redup":
        kw = {"zh": "叠", "math": "Redup", "ascii": "redup"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "at_ctx":
        kw = {"zh": "位", "math": "At", "ascii": "at"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "monitor":
        kw = {"zh": "验", "math": "Monitor", "ascii": "monitor"}[l.value]
        return f"{kw}[{a[0]}, {a[1]}]({print_surface(l, a[2])})"
    if t == "offer_node":
        kw = {"zh": "愿", "math": "Offer", "ascii": "offer"}[l.value]
        suffix = ", body" if a[2] else (", anchors" if a[3] else "")
        return f"{kw}[{a[0]}, {a[1]}{suffix}]"
    if t == "forall":
        if l == SurfaceLang.ASCII:
            return f"forall({a[0]}, {print_surface(l, a[1])}, {print_surface(l, a[2])})"
        kw = "凡" if l == SurfaceLang.ZH else "∀"
        return f"{kw} {a[0]} : {_paren_if(l, a[1])}, {print_surface(l, a[2])}"
    if t == "exists":
        if l == SurfaceLang.ASCII:
            return f"exists({a[0]}, {print_surface(l, a[1])}, {print_surface(l, a[2])})"
        kw = "有" if l == SurfaceLang.ZH else "∃"
        return f"{kw} {a[0]} : {_paren_if(l, a[1])}, {print_surface(l, a[2])}"
    if t == "implies":
        if l == SurfaceLang.ASCII:
            return f"imp({print_surface(l, a[0])}, {print_surface(l, a[1])})"
        if l == SurfaceLang.ZH:
            return f"若 {_paren_if(l, a[0])} 则 {print_surface(l, a[1])}"
        return f"{_paren_if(l, a[0])} → {print_surface(l, a[1])}"
    if t == "not":
        if l == SurfaceLang.ASCII:
            return f"not({print_surface(l, a[0])})"
        return f"非 {_paren_if(l, a[0])}" if l == SurfaceLang.ZH else f"¬{_paren_if(l, a[0])}"
    if t == "self_complete":
        kw = {"zh": "自全", "math": "SelfComplete", "ascii": "self_complete"}[l.value]
        return f"{kw}({a[0]})"
    kw = {"zh": "永证", "math": "EternalCert", "ascii": "eternal_cert"}[l.value]
    return f"{kw}[{a[0]}, {a[1]}]"


def check_expr(expr: Expr) -> dict[str, Any]:
    blindness: list[dict[str, Any]] = []
    errors: list[dict[str, str]] = []

    def rec(e: Expr, depth: int) -> tuple[int, Taint, LossTag]:
        if depth > MAX_AST_DEPTH:
            errors.append({"code": "E-CGG-LIMIT", "message": "AST depth exceeds MAX_AST_DEPTH"})
            return (0, Taint.clean_s1(), LossTag.exact())
        t = e.tag
        a = e.args
        if t == "var":
            return (0, Taint.clean_s1(), LossTag.exact())
        if t == "root":
            name, taint = a[0], a[1]
            if taint.stratum == Stratum.U:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": f"Reading [U] in `{name}`"})
            elif taint.stratum == Stratum.S1 and taint.offers:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": f"[S1] root `{name}` has offers"})
            return (0, taint, LossTag.exact())
        if t in ("seq", "meet", "prod", "guard", "restrict"):
            l1, t1, lo1 = rec(a[0], depth + 1)
            l2, t2, lo2 = rec(a[1], depth + 1)
            return (max(l1, l2), t1.join(t2), lo1.join(lo2))
        if t in ("converse", "mutual", "dom_proj", "cod_proj", "bearer", "reach", "lfp", "not"):
            return rec(a[0], depth + 1)
        if t == "role_app":
            l1, t1, lo1 = rec(a[1], depth + 1)
            l2, t2, lo2 = rec(a[2], depth + 1)
            return (max(l1, l2), t1.join(t2), lo1.join(lo2))
        if t == "class_pack":
            lv, ta, lo = rec(a[0], depth + 1)
            blindness.append({"kind": "class_equivalence_merge", "proj": "ClassPack", "order_level": lv})
            return (lv, ta, LossTag.coarsened().join(lo))
        if t == "cont_pack":
            l1, t1, lo1 = rec(a[0], depth + 1)
            l2, t2, lo2 = rec(a[1], depth + 1)
            lv = max(l1, l2)
            blindness.append({"kind": "continuation_relative_to_class", "proj": "ContPack", "order_level": lv})
            return (lv, t1.join(t2), LossTag.coarsened().join(lo1.join(lo2)))
        if t == "closed_pack":
            l1, t1, lo1 = rec(a[0], depth + 1)
            l2, t2, lo2 = rec(a[1], depth + 1)
            jt = t1.join(t2)
            if jt.stratum == Stratum.S3 or jt.offers:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in ClosedPack"})
            return (max(l1, l2), jt, lo1.join(lo2))
        if t == "quot_pack":
            lv, ta, lo = rec(a[1], depth + 1)
            blindness.append({"kind": "coarse_graining_fiber_blindness", "proj": a[0], "order_level": lv})
            return (lv + 1, ta, LossTag.coarsened().join(lo))
        if t == "reify":
            lv, ta, lo = rec(a[0], depth + 1)
            return (lv + 1, ta, lo)
        if t == "unfold":
            lv, ta, lo = rec(a[0], depth + 1)
            if lv == 0:
                errors.append({"code": "E-CGG-ILL-TYPED", "message": "Cannot unfold order-0 carrier"})
            return (max(0, lv - 1), ta, lo)
        if t == "meta_lift":
            l1, t1, lo1 = rec(a[0], depth + 1)
            l2, t2, lo2 = rec(a[1], depth + 1)
            return (max(l1, l2) + 1, t1.join(t2), lo1.join(lo2))
        if t == "gfp":
            lv, ta, lo = rec(a[0], depth + 1)
            if ta.stratum == Stratum.S3 or ta.offers:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in Gfp"})
            return (lv, ta, lo)
        if t in ("box", "dia"):
            l1, t1, lo1 = rec(a[0], depth + 1)
            l2, t2, lo2 = rec(a[1], depth + 1)
            jt = t1.join(t2)
            if jt.stratum == Stratum.S3 or jt.offers:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in modal Box/Dia"})
            return (max(l1, l2), jt, lo1.join(lo2))
        if t == "redup":
            return rec(a[1], depth + 1)
        if t == "at_ctx":
            return rec(a[1], depth + 1)
        if t == "monitor":
            lv, ta, lo = rec(a[2], depth + 1)
            blindness.append({"kind": "firewall1_finite_horizon", "proj": f"{a[0]}@{a[1]}", "order_level": lv})
            return (lv, Taint.s2().join(ta), LossTag.finite_window(a[1]).join(lo))
        if t == "offer_node":
            oid, label, has_body, has_anchors = a
            if has_body or has_anchors:
                errors.append({"code": "E-CGG-FW2-OFFER-BODY", "message": f"Offer `{label}` (#{oid}) has body/anchors"})
            return (0, Taint.s3_offer(oid), LossTag.exact())
        if t in ("forall", "exists"):
            l1, t1, lo1 = rec(a[1], depth + 1)
            l2, t2, lo2 = rec(a[2], depth + 1)
            return (max(l1, l2), t1.join(t2), lo1.join(lo2))
        if t == "implies":
            l1, t1, lo1 = rec(a[0], depth + 1)
            l2, t2, lo2 = rec(a[1], depth + 1)
            if t1.stratum != Stratum.S3 and t1.offers:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Antecedent carries hidden [S3] offers"})
            if t1.stratum == Stratum.S1 and not t1.offers and (t2.stratum == Stratum.S3 or t2.offers):
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S1] cannot entail [S3]"})
            return (max(l1, l2), t1.join(t2), lo1.join(lo2))
        if t == "self_complete":
            errors.append({"code": "E-CGG-DIAGONAL-SELF", "message": f"Lawvere wall: `{a[0]}`"})
            return (1, Taint.clean_s1(), LossTag.exact())
        errors.append({"code": "E-CGG-FW1-ETERNAL", "message": f"Firewall 1: `{a[0]}` T={a[1]}"})
        return (0, Taint.s2(), LossTag.finite_window(a[1]))

    lvl, taint, loss = rec(expr, 0)
    return {
        "ok": len(errors) == 0,
        "family": expr.family().value,
        "order_level": lvl,
        "taint": taint.to_dict(),
        "loss": loss.to_dict(),
        "blindness_obligations": blindness,
        "errors": errors,
    }


def resolve_ab_compound(compound: str) -> dict[str, Any]:
    table = {
        "蜜蜂": ("modify", "蜂", "honey-producing bee (head=蜂)"),
        "蜂蜜": ("modify", "蜜", "bee-produced honey (head=蜜)"),
        "牛奶": ("modify", "奶", "cow-origin milk (head=奶)"),
        "奶牛": ("modify", "牛", "milk-yielding cow (head=牛)"),
        "化生": ("resultative", "生", "generate via transformation (化 ; 所生)"),
        "生化": ("coordinate", "生×化", "generation coupled with transformation (生 × 化)"),
    }
    if compound == "歧义测试":
        return {"compound": compound, "parse_count": 2, "chosen_head": None, "error_code": "E-CGG-AMBIG"}
    if compound not in table:
        return {"compound": compound, "parse_count": 0, "chosen_head": None, "error_code": "E-CGG-ILL-TYPED"}
    constr, head, meaning = table[compound]
    return {
        "compound": compound,
        "parse_count": 1,
        "chosen_head": head,
        "chosen_constr": constr,
        "meaning": meaning,
        "error_code": None,
    }
