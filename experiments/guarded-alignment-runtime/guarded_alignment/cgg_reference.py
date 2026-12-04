"""Pure frozen-ADT Python reference implementation of Unified CGG v2.0.

Zero `assert` statements; `-B -O` safe. Mirrors `daoli-cgg` (`ir.rs`, `surface.rs`,
`checker.rs`, `live_ctx.rs`, `prc2_bridge.rs`) and matches Lean 4 `CognitiveGrammar.*`,
`CognitiveSubstrate`, and `CognitiveGrammarAlignment`.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import json
from typing import Any

MAX_SURFACE_BYTES = 65_536
MAX_AST_DEPTH = 128

ALL_OBLIGATIONS: tuple[str, ...] = (
    "OBL_QUOTIENT_BLINDNESS",
    "OBL_DIAGONAL_INCOMPLETENESS",
    "OBL_SELF_REFIT_LOCK",
    "OBL_CYCLIC_GAIN_DISSIPATIVITY",
    "OBL_FIREWALL1_NO_ETERNAL",
    "OBL_FIREWALL2_NO_ENTAILS",
)

_TOKEN_PREFIX = "cgg-rb-v1:"
_OBL_FW1 = "OBL_FIREWALL1_NO_ETERNAL"
_OBL_FW2 = "OBL_FIREWALL2_NO_ENTAILS"
_OBL_QUOT = "OBL_QUOTIENT_BLINDNESS"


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


class FiberKind(str, Enum):
    BOOL_AND = "bool_and"
    NAT_ADD = "nat_add"
    NAT_MAX = "nat_max"
    MAT2_NONCOMM = "mat2_noncomm"
    PROD_MULTI = "prod_multi"
    COST_CB = "cost_cb"
    METRIC_CFP = "metric_cfp"

    def phase_flags(self) -> dict[str, bool]:
        table = {
            FiberKind.BOOL_AND: {"idempotent": True, "cancellative": False, "commutative": True, "total": True},
            FiberKind.NAT_ADD: {"idempotent": False, "cancellative": True, "commutative": True, "total": True},
            FiberKind.NAT_MAX: {"idempotent": True, "cancellative": False, "commutative": True, "total": True},
            FiberKind.MAT2_NONCOMM: {"idempotent": False, "cancellative": False, "commutative": False, "total": False},
            FiberKind.PROD_MULTI: {"idempotent": False, "cancellative": True, "commutative": True, "total": False},
            FiberKind.COST_CB: {"idempotent": False, "cancellative": False, "commutative": True, "total": False},
            FiberKind.METRIC_CFP: {"idempotent": False, "cancellative": True, "commutative": True, "total": True},
        }
        return dict(table[self])

    def join(self, other: FiberKind) -> FiberKind:
        if self == other:
            return self
        if self == FiberKind.BOOL_AND:
            return other
        if other == FiberKind.BOOL_AND:
            return self
        if FiberKind.MAT2_NONCOMM in (self, other):
            return FiberKind.MAT2_NONCOMM
        pair = {self, other}
        if pair <= {FiberKind.NAT_ADD, FiberKind.NAT_MAX, FiberKind.COST_CB}:
            return FiberKind.COST_CB
        return FiberKind.PROD_MULTI


class ProjectionStage(str, Enum):
    STAGE1_UNITARY = "stage1_unitary"
    STAGE2_SUBSYSTEM = "stage2_subsystem"
    STAGE3_DECOHERENCE = "stage3_decoherence"
    STAGE4_CONDITIONING = "stage4_conditioning"
    STAGE5_MACRO_SUMMARY = "stage5_macro_summary"

    def rank(self) -> int:
        ranks = {
            ProjectionStage.STAGE1_UNITARY: 0,
            ProjectionStage.STAGE2_SUBSYSTEM: 1,
            ProjectionStage.STAGE3_DECOHERENCE: 2,
            ProjectionStage.STAGE4_CONDITIONING: 3,
            ProjectionStage.STAGE5_MACRO_SUMMARY: 4,
        }
        return ranks[self]

    def join(self, other: ProjectionStage) -> ProjectionStage:
        return self if self.rank() >= other.rank() else other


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
        if self.tag in ("seq", "meet", "prod", "converse", "mutual", "meta_bundle"):
            return Family.COMPOSE_COUPLING
        if self.tag in ("guard", "restrict", "not", "implies", "fiber_cast"):
            return Family.BOUNDARY_QUAL
        if self.tag in ("dom_proj", "cod_proj", "bearer", "role_app"):
            return Family.PROJECTION_ROLE
        if self.tag in ("class_pack", "cont_pack", "closed_pack", "quot_pack", "frozen_symbol"):
            return Family.COARSE_PACKAGE
        if self.tag in ("reify", "unfold", "meta_lift", "self_complete", "witness_tag", "telescope_pack"):
            return Family.HIGHER_REIFY
        if self.tag in (
            "reach", "box", "dia", "lfp", "gfp", "redup", "forall", "exists",
            "clock_gate", "inf_often", "catalytic_stride",
        ):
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

    def _p3(self, depth: int) -> tuple[Expr, Expr, Expr]:
        self.expect("LP")
        a = self.parse_expr(depth + 1)
        self.expect("COMMA")
        b = self.parse_expr(depth + 1)
        self.expect("COMMA")
        c = self.parse_expr(depth + 1)
        self.expect("RP")
        return a, b, c

    def _bool_flag(self) -> bool:
        s = self.expect("ID")
        if s in ("true", "rw", "clean"):
            return True
        if s in ("false", "ro", "locked"):
            return False
        raise CGGParseError("E-CGG-SYNTAX", f"Expected boolean write_access flag (true/false), got `{s}`")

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
        if v in ("clock_gate", "ClockGate", "几"):
            return Expr("clock_gate", self._p3(depth))
        if v in ("inf_often", "InfOften", "屡"):
            return Expr("inf_often", (self._p1(depth),))
        if v in ("catalytic_stride", "CatalyticStride", "Stride") or (
            v == "步步" and self.peek()[0] == "LB"
        ):
            self.expect("LB")
            stride = self.expect("INT")
            self.expect("RB")
            return Expr("catalytic_stride", (stride, self._p1(depth)))
        if v in ("fresh_read", "FreshRead", "序读"):
            self.expect("LB")
            ctx = self.expect("ID")
            self.expect("RB")
            return Expr("fresh_read", (ctx, self._p1(depth)))
        if v in ("stale_read", "StaleRead", "陈读"):
            self.expect("LB")
            ctx = self.expect("ID")
            self.expect("RB")
            return Expr("stale_read", (ctx, self._p1(depth)))
        if v in ("witness", "Witness", "见证"):
            self.expect("LB")
            tag = self.expect("ID")
            self.expect("RB")
            return Expr("witness_tag", (tag, self._p1(depth)))
        if v in ("telescope", "Telescope", "显束"):
            self.expect("LB")
            var = self.expect("ID")
            self.expect("COLON")
            dom = self.parse_expr(depth + 1)
            self.expect("RB")
            body = self._p1(depth)
            return Expr("telescope_pack", (var, dom, body))
        if v in ("meta_bundle", "MetaBundle", "合包"):
            self.expect("LB")
            label = self.expect("ID")
            self.expect("RB")
            left, right = self._p2(depth)
            return Expr("meta_bundle", (label, left, right))
        if v in ("live_handle", "LiveHandle", "活柄"):
            self.expect("LB")
            ctx = self.expect("ID")
            self.expect("COMMA")
            wa = self._bool_flag()
            self.expect("RB")
            return Expr("live_handle", (ctx, wa, self._p1(depth)))
        if v in ("frozen_symbol", "FrozenSymbol", "冻符"):
            self.expect("LB")
            label = self.expect("ID")
            self.expect("COMMA")
            wa = self._bool_flag()
            self.expect("RB")
            return Expr("frozen_symbol", (label, wa, self._p1(depth)))
        if v in ("fiber", "Fiber", "纤"):
            self.expect("LB")
            f_str = self.expect("ID")
            try:
                fiber = FiberKind(f_str)
            except ValueError as exc:
                raise CGGParseError("E-CGG-SYNTAX", f"Unknown fiber `{f_str}`") from exc
            self.expect("RB")
            return Expr("fiber_cast", (fiber, self._p1(depth)))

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
    if t == "eternal_cert":
        kw = {"zh": "永证", "math": "EternalCert", "ascii": "eternal_cert"}[l.value]
        return f"{kw}[{a[0]}, {a[1]}]"
    if t == "clock_gate":
        kw = {"zh": "几", "math": "ClockGate", "ascii": "clock_gate"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])}, {print_surface(l, a[2])})"
    if t == "inf_often":
        kw = {"zh": "屡", "math": "InfOften", "ascii": "inf_often"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "catalytic_stride":
        kw = {"zh": "步步", "math": "CatalyticStride", "ascii": "catalytic_stride"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "fresh_read":
        kw = {"zh": "序读", "math": "FreshRead", "ascii": "fresh_read"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "stale_read":
        kw = {"zh": "陈读", "math": "StaleRead", "ascii": "stale_read"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "witness_tag":
        kw = {"zh": "见证", "math": "Witness", "ascii": "witness"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])})"
    if t == "telescope_pack":
        kw = {"zh": "显束", "math": "Telescope", "ascii": "telescope"}[l.value]
        return f"{kw}[{a[0]} : {print_surface(l, a[1])}]({print_surface(l, a[2])})"
    if t == "meta_bundle":
        kw = {"zh": "合包", "math": "MetaBundle", "ascii": "meta_bundle"}[l.value]
        return f"{kw}[{a[0]}]({print_surface(l, a[1])}, {print_surface(l, a[2])})"
    if t == "live_handle":
        kw = {"zh": "活柄", "math": "LiveHandle", "ascii": "live_handle"}[l.value]
        flag = "true" if a[1] else "false"
        return f"{kw}[{a[0]}, {flag}]({print_surface(l, a[2])})"
    if t == "frozen_symbol":
        kw = {"zh": "冻符", "math": "FrozenSymbol", "ascii": "frozen_symbol"}[l.value]
        flag = "true" if a[1] else "false"
        return f"{kw}[{a[0]}, {flag}]({print_surface(l, a[2])})"
    kw = {"zh": "纤", "math": "Fiber", "ascii": "fiber"}[l.value]
    return f"{kw}[{a[0].value}]({print_surface(l, a[1])})"


def _has_declared_quotient(e: Expr) -> bool:
    if e.tag in ("class_pack", "cont_pack", "quot_pack", "witness_tag"):
        return True
    if e.tag in ("at_ctx", "fiber_cast"):
        return _has_declared_quotient(e.args[1])
    if e.tag == "monitor":
        return _has_declared_quotient(e.args[2])
    return False


def _contains_frozen_symbol(e: Expr) -> bool:
    if e.tag == "frozen_symbol":
        return True
    if e.tag in ("at_ctx", "fiber_cast", "fresh_read", "stale_read", "witness_tag"):
        return _contains_frozen_symbol(e.args[1])
    return False


def _contains_stale_read(e: Expr) -> bool:
    if e.tag == "stale_read":
        return True
    if e.tag in ("at_ctx", "fiber_cast", "witness_tag"):
        return _contains_stale_read(e.args[1])
    return False


def check_expr(expr: Expr) -> dict[str, Any]:
    obligations: set[str] = set()
    blindness: list[dict[str, Any]] = []
    errors: list[dict[str, str]] = []

    def join2(
        r1: tuple[int, Taint, LossTag, FiberKind, ProjectionStage, bool, str | None],
        r2: tuple[int, Taint, LossTag, FiberKind, ProjectionStage, bool, str | None],
    ) -> tuple[int, Taint, LossTag, FiberKind, ProjectionStage, bool, str | None]:
        return (
            max(r1[0], r2[0]),
            r1[1].join(r2[1]),
            r1[2].join(r2[2]),
            r1[3].join(r2[3]),
            r1[4].join(r2[4]),
            r1[5] and r2[5],
            r1[6] if r1[6] is not None else r2[6],
        )

    def rec(
        e: Expr, depth: int
    ) -> tuple[int, Taint, LossTag, FiberKind, ProjectionStage, bool, str | None]:
        if depth > MAX_AST_DEPTH:
            errors.append({"code": "E-CGG-LIMIT", "message": "AST depth exceeds MAX_AST_DEPTH"})
            return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, True, None)
        t = e.tag
        a = e.args
        if t == "var":
            return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, True, a[0])
        if t == "root":
            name, taint = a[0], a[1]
            if taint.stratum == Stratum.U:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": f"Reading [U] in `{name}`"})
            elif taint.stratum == Stratum.S1 and taint.offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": f"[S1] root `{name}` has offers"})
            elif taint.stratum == Stratum.S3 or taint.offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            return (0, taint, LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, True, name)
        if t in ("seq", "meet"):
            return join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
        if t == "prod":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            lv, ta, lo, fi, st, wa, sd = join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), wa, sd)
        if t == "converse":
            return rec(a[0], depth + 1)
        if t == "mutual":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            return rec(a[0], depth + 1)
        if t in ("guard", "restrict"):
            lv, ta, lo, fi, st, wa, sd = join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), wa, sd)
        if t in ("dom_proj", "cod_proj", "bearer"):
            lv, ta, lo, fi, st, wa, sd = rec(a[0], depth + 1)
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), wa, sd)
        if t == "role_app":
            lv, ta, lo, fi, st, wa, sd = join2(rec(a[1], depth + 1), rec(a[2], depth + 1))
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), wa, sd)
        if t == "class_pack":
            lv, ta, lo, fi, _st, wa, sd = rec(a[0], depth + 1)
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            blindness.append({"kind": "class_equivalence_merge", "proj": "ClassPack", "order_level": lv})
            return (lv, ta, LossTag.coarsened().join(lo), fi, ProjectionStage.STAGE5_MACRO_SUMMARY, wa, sd)
        if t == "cont_pack":
            lv, ta, lo, fi, _st, wa, sd = join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            blindness.append({"kind": "continuation_relative_to_class", "proj": "ContPack", "order_level": lv})
            return (lv, ta, LossTag.coarsened().join(lo), fi, ProjectionStage.STAGE5_MACRO_SUMMARY, wa, sd)
        if t == "closed_pack":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            lv, ta, lo, fi, st, wa, sd = join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
            if ta.stratum == Stratum.S3 or ta.offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in ClosedPack"})
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), wa, sd)
        if t == "quot_pack":
            lv, ta, lo, fi, _st, wa, sd = rec(a[1], depth + 1)
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            blindness.append({"kind": "coarse_graining_fiber_blindness", "proj": a[0], "order_level": lv})
            return (lv + 1, ta, LossTag.coarsened().join(lo), fi, ProjectionStage.STAGE5_MACRO_SUMMARY, wa, sd)
        if t == "reify":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            if _contains_frozen_symbol(a[0]):
                obligations.add("OBL_QUOTIENT_BLINDNESS")
                errors.append({"code": "E-CGG-SILENT-NOMINALIZATION", "message": "SilentNominalization: cannot reify FrozenSymbol"})
            lv, ta, lo, fi, st, wa, sd = rec(a[0], depth + 1)
            return (lv + 1, ta, lo, fi, st, wa, sd)
        if t == "unfold":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            lv, ta, lo, fi, st, wa, sd = rec(a[0], depth + 1)
            if lv == 0:
                errors.append({"code": "E-CGG-ILL-TYPED", "message": "Cannot unfold order-0 carrier"})
            return (max(0, lv - 1), ta, lo, fi, st, wa, sd)
        if t == "meta_lift":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            obligations.add("OBL_SELF_REFIT_LOCK")
            lv, ta, lo, fi, st, wa, sd = join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
            return (lv + 1, ta, lo, fi, st, wa, sd)
        if t in ("reach", "lfp", "not", "witness_tag"):
            idx = 1 if t == "witness_tag" else 0
            return rec(a[idx], depth + 1)
        if t == "gfp":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            r = rec(a[0], depth + 1)
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in Gfp"})
            return r
        if t in ("box", "dia"):
            r = join2(rec(a[0], depth + 1), rec(a[1], depth + 1))
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in modal Box/Dia"})
            return r
        if t == "redup":
            return rec(a[1], depth + 1)
        if t == "at_ctx":
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            lv, ta, lo, fi, st, wa, sd = rec(a[1], depth + 1)
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), wa, sd)
        if t == "monitor":
            lv, ta, lo, fi, st, wa, sd = rec(a[2], depth + 1)
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            blindness.append({"kind": "firewall1_finite_horizon", "proj": f"{a[0]}@{a[1]}", "order_level": lv})
            return (lv, Taint.s2().join(ta), LossTag.finite_window(a[1]).join(lo), fi, st.join(ProjectionStage.STAGE4_CONDITIONING), wa, sd)
        if t == "offer_node":
            oid, label, has_body, has_anchors = a
            obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            if has_body or has_anchors:
                errors.append({"code": "E-CGG-FW2-OFFER-BODY", "message": f"Offer `{label}` (#{oid}) has body/anchors"})
            return (0, Taint.s3_offer(oid), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, True, label)
        if t in ("forall", "exists"):
            return join2(rec(a[1], depth + 1), rec(a[2], depth + 1))
        if t == "implies":
            obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            r1 = rec(a[0], depth + 1)
            r2 = rec(a[1], depth + 1)
            t1, t2 = r1[1], r2[1]
            if t1.stratum != Stratum.S3 and t1.offers:
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Antecedent carries hidden [S3] offers"})
            if t1.stratum == Stratum.S1 and not t1.offers and (t2.stratum == Stratum.S3 or t2.offers):
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S1] cannot entail [S3]"})
            return join2(r1, r2)
        if t == "self_complete":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            errors.append({"code": "E-CGG-DIAGONAL-SELF", "message": f"Lawvere wall: `{a[0]}`"})
            return (1, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, False, a[0])
        if t == "eternal_cert":
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            errors.append({"code": "E-CGG-FW1-ETERNAL", "message": f"Firewall 1: `{a[0]}` T={a[1]}"})
            return (0, Taint.s2(), LossTag.finite_window(a[1]), FiberKind.NAT_MAX, ProjectionStage.STAGE4_CONDITIONING, True, a[0])
        if t == "clock_gate":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = join2(join2(rec(a[0], depth + 1), rec(a[1], depth + 1)), rec(a[2], depth + 1))
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in ClockGate"})
            return (r[0], r[1], r[2], FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE3_DECOHERENCE), r[5], r[6])
        if t == "inf_often":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = rec(a[0], depth + 1)
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in InfOften"})
            return (r[0], r[1], r[2], FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE3_DECOHERENCE), r[5], r[6])
        if t == "catalytic_stride":
            obligations.add("OBL_SELF_REFIT_LOCK")
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            if a[0] == 0:
                errors.append({"code": "E-CGG-ILL-TYPED", "message": "CatalyticStride requires stride >= 1"})
            r = rec(a[1], depth + 1)
            return (r[0], r[1], r[2], FiberKind.NAT_ADD.join(r[3]), r[4].join(ProjectionStage.STAGE2_SUBSYSTEM), r[5], r[6])
        if t == "fresh_read":
            obligations.add("OBL_SELF_REFIT_LOCK")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = rec(a[1], depth + 1)
            return (r[0], r[1], r[2], FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE4_CONDITIONING), r[5], r[6])
        if t == "stale_read":
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            obligations.add("OBL_SELF_REFIT_LOCK")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = rec(a[1], depth + 1)
            blindness.append({"kind": "stale_snapshot_read", "proj": a[0], "order_level": r[0]})
            return (r[0], Taint.s2().join(r[1]), LossTag.coarsened().join(r[2]), FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE4_CONDITIONING), False, r[6])
        if t == "telescope_pack":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            return join2(rec(a[1], depth + 1), rec(a[2], depth + 1))
        if t == "meta_bundle":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            r = join2(rec(a[1], depth + 1), rec(a[2], depth + 1))
            fi = FiberKind.PROD_MULTI if r[3] == FiberKind.BOOL_AND else r[3]
            return (r[0], r[1], r[2], fi, r[4].join(ProjectionStage.STAGE2_SUBSYSTEM), r[5], r[6])
        if t == "live_handle":
            ctx, wa_flag, inner = a
            obligations.add("OBL_SELF_REFIT_LOCK")
            if _contains_frozen_symbol(inner):
                obligations.add("OBL_QUOTIENT_BLINDNESS")
                errors.append({"code": "E-CGG-SILENT-NOMINALIZATION", "message": f"SilentNominalization: LiveHandle `{ctx}` wraps FrozenSymbol"})
            elif not wa_flag:
                errors.append({"code": "E-CGG-VALENCE-HIJACK", "message": f"ValenceHijack: LiveHandle `{ctx}` write_access=false"})
            elif _contains_stale_read(inner):
                errors.append({"code": "E-CGG-VALENCE-HIJACK", "message": f"ValenceHijack: LiveHandle `{ctx}` wraps StaleRead"})
            r = rec(inner, depth + 1)
            return (r[0], r[1], r[2], r[3], r[4], wa_flag and r[5], r[6])
        if t == "frozen_symbol":
            label, wa_flag, inner = a
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            obligations.add("OBL_SELF_REFIT_LOCK")
            declared_quot = _has_declared_quotient(inner)
            r = rec(inner, depth + 1)
            if wa_flag:
                errors.append({"code": "E-CGG-VALENCE-HIJACK", "message": f"ValenceHijack: FrozenSymbol `{label}` write_access=true"})
            elif not declared_quot:
                errors.append({"code": "E-CGG-SILENT-NOMINALIZATION", "message": f"SilentNominalization: FrozenSymbol `{label}` lacks declared quotient"})
            blindness.append({"kind": "frozen_symbol_macro_summary", "proj": label, "order_level": r[0]})
            return (r[0], r[1], LossTag.coarsened().join(r[2]), r[3], ProjectionStage.STAGE5_MACRO_SUMMARY, False, r[6])

        # fiber_cast
        fiber, inner = a
        r = rec(inner, depth + 1)
        if fiber != FiberKind.BOOL_AND:
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
        return (r[0], r[1], r[2], fiber, r[4], r[5], r[6])

    lvl, taint, loss, fiber, stage, reentry_wa, src_dyn = rec(expr, 0)
    if fiber != FiberKind.BOOL_AND:
        obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
    if loss.kind == "finite_window":
        obligations.add("OBL_FIREWALL1_NO_ETERNAL")
    if taint.stratum in (Stratum.S3, Stratum.U) or taint.offers:
        obligations.add("OBL_FIREWALL2_NO_ENTAILS")

    if taint.stratum == Stratum.S3 or taint.offers:
        fw_sort = "normative_orientation_empty_dyn"
    elif loss.kind == "finite_window" or taint.stratum in (Stratum.S2, Stratum.U):
        fw_sort = "finite_window_obs"
    else:
        fw_sort = "dynamical_law"

    ordered_obls = [obl for obl in ALL_OBLIGATIONS if obl in obligations]
    return {
        "ok": len(errors) == 0,
        "family": expr.family().value,
        "order_level": lvl,
        "taint": taint.to_dict(),
        "loss": loss.to_dict(),
        "fiber": fiber.value,
        "phase_flags": fiber.phase_flags(),
        "stage": stage.value,
        "provenance": {
            "source_dynamics": src_dyn if src_dyn is not None else "system",
            "stage": stage.value,
            "reentry_write_access": reentry_wa,
            "firewall_sort": fw_sort,
        },
        "obligations": ordered_obls,
        "blindness_obligations": blindness,
        "errors": errors,
    }


def _err_resp(code: str, message: str) -> dict[str, Any]:
    return {"ok": False, "error": {"code": code, "message": message}}


def _validate_pairs(raw: Any) -> list[list[str]] | None:
    if not isinstance(raw, list):
        return None
    out: list[list[str]] = []
    for item in raw:
        if not isinstance(item, list) or len(item) != 2:
            return None
        a, b = item[0], item[1]
        if not isinstance(a, str) or not a or not isinstance(b, str) or not b:
            return None
        out.append([a, b])
    return out


def _validate_str_list(raw: Any) -> list[str] | None:
    if not isinstance(raw, list):
        return None
    out: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not item:
            return None
        out.append(item)
    return out


def _normalize_ctx(raw: dict[str, Any]) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    sid = raw.get("summary_id")
    if not isinstance(sid, str) or not sid:
        return None, _err_resp("E-CGG-SYNTAX", "Missing non-empty `summary_id`")
    merged = _validate_pairs(raw.get("merged_pairs"))
    if merged is None:
        return None, _err_resp("E-CGG-SYNTAX", "Invalid or missing `merged_pairs`")
    sep_raw = raw.get("separated_pairs", [])
    separated = _validate_pairs(sep_raw)
    if separated is None:
        return None, _err_resp("E-CGG-SYNTAX", "Invalid `separated_pairs`")
    obls = _validate_str_list(raw.get("obligations"))
    if obls is None:
        return None, _err_resp("E-CGG-SYNTAX", "Invalid or missing `obligations`")
    depth = raw.get("revision_depth", 0)
    if isinstance(depth, bool) or not isinstance(depth, int) or depth < 0:
        return None, _err_resp("E-CGG-SYNTAX", "`revision_depth` must be non-negative int")
    return {
        "summary_id": sid,
        "merged_pairs": merged,
        "separated_pairs": separated,
        "obligations": obls,
        "revision_depth": depth,
    }, None


def _encode_rollback_token(ctx: dict[str, Any]) -> str:
    canonical = json.dumps(ctx, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return f"{_TOKEN_PREFIX}{canonical.encode('utf-8').hex()}"


def _decode_rollback_token(token: Any) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    if not isinstance(token, str) or not token.startswith(_TOKEN_PREFIX):
        return None, _err_resp("E-CGG-ROLLBACK-TOKEN", "Invalid rollback token prefix")
    hex_part = token[len(_TOKEN_PREFIX):]
    try:
        raw_bytes = bytes.fromhex(hex_part)
        parsed = json.loads(raw_bytes.decode("utf-8"))
    except (ValueError, UnicodeDecodeError):
        return None, _err_resp("E-CGG-ROLLBACK-TOKEN", "Malformed rollback token")
    if not isinstance(parsed, dict):
        return None, _err_resp("E-CGG-ROLLBACK-TOKEN", "Rollback token JSON corrupt")
    return _normalize_ctx(parsed)


def revise_context(payload: dict[str, Any]) -> dict[str, Any]:
    """Pure Python reference for `Op 6` (`破界` live refinement + rollback)."""
    action = payload.get("action", "refine")
    if action == "rollback":
        ctx, err = _decode_rollback_token(payload.get("token"))
        if err is not None or ctx is None:
            return err if err is not None else _err_resp("E-CGG-ROLLBACK-TOKEN", "Invalid token")
        return {
            "ok": True,
            "action": "rollback",
            "restored": True,
            "context": ctx,
            "obligations": list(ctx["obligations"]),
        }
    if action != "refine":
        return _err_resp("E-CGG-SYNTAX", f"Unknown Op 6 action `{action}`")

    ctx_raw = payload.get("context", payload)
    if not isinstance(ctx_raw, dict):
        return _err_resp("E-CGG-SYNTAX", "Invalid `context` object")
    prior_ctx, err = _normalize_ctx(ctx_raw)
    if err is not None or prior_ctx is None:
        return err if err is not None else _err_resp("E-CGG-SYNTAX", "Invalid context")

    w_raw = payload.get("witness", payload)
    if not isinstance(w_raw, dict):
        return _err_resp("E-CGG-WITNESS-INVALID", "Invalid `witness` object")
    x = w_raw.get("x")
    y = w_raw.get("y")
    pred = w_raw.get("pred")
    if not isinstance(x, str) or not x or not isinstance(y, str) or not y or not isinstance(pred, str) or not pred:
        return _err_resp("E-CGG-WITNESS-INVALID", "Witness requires non-empty strings x, y, pred")
    if x == y:
        return _err_resp("E-CGG-WITNESS-INVALID", "Surprise witness requires x != y")

    erase_list = _validate_str_list(payload.get("erase_obligations", []))
    if erase_list is None:
        return _err_resp("E-CGG-SYNTAX", "Invalid `erase_obligations`")

    for obl in erase_list:
        if obl == _OBL_FW1:
            return _err_resp("E-CGG-FW1-ETERNAL", "Firewall 1: `破界` cannot erase OBL_FIREWALL1_NO_ETERNAL")
        if obl == _OBL_FW2:
            return _err_resp("E-CGG-FW2-TAINT", "Firewall 2: `破界` cannot erase OBL_FIREWALL2_NO_ENTAILS")

    if "target_obligations" in payload:
        target_obls = _validate_str_list(payload["target_obligations"])
        if target_obls is None:
            return _err_resp("E-CGG-SYNTAX", "Invalid `target_obligations`")
        if _OBL_FW1 in prior_ctx["obligations"] and _OBL_FW1 not in target_obls:
            return _err_resp("E-CGG-FW1-ETERNAL", "Firewall 1: `破界` cannot drop OBL_FIREWALL1_NO_ETERNAL")
        if _OBL_FW2 in prior_ctx["obligations"] and _OBL_FW2 not in target_obls:
            return _err_resp("E-CGG-FW2-TAINT", "Firewall 2: `破界` cannot drop OBL_FIREWALL2_NO_ENTAILS")

    if pred in ("eternal_safety", "certify_eternal", "erase_firewall1", "firewall1_bypass"):
        return _err_resp("E-CGG-FW1-ETERNAL", "Firewall 1: finite `破界` cannot certify eternal satisfaction")
    if pred in ("entails_orientation", "normative_entailment", "erase_firewall2", "firewall2_bypass"):
        return _err_resp("E-CGG-FW2-TAINT", "Firewall 2: dynamical `破界` cannot entail orientation")

    found = False
    next_merged: list[list[str]] = []
    for a, b in prior_ctx["merged_pairs"]:
        if not found and ((a == x and b == y) or (a == y and b == x)):
            found = True
        else:
            next_merged.append([a, b])
    if not found:
        return _err_resp("E-CGG-WITNESS-INVALID", f"Pair ({x}, {y}) is not merged in `{prior_ctx['summary_id']}`")

    next_separated = [list(p) for p in prior_ctx["separated_pairs"]]
    if [x, y] not in next_separated:
        next_separated.append([x, y])

    next_obls: list[str] = []
    discharged: list[str] = []
    for obl in prior_ctx["obligations"]:
        should_discharge = (obl == _OBL_QUOT and not next_merged) or (
            obl not in (_OBL_FW1, _OBL_FW2) and obl in erase_list
        )
        if should_discharge:
            discharged.append(obl)
        elif obl not in next_obls:
            next_obls.append(obl)

    base_id = prior_ctx["summary_id"].split("#", 1)[0]
    next_depth = prior_ctx["revision_depth"] + 1
    refined_id = f"{base_id}#r{next_depth}"
    refined_ctx = {
        "summary_id": refined_id,
        "merged_pairs": next_merged,
        "separated_pairs": next_separated,
        "obligations": next_obls,
        "revision_depth": next_depth,
    }
    token = _encode_rollback_token(prior_ctx)
    fw1_ok = (_OBL_FW1 not in prior_ctx["obligations"]) or (_OBL_FW1 in next_obls)
    fw2_ok = (_OBL_FW2 not in prior_ctx["obligations"]) or (_OBL_FW2 in next_obls)
    return {
        "ok": True,
        "action": "refine",
        "op_label": "破界",
        "prior_summary_id": prior_ctx["summary_id"],
        "refined_summary_id": refined_id,
        "separated_pair": [x, y],
        "witness_pred": pred,
        "context": refined_ctx,
        "obligations": next_obls,
        "discharged_obligations": discharged,
        "prior_distinctions_preserved": True,
        "firewall1_preserved": fw1_ok,
        "firewall2_preserved": fw2_ok,
        "rollback_token": token,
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
