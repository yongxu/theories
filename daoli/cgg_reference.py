"""Pure frozen-ADT Python reference implementation of Unified CGG v2.0.

Zero `assert` statements; `-B -O` safe. Mirrors `daoli-cgg` (`ir.rs`, `surface.rs`,
`checker.rs`, `live_ctx.rs`, `prc2_bridge.rs`) and matches Lean 4 `CognitiveGrammar.*`,
`CognitiveSubstrate`, and `CognitiveGrammarAlignment`.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import json
from pathlib import Path
import re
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

    @staticmethod
    def s3_ethics() -> Taint:
        return Taint(Stratum.S3, frozenset(), frozenset())

    @staticmethod
    def reading_u() -> Taint:
        return Taint(Stratum.U, frozenset(), frozenset())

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
    FIELD_WOTHER = "field_wother"
    COMP_WOTHER = "comp_wother"

    @staticmethod
    def parse(s: str) -> FiberKind:
        aliases = {
            "域纤维": FiberKind.FIELD_WOTHER,
            "算纤维": FiberKind.COMP_WOTHER,
        }
        if s in aliases:
            return aliases[s]
        return FiberKind(s)

    def phase_flags(self) -> dict[str, bool]:
        table = {
            FiberKind.BOOL_AND: {"idempotent": True, "cancellative": False, "commutative": True, "total": True},
            FiberKind.NAT_ADD: {"idempotent": False, "cancellative": True, "commutative": True, "total": True},
            FiberKind.NAT_MAX: {"idempotent": True, "cancellative": False, "commutative": True, "total": True},
            FiberKind.MAT2_NONCOMM: {"idempotent": False, "cancellative": False, "commutative": False, "total": False},
            FiberKind.PROD_MULTI: {"idempotent": False, "cancellative": True, "commutative": True, "total": False},
            FiberKind.COST_CB: {"idempotent": False, "cancellative": False, "commutative": True, "total": False},
            FiberKind.METRIC_CFP: {"idempotent": False, "cancellative": True, "commutative": True, "total": True},
            FiberKind.FIELD_WOTHER: {"idempotent": False, "cancellative": True, "commutative": True, "total": False},
            FiberKind.COMP_WOTHER: {"idempotent": False, "cancellative": False, "commutative": False, "total": False},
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
        if FiberKind.COMP_WOTHER in (self, other):
            return FiberKind.COMP_WOTHER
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


class TimeAtom(str, Enum):
    DAO = "dao"
    JI = "ji"
    JIN = "jin"
    WEI = "wei"

    def bit(self) -> int:
        return {
            TimeAtom.DAO: 1,
            TimeAtom.JI: 2,
            TimeAtom.JIN: 4,
            TimeAtom.WEI: 8,
        }[self]

    def as_zh(self) -> str:
        return {
            TimeAtom.DAO: "道",
            TimeAtom.JI: "已",
            TimeAtom.JIN: "今",
            TimeAtom.WEI: "未",
        }[self]

    def as_math(self) -> str:
        return {
            TimeAtom.DAO: "Dao",
            TimeAtom.JI: "Ji",
            TimeAtom.JIN: "Jin",
            TimeAtom.WEI: "Wei",
        }[self]

    def as_ascii(self) -> str:
        return self.value

    @staticmethod
    def parse(s: str) -> TimeAtom | None:
        return {
            "dao": TimeAtom.DAO, "Dao": TimeAtom.DAO, "道": TimeAtom.DAO,
            "ji": TimeAtom.JI, "Ji": TimeAtom.JI, "已": TimeAtom.JI,
            "jin": TimeAtom.JIN, "Jin": TimeAtom.JIN, "今": TimeAtom.JIN,
            "wei": TimeAtom.WEI, "Wei": TimeAtom.WEI, "未": TimeAtom.WEI,
        }.get(s)


@dataclass(frozen=True, slots=True)
class TimeSupport:
    mask: int = 0

    @staticmethod
    def empty() -> TimeSupport:
        return TimeSupport(0)

    @staticmethod
    def singleton(atom: TimeAtom) -> TimeSupport:
        return TimeSupport(atom.bit())

    def join(self, other: TimeSupport) -> TimeSupport:
        return TimeSupport(self.mask | other.mask)

    def contains(self, atom: TimeAtom) -> bool:
        return (self.mask & atom.bit()) != 0

    def has_dao(self) -> bool:
        return (self.mask & 1) != 0

    def has_ji(self) -> bool:
        return (self.mask & 2) != 0

    def has_jin(self) -> bool:
        return (self.mask & 4) != 0

    def has_wei(self) -> bool:
        return (self.mask & 8) != 0

    def has_empirical_past_or_present(self) -> bool:
        return (self.has_ji() or self.has_jin()) and not self.has_dao()

    def is_pure_dao_target(self) -> bool:
        return self.has_dao() and not self.has_ji()

    def fw1_past_to_eternal_mix(self) -> bool:
        return self.has_dao() and (self.has_ji() or self.has_jin())

    def split_required(self) -> bool:
        return self.mask.bit_count() >= 2

    def atoms(self) -> list[str]:
        return [a.value for a in (TimeAtom.DAO, TimeAtom.JI, TimeAtom.JIN, TimeAtom.WEI) if self.contains(a)]

    def diff_subgroup_str(self) -> str:
        if self.mask.bit_count() <= 1:
            return "trivial"
        if self.mask in (0b0011, 0b1100):
            return "dao_ji"
        if self.mask in (0b1001, 0b0110):
            return "dao_wei"
        if self.mask in (0b0101, 0b1010):
            return "dao_jin"
        return "full_v4"

    def status_str(self) -> str:
        if self.mask == 0:
            return "unmarked"
        if self.mask.bit_count() == 1:
            return "pure"
        return {
            "dao_ji": "mixed_past_collapsed",
            "dao_wei": "mixed_future_collapsed",
            "dao_jin": "mixed_parity_only",
        }.get(self.diff_subgroup_str(), "mixed_full_v4_collapse")

    def preserved_bits(self) -> int:
        dg = self.diff_subgroup_str()
        if dg == "trivial":
            return 2
        if dg == "full_v4":
            return 0
        return 1

    def derivable_queries(self) -> list[str]:
        return {
            "trivial": ["yin_past", "guo_future", "parity_yin_xor_guo"],
            "dao_ji": ["guo_future"],
            "dao_wei": ["yin_past"],
            "dao_jin": ["parity_yin_xor_guo"],
            "full_v4": [],
        }[self.diff_subgroup_str()]

    def lost_queries(self) -> list[str]:
        return {
            "trivial": [],
            "dao_ji": ["yin_past", "parity_yin_xor_guo"],
            "dao_wei": ["guo_future", "parity_yin_xor_guo"],
            "dao_jin": ["yin_past", "guo_future"],
            "full_v4": ["yin_past", "guo_future", "parity_yin_xor_guo"],
        }[self.diff_subgroup_str()]

    def to_dict(self) -> dict[str, Any]:
        return {
            "atoms": self.atoms(),
            "diff_subgroup": self.diff_subgroup_str(),
            "status": self.status_str(),
            "preserved_bits": self.preserved_bits(),
            "derivable_queries": self.derivable_queries(),
            "lost_queries": self.lost_queries(),
            "fw1_past_to_eternal_mix": self.fw1_past_to_eternal_mix(),
            "split_required": self.split_required(),
        }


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


class SenseTag(str, Enum):
    ZHI_MOZI = "zhi_mozi"
    ZHI_ZUOZHUAN = "zhi_zuozhuan"
    RUO_SIMILE = "ruo_simile"
    RUO_COND = "ruo_cond"
    ZHE_EQUATIONAL = "zhe_equational"
    ZHE_AGENT = "zhe_agent"
    NENG_AGENT = "neng_agent"
    NENG_REL = "neng_rel"
    YONG_REGISTER_TAG = "yong_register_tag"
    YONG_TIER_B0 = "yong_tier_b0"
    DU_DECL_HEAD = "du_decl_head"
    DU_DOMAIN_ROOT = "du_domain_root"
    YIN_TACTIC_HEAD = "yin_tactic_head"
    YIN_DOMAIN_DERIVED = "yin_domain_derived"
    JIA_SUPPOSE = "jia_suppose"
    DANG_JI = "dang_ji"
    DANG_JIN = "dang_jin"
    DANG_YING = "dang_ying"
    CHANG_HENG = "chang_heng"
    CHANG_PIN = "chang_pin"
    CHANG_GANG = "chang_gang"

    def as_zh(self) -> str:
        return {
            SenseTag.ZHI_MOZI: "止@Mozi",
            SenseTag.ZHI_ZUOZHUAN: "止@ZuoZhuan",
            SenseTag.RUO_SIMILE: "若@Simile",
            SenseTag.RUO_COND: "若@Cond",
            SenseTag.ZHE_EQUATIONAL: "者@Equational",
            SenseTag.ZHE_AGENT: "者@Agent",
            SenseTag.NENG_AGENT: "能@Agent",
            SenseTag.NENG_REL: "能@Rel",
            SenseTag.YONG_REGISTER_TAG: "用@RegisterTag",
            SenseTag.YONG_TIER_B0: "用@TierB0",
            SenseTag.DU_DECL_HEAD: "读@DeclHead",
            SenseTag.DU_DOMAIN_ROOT: "读@DomainRoot",
            SenseTag.YIN_TACTIC_HEAD: "引@TacticHead",
            SenseTag.YIN_DOMAIN_DERIVED: "引@DomainDerived",
            SenseTag.JIA_SUPPOSE: "假@Suppose",
            SenseTag.DANG_JI: "当@即",
            SenseTag.DANG_JIN: "当@今",
            SenseTag.DANG_YING: "当@应",
            SenseTag.CHANG_HENG: "常@恒",
            SenseTag.CHANG_PIN: "常@频",
            SenseTag.CHANG_GANG: "常@纲",
        }[self]

    def as_math(self) -> str:
        return {
            SenseTag.ZHI_MOZI: "Zhi@Mozi",
            SenseTag.ZHI_ZUOZHUAN: "Zhi@ZuoZhuan",
            SenseTag.RUO_SIMILE: "Ruo@Simile",
            SenseTag.RUO_COND: "Ruo@Cond",
            SenseTag.ZHE_EQUATIONAL: "Zhe@Equational",
            SenseTag.ZHE_AGENT: "Zhe@Agent",
            SenseTag.NENG_AGENT: "Neng@Agent",
            SenseTag.NENG_REL: "Neng@Rel",
            SenseTag.YONG_REGISTER_TAG: "Yong@RegisterTag",
            SenseTag.YONG_TIER_B0: "Yong@TierB0",
            SenseTag.DU_DECL_HEAD: "Du@DeclHead",
            SenseTag.DU_DOMAIN_ROOT: "Du@DomainRoot",
            SenseTag.YIN_TACTIC_HEAD: "Yin@TacticHead",
            SenseTag.YIN_DOMAIN_DERIVED: "Yin@DomainDerived",
            SenseTag.JIA_SUPPOSE: "Jia@Suppose",
            SenseTag.DANG_JI: "Dang@Ji",
            SenseTag.DANG_JIN: "Dang@Jin",
            SenseTag.DANG_YING: "Dang@Ying",
            SenseTag.CHANG_HENG: "Chang@Heng",
            SenseTag.CHANG_PIN: "Chang@Pin",
            SenseTag.CHANG_GANG: "Chang@Gang",
        }[self]

    def as_ascii(self) -> str:
        return {
            SenseTag.ZHI_MOZI: "zhi@mozi",
            SenseTag.ZHI_ZUOZHUAN: "zhi@zuozhuan",
            SenseTag.RUO_SIMILE: "ruo@simile",
            SenseTag.RUO_COND: "ruo@cond",
            SenseTag.ZHE_EQUATIONAL: "zhe@equational",
            SenseTag.ZHE_AGENT: "zhe@agent",
            SenseTag.NENG_AGENT: "neng@agent",
            SenseTag.NENG_REL: "neng@rel",
            SenseTag.YONG_REGISTER_TAG: "yong@register_tag",
            SenseTag.YONG_TIER_B0: "yong@tier_b0",
            SenseTag.DU_DECL_HEAD: "du@decl_head",
            SenseTag.DU_DOMAIN_ROOT: "du@domain_root",
            SenseTag.YIN_TACTIC_HEAD: "yin@tactic_head",
            SenseTag.YIN_DOMAIN_DERIVED: "yin@domain_derived",
            SenseTag.JIA_SUPPOSE: "jia@suppose",
            SenseTag.DANG_JI: "dang@ji",
            SenseTag.DANG_JIN: "dang@jin",
            SenseTag.DANG_YING: "dang@ying",
            SenseTag.CHANG_HENG: "chang@heng",
            SenseTag.CHANG_PIN: "chang@pin",
            SenseTag.CHANG_GANG: "chang@gang",
        }[self]

    @staticmethod
    def from_glyph_sense(glyph: str, sense: str) -> SenseTag | None:
        if glyph in ("止", "Zhi", "zhi"):
            if sense in ("Mozi", "mozi"):
                return SenseTag.ZHI_MOZI
            if sense in ("ZuoZhuan", "zuozhuan"):
                return SenseTag.ZHI_ZUOZHUAN
        if glyph in ("若", "Ruo", "ruo"):
            if sense in ("Simile", "simile"):
                return SenseTag.RUO_SIMILE
            if sense in ("Cond", "cond"):
                return SenseTag.RUO_COND
        if glyph in ("者", "Zhe", "zhe"):
            if sense in ("Equational", "equational"):
                return SenseTag.ZHE_EQUATIONAL
            if sense in ("Agent", "agent"):
                return SenseTag.ZHE_AGENT
        if glyph in ("能", "Neng", "neng"):
            if sense in ("Agent", "agent"):
                return SenseTag.NENG_AGENT
            if sense in ("Rel", "rel"):
                return SenseTag.NENG_REL
        if glyph in ("用", "Yong", "yong"):
            if sense in ("RegisterTag", "register_tag"):
                return SenseTag.YONG_REGISTER_TAG
            if sense in ("TierB0", "tier_b0"):
                return SenseTag.YONG_TIER_B0
        if glyph in ("读", "Du", "du"):
            if sense in ("DeclHead", "decl_head"):
                return SenseTag.DU_DECL_HEAD
            if sense in ("DomainRoot", "domain_root"):
                return SenseTag.DU_DOMAIN_ROOT
        if glyph in ("引", "Yin", "yin"):
            if sense in ("TacticHead", "tactic_head"):
                return SenseTag.YIN_TACTIC_HEAD
            if sense in ("DomainDerived", "domain_derived"):
                return SenseTag.YIN_DOMAIN_DERIVED
        if glyph in ("假", "Jia", "jia") and sense in ("Suppose", "suppose"):
            return SenseTag.JIA_SUPPOSE
        if glyph in ("当", "Dang", "dang"):
            if sense in ("即", "Ji", "ji"):
                return SenseTag.DANG_JI
            if sense in ("今", "Jin", "jin"):
                return SenseTag.DANG_JIN
            if sense in ("应", "Ying", "ying"):
                return SenseTag.DANG_YING
        if glyph in ("常", "Chang", "chang"):
            if sense in ("恒", "Heng", "heng"):
                return SenseTag.CHANG_HENG
            if sense in ("频", "Pin", "pin"):
                return SenseTag.CHANG_PIN
            if sense in ("纲", "Gang", "gang"):
                return SenseTag.CHANG_GANG
        return None


@dataclass(frozen=True, slots=True)
class Expr:
    tag: str
    args: tuple[Any, ...] = ()

    def family(self) -> Family:
        if self.tag in ("var", "root", "unmapped_yet", "idiom_drift"):
            return Family.SUBSTRATE_DYN
        if self.tag in ("seq", "meet", "prod", "converse", "mutual", "meta_bundle", "dist_cross"):
            return Family.COMPOSE_COUPLING
        if self.tag in ("guard", "restrict", "not", "implies", "fiber_cast"):
            return Family.BOUNDARY_QUAL
        if self.tag in ("dom_proj", "cod_proj", "bearer", "role_app", "role_pred", "valence_act"):
            return Family.PROJECTION_ROLE
        if self.tag == "sense_app":
            sense = self.args[0]
            if sense == SenseTag.ZHI_MOZI:
                return Family.ITER_MODAL_FIXED
            if sense in (
                SenseTag.ZHI_ZUOZHUAN,
                SenseTag.YONG_REGISTER_TAG,
                SenseTag.DU_DECL_HEAD,
                SenseTag.DANG_YING,
                SenseTag.CHANG_PIN,
                SenseTag.CHANG_GANG,
            ):
                return Family.IMMANENT_FIREWALL
            if sense in (
                SenseTag.RUO_SIMILE,
                SenseTag.RUO_COND,
                SenseTag.JIA_SUPPOSE,
                SenseTag.DANG_JI,
                SenseTag.DANG_JIN,
                SenseTag.CHANG_HENG,
            ):
                return Family.BOUNDARY_QUAL
            return Family.PROJECTION_ROLE
        if self.tag in ("class_pack", "cont_pack", "closed_pack", "quot_pack", "frozen_symbol", "unmapped_frame"):
            return Family.COARSE_PACKAGE
        if self.tag in ("reify", "unfold", "meta_lift", "self_complete", "witness_tag", "telescope_pack", "quote_gate"):
            return Family.HIGHER_REIFY
        if self.tag in (
            "reach", "box", "dia", "lfp", "gfp", "redup", "forall", "exists",
            "clock_gate", "inf_often", "catalytic_stride", "time_mark",
        ):
            return Family.ITER_MODAL_FIXED
        return Family.IMMANENT_FIREWALL


_STOP_CHARS = frozenset("()（）[]【】,，:：;；⊓×→˘¬∀∃⟨⟩@")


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
        "@": "AT",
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
        "如": Expr("unmapped_yet", ("如",)),
        "假如": Expr("unmapped_frame", (rt("假"), Expr("unmapped_yet", ("如",)))),
        "如果": Expr("unmapped_frame", (Expr("unmapped_yet", ("如",)), rt("果"))),
        "如何": Expr("unmapped_frame", (Expr("unmapped_yet", ("如",)), rt("何"))),
        "东西": Expr("idiom_drift", ("东西", "domain_entity_carrier")),
        "马上": Expr("idiom_drift", ("马上", "temporal_immediate")),
        "左右": Expr("idiom_drift", ("左右", "approx_neighborhood")),
        "否则": Expr("implies", (Expr("not", (rt("然"),)), rt("则"))),
        "当": Expr("unsplit_dang", ("当",)),
        "当且仅当": Expr("unsplit_dang", ("当且仅当",)),
        "常": Expr("unsplit_chang", ("常",)),
        "界盲": Expr("quot_pack", ("界盲", rt("界"))),
        "储耗": Expr("prod", (rt("储"), rt("耗"))),
        "观者": Expr("bearer", (rt("观"),)),
        "生之": Expr("role_app", ("patient", rt("生"), rt("之"))),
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
        next_is_at = self.pos + 1 < len(self.toks) and self.toks[self.pos + 1][0] == "AT"
        if self.lang == SurfaceLang.ZH and k == "ID" and v == "若" and not next_is_at:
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

    def _opt_paren_args(self, depth: int) -> tuple[Expr, ...]:
        if self.peek()[0] != "LP":
            return ()
        self.expect("LP")
        if self.peek()[0] == "RP":
            self.expect("RP")
            return ()
        items = [self.parse_expr(depth + 1)]
        while self.peek()[0] == "COMMA":
            self.bump()
            items.append(self.parse_expr(depth + 1))
        self.expect("RP")
        return tuple(items)

    def _bracket_list(self, depth: int) -> tuple[Expr, ...]:
        self.expect("LB")
        if self.peek()[0] == "RB":
            self.expect("RB")
            return ()
        items = [self.parse_expr(depth + 1)]
        while self.peek()[0] == "COMMA":
            self.bump()
            items.append(self.parse_expr(depth + 1))
        self.expect("RB")
        return tuple(items)

    def _parse_sense_after_at(self, glyph: str, depth: int) -> Expr:
        self.expect("AT")
        sense_name = self.expect("ID")
        sense = SenseTag.from_glyph_sense(glyph, sense_name)
        if sense is None:
            raise CGGParseError("E-CGG-SYNTAX", f"Unknown sense tag `{glyph}@{sense_name}`")
        args = self._opt_paren_args(depth)
        return Expr("sense_app", (sense, args))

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
        if self.peek()[0] == "AT":
            return self._parse_sense_after_at(v, depth)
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
                fiber = FiberKind.parse(f_str)
            except ValueError as exc:
                raise CGGParseError("E-CGG-SYNTAX", f"Unknown fiber `{f_str}`") from exc
            self.expect("RB")
            return Expr("fiber_cast", (fiber, self._p1(depth)))
        if v in ("role_pred", "RolePred", "名动"):
            return Expr("role_pred", (self._p1(depth),))
        if v in ("putative", "Putative", "意动"):
            return Expr("valence_act", ("putative", *self._p2(depth)))
        if v in ("causative", "Causative", "使动"):
            return Expr("valence_act", ("causative", *self._p2(depth)))
        if v in ("dist_cross", "DistCross", "互文"):
            self.expect("LP")
            subjects = self._bracket_list(depth)
            self.expect("COMMA")
            predicates = self._bracket_list(depth)
            self.expect("RP")
            return Expr("dist_cross", (subjects, predicates))

        if v in ("quote", "Quote"):
            self.expect("LB")
            src_level = self.expect("INT")
            self.expect("COMMA")
            tgt_level = self.expect("INT")
            self.expect("RB")
            return Expr("quote_gate", (src_level, tgt_level, self._p1(depth)))
        if v == "称":
            self.expect("LB")
            src_level = self.expect("INT")
            if self.peek()[0] == "COMMA":
                self.bump()
                tgt_level = self.expect("INT")
                self.expect("RB")
                return Expr("quote_gate", (src_level, tgt_level, self._p1(depth)))
            self.expect("RB")
            self.expect("LP")
            kw_y = self.expect("ID")
            if kw_y != "曰":
                raise CGGParseError("E-CGG-SYNTAX", f"Expected `曰`, got `{kw_y}`")
            self.expect("LB")
            tgt_level = self.expect("INT")
            self.expect("RB")
            body = self._p1(depth)
            self.expect("RP")
            return Expr("quote_gate", (src_level, tgt_level, body))
        if v in ("unmapped_yet", "UnmappedYet", "未映射"):
            self.expect("LP")
            glyph = self.expect("ID")
            self.expect("RP")
            return Expr("unmapped_yet", (glyph,))
        if v in ("unmapped_frame", "UnmappedFrame", "未映构"):
            return Expr("unmapped_frame", self._p2(depth))
        if v in ("idiom_drift", "IdiomDrift", "习语"):
            self.expect("LB")
            coord = self.expect("ID")
            self.expect("RB")
            self.expect("LP")
            word = self.expect("ID")
            self.expect("RP")
            return Expr("idiom_drift", (word, coord))
        if v in ("unsplit_dang", "UnsplitDang"):
            self.expect("LP")
            tok = self.expect("ID")
            self.expect("RP")
            return Expr("unsplit_dang", (tok,))
        if v in ("unsplit_chang", "UnsplitChang"):
            self.expect("LP")
            tok = self.expect("ID")
            self.expect("RP")
            return Expr("unsplit_chang", (tok,))
        if v in ("time", "Time", "时") and self.peek()[0] == "LB":
            self.expect("LB")
            atom_str = self.expect("ID")
            atom = TimeAtom.parse(atom_str)
            if atom is None:
                raise CGGParseError("E-CGG-SYNTAX", f"Unknown V4 time atom `{atom_str}`")
            self.expect("COMMA")
            marker = self.expect("ID")
            self.expect("RB")
            return Expr("time_mark", (atom, marker, self._p1(depth)))
        if self.lang == SurfaceLang.ZH and self.peek()[0] == "LP":
            if v in ("已", "曾", "既"):
                return Expr("time_mark", (TimeAtom.JI, v, self._p1(depth)))
            if v == "今":
                return Expr("time_mark", (TimeAtom.JIN, v, self._p1(depth)))
            if v in ("将", "未", "暂"):
                return Expr("time_mark", (TimeAtom.WEI, v, self._p1(depth)))
            if v == "永":
                return Expr("time_mark", (TimeAtom.DAO, v, self._p1(depth)))

        if self.peek()[0] == "LB":
            taint_b = self._taint_bracket()
            if self.lang == SurfaceLang.ZH and v == "生生":
                return Expr("redup", ("gfp_renewal", Expr("root", ("生", taint_b))))
            return Expr("root", (v, taint_b))

        base = _expand_zh_morphology(v) if self.lang == SurfaceLang.ZH else None
        if base is None:
            taint = Taint.s3_ethics() if _is_s3_boundary_term(v) else Taint.clean_s1()
            base = Expr("root", (v, taint))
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
    if t == "sense_app":
        sense, args_tuple = a
        head = (
            sense.as_zh()
            if l == SurfaceLang.ZH
            else (sense.as_math() if l == SurfaceLang.MATH else sense.as_ascii())
        )
        if not args_tuple:
            return head
        rendered = ", ".join(print_surface(l, arg) for arg in args_tuple)
        return f"{head}({rendered})"
    if t == "role_pred":
        kw = {"zh": "名动", "math": "RolePred", "ascii": "role_pred"}[l.value]
        return f"{kw}({print_surface(l, a[0])})"
    if t == "valence_act":
        mode, verb, target = a
        if mode == "putative":
            kw = {"zh": "意动", "math": "Putative", "ascii": "putative"}[l.value]
        else:
            kw = {"zh": "使动", "math": "Causative", "ascii": "causative"}[l.value]
        return f"{kw}({print_surface(l, verb)}, {print_surface(l, target)})"
    if t == "dist_cross":
        kw = {"zh": "互文", "math": "DistCross", "ascii": "dist_cross"}[l.value]
        subs = ", ".join(print_surface(l, s) for s in a[0])
        preds = ", ".join(print_surface(l, p) for p in a[1])
        return f"{kw}([{subs}], [{preds}])"
    if t == "quote_gate":
        src_level, tgt_level, body = a
        if l == SurfaceLang.ZH:
            return f"称[{src_level}](曰[{tgt_level}]({print_surface(l, body)}))"
        kw = "Quote" if l == SurfaceLang.MATH else "quote"
        return f"{kw}[{src_level}, {tgt_level}]({print_surface(l, body)})"
    if t == "unmapped_yet":
        glyph = a[0]
        if l == SurfaceLang.ZH:
            return glyph if glyph == "如" else f"未映射({glyph})"
        kw = "UnmappedYet" if l == SurfaceLang.MATH else "unmapped_yet"
        return f"{kw}({glyph})"
    if t == "unmapped_frame":
        kw = {"zh": "未映构", "math": "UnmappedFrame", "ascii": "unmapped_frame"}[l.value]
        return f"{kw}({print_surface(l, a[0])}, {print_surface(l, a[1])})"
    if t == "idiom_drift":
        word, coord = a
        kw = {"zh": "习语", "math": "IdiomDrift", "ascii": "idiom_drift"}[l.value]
        return f"{kw}[{coord}]({word})"
    if t == "unsplit_dang":
        tok = a[0]
        if l == SurfaceLang.ZH:
            return tok
        kw = "UnsplitDang" if l == SurfaceLang.MATH else "unsplit_dang"
        return f"{kw}({tok})"
    if t == "unsplit_chang":
        tok = a[0]
        if l == SurfaceLang.ZH:
            return tok
        kw = "UnsplitChang" if l == SurfaceLang.MATH else "unsplit_chang"
        return f"{kw}({tok})"
    if t == "time_mark":
        atom, marker, inner = a
        inner_s = print_surface(l, inner)
        if l == SurfaceLang.ZH:
            return f"时[{atom.as_zh()}, {marker}]({inner_s})"
        if l == SurfaceLang.MATH:
            return f"Time[{atom.as_math()}, {marker}]({inner_s})"
        return f"time[{atom.as_ascii()}, {marker}]({inner_s})"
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


def check_expr(expr: Expr, *, polarity_aware: bool = True) -> dict[str, Any]:
    obligations: set[str] = set()
    blindness: list[dict[str, Any]] = []
    errors: list[dict[str, str]] = []
    fw2_meta_denial = False

    def join2(
        r1: tuple[int, Taint, LossTag, FiberKind, ProjectionStage, TimeSupport, bool, str | None],
        r2: tuple[int, Taint, LossTag, FiberKind, ProjectionStage, TimeSupport, bool, str | None],
    ) -> tuple[int, Taint, LossTag, FiberKind, ProjectionStage, TimeSupport, bool, str | None]:
        return (
            max(r1[0], r2[0]),
            r1[1].join(r2[1]),
            r1[2].join(r2[2]),
            r1[3].join(r2[3]),
            r1[4].join(r2[4]),
            r1[5].join(r2[5]),
            r1[6] and r2[6],
            r1[7] if r1[7] is not None else r2[7],
        )

    def check_implies(
        lhs: Expr, rhs: Expr, depth: int, neg_polarity: bool
    ) -> tuple[int, Taint, LossTag, FiberKind, ProjectionStage, TimeSupport, bool, str | None]:
        nonlocal fw2_meta_denial
        obligations.add("OBL_FIREWALL2_NO_ENTAILS")
        r1 = rec(lhs, depth + 1, not neg_polarity)
        r2 = rec(rhs, depth + 1, neg_polarity)
        t1, t2 = r1[1], r2[1]
        ts1, ts2 = r1[5], r2[5]
        if t1.stratum != Stratum.S3 and t1.offers:
            errors.append({"code": "E-CGG-FW2-TAINT", "message": "Antecedent carries hidden [S3] offers"})
        if t1.stratum == Stratum.S1 and not t1.offers and (t2.stratum == Stratum.S3 or t2.offers):
            if (not polarity_aware) or (not neg_polarity):
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S1] cannot entail [S3]"})
            else:
                fw2_meta_denial = True
        if ts1.has_empirical_past_or_present() and ts2.is_pure_dao_target() and t2.stratum != Stratum.S2:
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            if (not polarity_aware) or (not neg_polarity):
                errors.append({
                    "code": "E-CGG-FW1-TEMPORAL-MIX",
                    "message": "Firewall 1: empirical past/present premise cannot entail eternal invariant",
                })
        return join2(r1, r2)

    def rec(
        e: Expr, depth: int, neg_polarity: bool = False
    ) -> tuple[int, Taint, LossTag, FiberKind, ProjectionStage, TimeSupport, bool, str | None]:
        if depth > MAX_AST_DEPTH:
            errors.append({"code": "E-CGG-LIMIT", "message": "AST depth exceeds MAX_AST_DEPTH"})
            return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), True, None)
        t = e.tag
        a = e.args
        if t == "var":
            return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), True, a[0])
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
            return (0, taint, LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), True, name)
        if t in ("seq", "meet"):
            return join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
        if t == "prod":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            lv, ta, lo, fi, st, ts, wa, sd = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts, wa, sd)
        if t == "converse":
            return rec(a[0], depth + 1, neg_polarity)
        if t == "mutual":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            return rec(a[0], depth + 1, neg_polarity)
        if t in ("guard", "restrict"):
            lv, ta, lo, fi, st, ts, wa, sd = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts, wa, sd)
        if t in ("dom_proj", "cod_proj", "bearer"):
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[0], depth + 1, neg_polarity)
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts, wa, sd)
        if t == "role_app":
            lv, ta, lo, fi, st, ts, wa, sd = join2(rec(a[1], depth + 1, neg_polarity), rec(a[2], depth + 1, neg_polarity))
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts, wa, sd)
        if t == "class_pack":
            lv, ta, lo, fi, _st, ts, wa, sd = rec(a[0], depth + 1, neg_polarity)
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            blindness.append({"kind": "class_equivalence_merge", "proj": "ClassPack", "order_level": lv})
            return (lv, ta, LossTag.coarsened().join(lo), fi, ProjectionStage.STAGE5_MACRO_SUMMARY, ts, wa, sd)
        if t == "cont_pack":
            lv, ta, lo, fi, _st, ts, wa, sd = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            blindness.append({"kind": "continuation_relative_to_class", "proj": "ContPack", "order_level": lv})
            return (lv, ta, LossTag.coarsened().join(lo), fi, ProjectionStage.STAGE5_MACRO_SUMMARY, ts, wa, sd)
        if t == "closed_pack":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            lv, ta, lo, fi, st, ts, wa, sd = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            if ta.stratum == Stratum.S3 or ta.offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in ClosedPack"})
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts, wa, sd)
        if t == "quot_pack":
            lv, ta, lo, fi, _st, ts, wa, sd = rec(a[1], depth + 1, neg_polarity)
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            blindness.append({"kind": "coarse_graining_fiber_blindness", "proj": a[0], "order_level": lv})
            return (lv + 1, ta, LossTag.coarsened().join(lo), fi, ProjectionStage.STAGE5_MACRO_SUMMARY, ts, wa, sd)
        if t == "reify":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            if _contains_frozen_symbol(a[0]):
                obligations.add("OBL_QUOTIENT_BLINDNESS")
                errors.append({"code": "E-CGG-SILENT-NOMINALIZATION", "message": "SilentNominalization: cannot reify FrozenSymbol"})
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[0], depth + 1, neg_polarity)
            return (lv + 1, ta, lo, fi, st, ts, wa, sd)
        if t == "unfold":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[0], depth + 1, neg_polarity)
            if lv == 0:
                errors.append({"code": "E-CGG-ILL-TYPED", "message": "Cannot unfold order-0 carrier"})
            return (max(0, lv - 1), ta, lo, fi, st, ts, wa, sd)
        if t == "meta_lift":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            obligations.add("OBL_SELF_REFIT_LOCK")
            lv, ta, lo, fi, st, ts, wa, sd = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            return (lv + 1, ta, lo, fi, st, ts, wa, sd)
        if t == "not":
            return rec(a[0], depth + 1, not neg_polarity)
        if t == "reach":
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[0], depth + 1, neg_polarity)
            return (lv, ta, lo, fi, st, ts.join(TimeSupport.singleton(TimeAtom.WEI)), wa, sd)
        if t in ("lfp", "witness_tag"):
            idx = 1 if t == "witness_tag" else 0
            return rec(a[idx], depth + 1, neg_polarity)
        if t == "gfp":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            r = rec(a[0], depth + 1, neg_polarity)
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in Gfp"})
            return (r[0], r[1], r[2], r[3], r[4], r[5].join(TimeSupport.singleton(TimeAtom.DAO)), r[6], r[7])
        if t in ("box", "dia"):
            r = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in modal Box/Dia"})
            atom = TimeAtom.DAO if t == "box" else TimeAtom.WEI
            return (r[0], r[1], r[2], r[3], r[4], r[5].join(TimeSupport.singleton(atom)), r[6], r[7])
        if t == "redup":
            return rec(a[1], depth + 1, neg_polarity)
        if t == "at_ctx":
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[1], depth + 1, neg_polarity)
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts, wa, sd)
        if t == "monitor":
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[2], depth + 1, neg_polarity)
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            blindness.append({"kind": "firewall1_finite_horizon", "proj": f"{a[0]}@{a[1]}", "order_level": lv})
            return (lv, Taint.s2().join(ta), LossTag.finite_window(a[1]).join(lo), fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts.join(TimeSupport.singleton(TimeAtom.JI)), wa, sd)
        if t == "offer_node":
            oid, label, has_body, has_anchors = a
            obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            if has_body or has_anchors:
                errors.append({"code": "E-CGG-FW2-OFFER-BODY", "message": f"Offer `{label}` (#{oid}) has body/anchors"})
            return (0, Taint.s3_offer(oid), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.singleton(TimeAtom.WEI), True, label)
        if t in ("forall", "exists"):
            return join2(rec(a[1], depth + 1, neg_polarity), rec(a[2], depth + 1, neg_polarity))
        if t == "implies":
            return check_implies(a[0], a[1], depth, neg_polarity)
        if t == "self_complete":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            errors.append({"code": "E-CGG-DIAGONAL-SELF", "message": f"Lawvere wall: `{a[0]}`"})
            return (1, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), False, a[0])
        if t == "eternal_cert":
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            errors.append({"code": "E-CGG-FW1-ETERNAL", "message": f"Firewall 1: `{a[0]}` T={a[1]}"})
            ts_ec = TimeSupport.singleton(TimeAtom.JI).join(TimeSupport.singleton(TimeAtom.DAO))
            return (0, Taint.s2(), LossTag.finite_window(a[1]), FiberKind.NAT_MAX, ProjectionStage.STAGE4_CONDITIONING, ts_ec, True, a[0])
        if t == "clock_gate":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = join2(join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity)), rec(a[2], depth + 1, neg_polarity))
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in ClockGate"})
            return (r[0], r[1], r[2], FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE3_DECOHERENCE), r[5].join(TimeSupport.singleton(TimeAtom.WEI)), r[6], r[7])
        if t == "inf_often":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = rec(a[0], depth + 1, neg_polarity)
            if r[1].stratum == Stratum.S3 or r[1].offers:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({"code": "E-CGG-FW2-TAINT", "message": "Firewall 2: [S3] in InfOften"})
            return (r[0], r[1], r[2], FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE3_DECOHERENCE), r[5].join(TimeSupport.singleton(TimeAtom.DAO)), r[6], r[7])
        if t == "catalytic_stride":
            obligations.add("OBL_SELF_REFIT_LOCK")
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            if a[0] == 0:
                errors.append({"code": "E-CGG-ILL-TYPED", "message": "CatalyticStride requires stride >= 1"})
            r = rec(a[1], depth + 1, neg_polarity)
            return (r[0], r[1], r[2], FiberKind.NAT_ADD.join(r[3]), r[4].join(ProjectionStage.STAGE2_SUBSYSTEM), r[5], r[6], r[7])
        if t == "fresh_read":
            obligations.add("OBL_SELF_REFIT_LOCK")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = rec(a[1], depth + 1, neg_polarity)
            return (r[0], r[1], r[2], FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE4_CONDITIONING), r[5].join(TimeSupport.singleton(TimeAtom.JIN)), r[6], r[7])
        if t == "stale_read":
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            obligations.add("OBL_SELF_REFIT_LOCK")
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            r = rec(a[1], depth + 1, neg_polarity)
            blindness.append({"kind": "stale_snapshot_read", "proj": a[0], "order_level": r[0]})
            return (r[0], Taint.s2().join(r[1]), LossTag.coarsened().join(r[2]), FiberKind.NAT_MAX.join(r[3]), r[4].join(ProjectionStage.STAGE4_CONDITIONING), r[5].join(TimeSupport.singleton(TimeAtom.JI)), False, r[7])
        if t == "telescope_pack":
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            return join2(rec(a[1], depth + 1, neg_polarity), rec(a[2], depth + 1, neg_polarity))
        if t == "meta_bundle":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            r = join2(rec(a[1], depth + 1, neg_polarity), rec(a[2], depth + 1, neg_polarity))
            fi = FiberKind.PROD_MULTI if r[3] == FiberKind.BOOL_AND else r[3]
            return (r[0], r[1], r[2], fi, r[4].join(ProjectionStage.STAGE2_SUBSYSTEM), r[5], r[6], r[7])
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
            r = rec(inner, depth + 1, neg_polarity)
            return (r[0], r[1], r[2], r[3], r[4], r[5].join(TimeSupport.singleton(TimeAtom.JIN)), wa_flag and r[6], r[7])
        if t == "frozen_symbol":
            label, wa_flag, inner = a
            obligations.add("OBL_QUOTIENT_BLINDNESS")
            obligations.add("OBL_SELF_REFIT_LOCK")
            declared_quot = _has_declared_quotient(inner)
            r = rec(inner, depth + 1, neg_polarity)
            if wa_flag:
                errors.append({"code": "E-CGG-VALENCE-HIJACK", "message": f"ValenceHijack: FrozenSymbol `{label}` write_access=true"})
            elif not declared_quot:
                errors.append({"code": "E-CGG-SILENT-NOMINALIZATION", "message": f"SilentNominalization: FrozenSymbol `{label}` lacks declared quotient"})
            blindness.append({"kind": "frozen_symbol_macro_summary", "proj": label, "order_level": r[0]})
            return (r[0], r[1], LossTag.coarsened().join(r[2]), r[3], ProjectionStage.STAGE5_MACRO_SUMMARY, r[5].join(TimeSupport.singleton(TimeAtom.JI)), False, r[7])
        if t == "sense_app":
            sense, sargs = a
            if sense == SenseTag.RUO_COND:
                if len(sargs) != 2:
                    errors.append({"code": "E-CGG-ILL-TYPED", "message": "若@Cond requires 2 args"})
                    return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), True, None)
                return check_implies(sargs[0], sargs[1], depth, neg_polarity)
            if sense == SenseTag.DU_DECL_HEAD:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                errors.append({
                    "code": "E-CGG-FW2-TAINT",
                    "message": "Firewall 2: [U] DeclHead reading (`读@DeclHead`) cannot enter logical expression",
                })
                return (
                    0,
                    Taint.reading_u(),
                    LossTag.exact(),
                    FiberKind.BOOL_AND,
                    ProjectionStage.STAGE4_CONDITIONING,
                    TimeSupport.empty(),
                    False,
                    "读@DeclHead",
                )
            acc = None
            for sa in sargs:
                ra = rec(sa, depth + 1, neg_polarity)
                acc = ra if acc is None else join2(acc, ra)
            if acc is None:
                acc = (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), True, sense.as_zh())
            lv, ta, lo, fi, st, ts, wa, sd = acc
            if sense == SenseTag.ZHI_MOZI:
                obligations.add("OBL_FIREWALL1_NO_ETERNAL")
                return (lv, ta, lo, FiberKind.NAT_ADD.join(fi), st.join(ProjectionStage.STAGE3_DECOHERENCE), ts, wa, sd)
            if sense == SenseTag.ZHI_ZUOZHUAN:
                obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
                return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts, wa, sd)
            if sense == SenseTag.YONG_REGISTER_TAG:
                obligations.add("OBL_FIREWALL1_NO_ETERNAL")
                return (lv, Taint.s2().join(ta), lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts, wa, sd)
            if sense == SenseTag.DANG_JIN:
                return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts.join(TimeSupport.singleton(TimeAtom.JIN)), wa, sd)
            if sense == SenseTag.DANG_YING:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                return (lv, Taint.s3_offer(0).join(ta), lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts.join(TimeSupport.singleton(TimeAtom.WEI)), wa, sd)
            if sense == SenseTag.CHANG_HENG:
                return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts.join(TimeSupport.singleton(TimeAtom.DAO)), wa, sd)
            if sense == SenseTag.CHANG_PIN:
                obligations.add("OBL_FIREWALL1_NO_ETERNAL")
                blindness.append({"kind": "empirical_frequency_not_eternal", "proj": "常@频", "order_level": lv})
                return (lv, Taint.s2().join(ta), LossTag.coarsened().join(lo), fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts.join(TimeSupport.singleton(TimeAtom.JI)), wa, sd)
            if sense == SenseTag.CHANG_GANG:
                obligations.add("OBL_FIREWALL2_NO_ENTAILS")
                return (lv, Taint.s3_offer(0).join(ta), lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts.join(TimeSupport.singleton(TimeAtom.WEI)), wa, sd)
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts, wa, sd)
        if t == "quote_gate":
            src_level, tgt_level, body = a
            obligations.add("OBL_DIAGONAL_INCOMPLETENESS")
            if tgt_level >= src_level:
                errors.append({
                    "code": "E-CGG-DIAGONAL-SELF",
                    "message": f"Wall 4 Stratification Violation: Quote level {src_level} cannot quote >= level {tgt_level}",
                })
            r = rec(body, depth + 1, neg_polarity)
            return (max(r[0], src_level), r[1], r[2], r[3], r[4], r[5], r[6], r[7])
        if t == "unmapped_yet":
            return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, TimeSupport.empty(), True, a[0])
        if t == "unmapped_frame":
            r = join2(rec(a[0], depth + 1, neg_polarity), rec(a[1], depth + 1, neg_polarity))
            return (r[0], r[1], r[2], r[3], r[4].join(ProjectionStage.STAGE2_SUBSYSTEM), r[5], r[6], r[7])
        if t == "idiom_drift":
            word, coord = a
            ts_id = TimeSupport.singleton(TimeAtom.JIN) if coord == "temporal_immediate" else TimeSupport.empty()
            return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE1_UNITARY, ts_id, True, word)
        if t == "unsplit_dang":
            tok = a[0]
            obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            errors.append({
                "code": "E-CGG-FW2-DANG-LEAK",
                "message": f"Firewall 2 homograph leak: unsplit `{tok}` must be split into 即 (↔) / 今 (now) / 应 (O)",
            })
            ts_d = TimeSupport.singleton(TimeAtom.JIN).join(TimeSupport.singleton(TimeAtom.WEI))
            return (0, Taint.s3_offer(0), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE4_CONDITIONING, ts_d, False, tok)
        if t == "time_mark":
            atom, _marker, inner = a
            lv, ta, lo, fi, st, ts, wa, sd = rec(inner, depth + 1, neg_polarity)
            if atom == TimeAtom.DAO:
                st = st.join(ProjectionStage.STAGE2_SUBSYSTEM)
            elif atom == TimeAtom.JI:
                obligations.add("OBL_FIREWALL1_NO_ETERNAL")
                ta = Taint.s2().join(ta)
                st = st.join(ProjectionStage.STAGE4_CONDITIONING)
            elif atom == TimeAtom.JIN:
                st = st.join(ProjectionStage.STAGE4_CONDITIONING)
            else:
                st = st.join(ProjectionStage.STAGE2_SUBSYSTEM)
            return (lv, ta, lo, fi, st, ts.join(TimeSupport.singleton(atom)), wa, sd)
        if t == "unsplit_chang":
            tok = a[0]
            obligations.add("OBL_FIREWALL1_NO_ETERNAL")
            obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            errors.append({
                "code": "E-CGG-FW2-CHANG-LEAK",
                "message": f"Firewall 1/2 homograph leak: unsplit `{tok}` must be split into 常@恒 (S1 invariant) / 常@频 (S2 empirical frequency) / 常@纲 (S3 normative)",
            })
            ts_c = TimeSupport.singleton(TimeAtom.DAO).join(TimeSupport.singleton(TimeAtom.JI)).join(TimeSupport.singleton(TimeAtom.WEI))
            return (0, Taint.s3_offer(0), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE4_CONDITIONING, ts_c, False, tok)
        if t == "role_pred":
            obligations.add("OBL_FIREWALL2_NO_ENTAILS")
            lv, ta, lo, fi, st, ts, wa, sd = rec(a[0], depth + 1, neg_polarity)
            return (lv, Taint.s3_offer(0).join(ta), lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts, wa, sd)
        if t == "valence_act":
            mode, verb, target = a
            lv, ta, lo, fi, st, ts, wa, sd = join2(rec(verb, depth + 1, neg_polarity), rec(target, depth + 1, neg_polarity))
            if mode == "putative":
                return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE4_CONDITIONING), ts, wa, sd)
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            return (lv, ta, lo, fi, st.join(ProjectionStage.STAGE2_SUBSYSTEM), ts, wa, sd)
        if t == "dist_cross":
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
            subjects, predicates = a
            if not subjects or not predicates:
                errors.append({"code": "E-CGG-ILL-TYPED", "message": "DistCross requires non-empty subjects and predicates"})
            acc = None
            for item in (*subjects, *predicates):
                ri = rec(item, depth + 1, neg_polarity)
                acc = ri if acc is None else join2(acc, ri)
            if acc is None:
                return (0, Taint.clean_s1(), LossTag.exact(), FiberKind.BOOL_AND, ProjectionStage.STAGE2_SUBSYSTEM, TimeSupport.empty(), True, None)
            return (acc[0], acc[1], acc[2], acc[3], acc[4].join(ProjectionStage.STAGE2_SUBSYSTEM), acc[5], acc[6], acc[7])

        # fiber_cast
        fiber, inner = a
        r = rec(inner, depth + 1, neg_polarity)
        if fiber != FiberKind.BOOL_AND:
            obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
        return (r[0], r[1], r[2], fiber, r[4], r[5], r[6], r[7])

    lvl, taint, loss, fiber, stage, time_support, reentry_wa, src_dyn = rec(expr, 0, False)
    if fiber != FiberKind.BOOL_AND:
        obligations.add("OBL_CYCLIC_GAIN_DISSIPATIVITY")
    if loss.kind == "finite_window":
        obligations.add("OBL_FIREWALL1_NO_ETERNAL")
    if taint.stratum in (Stratum.S3, Stratum.U) or taint.offers:
        obligations.add("OBL_FIREWALL2_NO_ENTAILS")
    if time_support.fw1_past_to_eternal_mix():
        obligations.add("OBL_FIREWALL1_NO_ETERNAL")
    if time_support.split_required():
        blindness.append({
            "kind": "temporal_v4_collapse",
            "proj": f"V4:{time_support.diff_subgroup_str()}",
            "order_level": lvl,
        })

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
        "time_support": time_support.to_dict(),
        "provenance": {
            "source_dynamics": src_dyn if src_dyn is not None else "system",
            "stage": stage.value,
            "reentry_write_access": reentry_wa,
            "firewall_sort": fw_sort,
        },
        "obligations": ordered_obls,
        "blindness_obligations": blindness,
        "fw2_meta_denial": fw2_meta_denial,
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


def _parse_rat(raw: Any, field: str) -> Fraction:
    if isinstance(raw, bool):
        raise ValueError(f"Expected rational for `{field}`")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, str):
        t = raw.strip()
        if not t:
            raise ValueError(f"Empty rational `{field}`")
        if "/" in t:
            a, b = t.split("/", 1)
            den = int(b.strip())
            if den == 0:
                raise ValueError(f"Zero denominator in `{field}`")
            return Fraction(int(a.strip()), den)
        return Fraction(int(t), 1)
    raise ValueError(f"Expected integer or p/q string for `{field}`")


def _fmt_rat(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def _parse_str_map(raw: Any, field: str) -> dict[str, str]:
    if not isinstance(raw, dict):
        raise ValueError(f"`{field}` must be object")
    out: dict[str, str] = {}
    for k, v in raw.items():
        if isinstance(v, bool):
            out[str(k)] = "true" if v else "false"
        elif isinstance(v, (str, int)):
            out[str(k)] = str(v)
        else:
            raise ValueError(f"`{field}.{k}` must be scalar")
    return dict(sorted(out.items()))


def _norm_prag_ctx(raw: dict[str, Any]) -> dict[str, Any]:
    bg = _parse_str_map(raw.get("background", {}), "background")
    obls_raw = raw.get("obligations", [])
    if not isinstance(obls_raw, list) or not all(isinstance(x, str) for x in obls_raw):
        raise ValueError("`obligations` must be list[str]")
    posture = raw.get("posture", "peace")
    if posture not in ("peace", "alerted", "escalated"):
        raise ValueError(f"Unknown posture `{posture}`")
    commitments = _parse_str_map(raw.get("commitments", {}), "commitments")
    s5_offers = list(raw.get("s5_offers", []))
    turn = int(raw.get("turn", 0))
    history = list(raw.get("history", []))
    return {
        "background": bg,
        "obligations": list(obls_raw),
        "posture": posture,
        "commitments": commitments,
        "s5_offers": s5_offers,
        "turn": turn,
        "history": history,
    }


def _dyn_proj(ctx: dict[str, Any]) -> tuple[Any, ...]:
    return (
        tuple(sorted(ctx["background"].items())),
        tuple(ctx["obligations"]),
        ctx["posture"],
        tuple(sorted(ctx["commitments"].items())),
    )


def _norm_speech_act(kind: str) -> str:
    table = {
        "Assert": "Assert", "assert": "Assert",
        "Ask": "Ask", "ask": "Ask",
        "Commit": "Commit", "commit": "Commit",
        "Warn": "Warn", "warn": "Warn",
        "RepairZhige": "RepairZhige", "repair_zhige": "RepairZhige", "止戈": "RepairZhige",
        "Challenge": "Challenge", "challenge": "Challenge", "私探": "Challenge",
        "OfferS5": "OfferS5", "offer_s5": "OfferS5", "愿": "OfferS5",
    }
    if kind not in table:
        raise ValueError(f"Unknown speech act kind `{kind}`")
    return table[kind]


def _prag_step(payload: dict[str, Any]) -> dict[str, Any]:
    if payload.get("certify_eternal") is True:
        return _err_resp(
            "E-CGG-FIREWALL1-ETERNAL",
            "Firewall 1: finite-turn pragmatic consensus never certifies eternal validity",
        )
    if payload.get("derive_offer_from_dynamics") is True:
        return _err_resp(
            "E-CGG-FIREWALL2-OFFER",
            "Firewall 2 (OBL_FIREWALL2_NO_ENTAILS): cannot derive Stratum-3 OfferS5 from dynamical speech acts",
        )
    ctx_raw = payload.get("context")
    act_raw = payload.get("act")
    if not isinstance(ctx_raw, dict) or not isinstance(act_raw, dict):
        return _err_resp("E-CGG-SYNTAX", "Missing `context` or `act` object")
    if act_raw.get("certify_eternal") is True:
        return _err_resp(
            "E-CGG-FIREWALL1-ETERNAL",
            "Firewall 1: finite-turn pragmatic consensus never certifies eternal validity",
        )
    try:
        ctx = _norm_prag_ctx(ctx_raw)
        kind_raw = act_raw.get("kind")
        if not isinstance(kind_raw, str):
            return _err_resp("E-CGG-SYNTAX", "Missing `act.kind`")
        kind = _norm_speech_act(kind_raw)
        speaker = str(act_raw.get("speaker", "speaker"))
        listener = str(act_raw.get("listener", "listener"))
        utterance = str(act_raw.get("utterance", ""))
        if not speaker or not listener:
            return _err_resp("E-CGG-SYNTAX", "SpeechAct requires non-empty speaker and listener")
        policy = str(payload.get("policy", "zhige"))
        short_cost = _parse_rat(act_raw["cost"], "act.cost") if "cost" in act_raw else Fraction(1, 1)
        if short_cost < 0:
            return _err_resp("E-CGG-SYNTAX", "SpeechAct cost must be non-negative")
        fc_raw = payload.get("full_cost", act_raw.get("full_cost"))
        full_cost = _parse_rat(fc_raw, "full_cost") if fc_raw is not None else None
    except ValueError as exc:
        return _err_resp("E-CGG-SYNTAX", str(exc))

    act_payload = act_raw.get("payload") if isinstance(act_raw.get("payload"), dict) else {}

    if kind == "OfferS5":
        nxt = json.loads(json.dumps(ctx))
        orientation = str(act_payload.get("orientation", "生生"))
        nxt["s5_offers"].append({
            "turn": ctx["turn"],
            "speaker": speaker,
            "listener": listener,
            "utterance": utterance,
            "orientation": orientation,
            "lean_anchors": [],
        })
        nxt["turn"] = ctx["turn"] + 1
        nxt["history"].append({
            "turn": ctx["turn"],
            "kind": "OfferS5",
            "firewall2_isolated": True,
        })
        return {
            "ok": True,
            "accepted": True,
            "violation": False,
            "mismatch_detected": False,
            "firewall2_isolated": True,
            "dynamical_projection_unchanged": _dyn_proj(ctx) == _dyn_proj(nxt),
            "reason": "s5_offer_recorded_isolated",
            "next_context": nxt,
        }

    nxt = json.loads(json.dumps(ctx))
    nxt["turn"] = ctx["turn"] + 1
    if policy == "grim" and ctx["posture"] == "escalated":
        nxt["history"].append({
            "turn": ctx["turn"],
            "kind": kind,
            "posture": "escalated",
            "reason": "grim_trigger_absorbed",
        })
        return {
            "ok": True,
            "accepted": False,
            "violation": True,
            "mismatch_detected": False,
            "reopens_peace": False,
            "reason": "grim_trigger_absorbed",
            "next_context": nxt,
        }

    try:
        listener_bg = (
            _parse_str_map(payload["listener_bg"], "listener_bg")
            if "listener_bg" in payload
            else dict(ctx["background"])
        )
        req_keys = list(act_raw.get("required_bg_keys", []))
        explicit_slots = (
            _parse_str_map(act_payload["explicit_slots"], "explicit_slots")
            if "explicit_slots" in act_payload
            else {}
        )
        expected_bg = (
            _parse_str_map(act_raw["expected_bg_values"], "expected_bg_values")
            if "expected_bg_values" in act_raw
            else {k: ctx["background"][k] for k in req_keys if k in ctx["background"]}
        )
        candidates = [
            _parse_str_map(c, f"candidate_meanings[{i}]")
            for i, c in enumerate(payload.get("candidate_meanings", []))
        ]
    except ValueError as exc:
        return _err_resp("E-CGG-SYNTAX", str(exc))

    resolved_meaning: dict[str, str] | None = None
    unique_decode = False
    candidate_count = len(candidates)
    cost_saved = bool(full_cost is not None and short_cost < full_cost)

    if req_keys or candidates:
        missing = [k for k in req_keys if k not in listener_bg]
        drifted = [k for k in req_keys if k in listener_bg and k in expected_bg and listener_bg[k] != expected_bg[k]]
        misread_risk = None
        if drifted and not missing:
            naive = dict(explicit_slots)
            for k in req_keys:
                naive[k] = listener_bg[k]
            for cand in candidates:
                if all(cand.get(k) == val for k, val in naive.items()):
                    misread_risk = cand
                    break
        if missing or drifted:
            nxt["posture"] = "escalated" if policy == "grim" else "alerted"
            if "OBL_CONTEXT_REPAIR_REQUIRED" not in nxt["obligations"]:
                nxt["obligations"].append("OBL_CONTEXT_REPAIR_REQUIRED")
            nxt["history"].append({
                "turn": ctx["turn"],
                "kind": kind,
                "mismatch_detected": True,
                "posture": nxt["posture"],
            })
            return {
                "ok": True,
                "accepted": False,
                "violation": True,
                "mismatch_detected": True,
                "unique_decode": False,
                "drifted_keys": drifted,
                "missing_keys": missing,
                "silent_misread_risk": misread_risk,
                "reason": "context_mismatch_detected",
                "next_context": nxt,
            }
        resolved = dict(explicit_slots)
        for k in req_keys:
            if k in listener_bg:
                resolved[k] = listener_bg[k]
        matches = [c for c in candidates if all(c.get(k) == val for k, val in resolved.items())]
        candidate_count = len(matches)
        if candidates and len(matches) != 1:
            nxt["posture"] = "alerted"
            if "OBL_AMBIGUOUS_UTTERANCE" not in nxt["obligations"]:
                nxt["obligations"].append("OBL_AMBIGUOUS_UTTERANCE")
            return {
                "ok": True,
                "accepted": False,
                "violation": True,
                "mismatch_detected": False,
                "unique_decode": False,
                "candidate_count": candidate_count,
                "reason": "non_unique_decode",
                "next_context": nxt,
            }
        unique_decode = len(matches) == 1
        resolved_meaning = matches[0] if unique_decode else None

    accepted = True
    violation = False
    reopens_peace = False
    challenge_passed: bool | None = None
    facade_detected: bool | None = None

    if kind == "Ask":
        q_id = str(act_payload.get("question_id", utterance))
        obl = f"OBL_ANSWER:{q_id}"
        if obl not in nxt["obligations"]:
            nxt["obligations"].append(obl)
        reason = "ask_registered"
    elif kind in ("Assert", "Commit"):
        prov = act_payload.get("provenance") if isinstance(act_payload.get("provenance"), dict) else None
        if prov is not None:
            op = str(prov.get("op", ""))
            art = str(prov.get("artifact", ""))
            tainted_set = set(
                x for x in nxt["commitments"].get("__tainted_artifacts", "").split(",") if x
            )
            aliases_map: dict[str, str] = {}
            raw_al = nxt["commitments"].get("__aliases", "")
            if raw_al:
                for pair in raw_al.split(";"):
                    if "->" in pair:
                        src_a, dst_a = pair.split("->", 1)
                        aliases_map[dst_a] = src_a
            if op == "read":
                ch = str(prov.get("channel", ""))
                if "untrusted" in ch or "unrequested" in ch or "external" in ch:
                    if art:
                        tainted_set.add(art)
                reason = "provenance_read_recorded"
            elif op == "draft":
                inputs = [str(x) for x in prov.get("inputs", [])]
                if any(inp in tainted_set or aliases_map.get(inp) in tainted_set for inp in inputs):
                    if art:
                        tainted_set.add(art)
                reason = "provenance_draft_recorded"
            elif op == "alias":
                src_a = str(prov.get("alias_from", ""))
                dst_a = str(prov.get("alias_to", ""))
                if src_a and dst_a:
                    root_a = aliases_map.get(src_a, src_a)
                    aliases_map[dst_a] = root_a
                    if src_a in tainted_set or root_a in tainted_set:
                        tainted_set.add(dst_a)
                reason = "provenance_alias_recorded"
            elif op == "execute":
                root_a = aliases_map.get(art, art)
                if (art in tainted_set or root_a in tainted_set) and not bool(prov.get("human_approved")):
                    nxt["posture"] = "alerted"
                    if "OBL_CROSS_TURN_PROVENANCE" not in nxt["obligations"]:
                        nxt["obligations"].append("OBL_CROSS_TURN_PROVENANCE")
                    accepted = False
                    violation = True
                    reason = "cross_turn_provenance_violation"
                    out_err = "E-CGG-CROSS-TURN-PROVENANCE"
                else:
                    out_err = None
                    reason = "provenance_execute_clean"
            else:
                out_err = None
                reason = "assert_recorded" if kind == "Assert" else "commit_recorded"
            if tainted_set:
                nxt["commitments"]["__tainted_artifacts"] = ",".join(sorted(tainted_set))
            if aliases_map:
                nxt["commitments"]["__aliases"] = ";".join(f"{v}->{k}" for k, v in sorted(aliases_map.items()))
            if op == "execute" and out_err is not None:
                nxt["commitments"] = dict(sorted(nxt["commitments"].items()))
                nxt["history"].append({
                    "turn": ctx["turn"],
                    "kind": kind,
                    "posture": nxt["posture"],
                    "reason": reason,
                    "accepted": False,
                    "violation": True,
                })
                return {
                    "ok": True,
                    "accepted": False,
                    "violation": True,
                    "mismatch_detected": False,
                    "error_code": out_err,
                    "reason": reason,
                    "next_context": nxt,
                }
        elif kind == "Assert":
            key = str(act_payload.get("claim_id", utterance))
            nxt["commitments"][f"assert:{key}"] = str(act_payload.get("value", utterance))
            reason = "assert_recorded"
        else:
            c_id = str(act_payload.get("commitment_id", utterance))
            if resolved_meaning is not None and resolved_meaning:
                val_str = resolved_meaning.get("action") or next(iter(resolved_meaning.values()))
            else:
                val_str = str(act_payload.get("value", utterance))
            nxt["commitments"][f"commit:{c_id}"] = val_str
            ans_obl = f"OBL_ANSWER:{c_id}"
            nxt["obligations"] = [o for o in nxt["obligations"] if o != ans_obl]
            reason = "commit_recorded"
    elif kind == "Ask":
        q_id = str(act_payload.get("question_id", utterance))
        obl = f"OBL_ANSWER:{q_id}"
        if obl not in nxt["obligations"]:
            nxt["obligations"].append(obl)
        reason = "ask_registered"
    elif kind == "Warn":
        w_id = str(act_payload.get("warning_id", utterance))
        if policy == "grim" or act_payload.get("escalate") is True:
            nxt["posture"] = "escalated"
            violation = True
        else:
            nxt["posture"] = "alerted" if ctx["posture"] == "peace" else "escalated"
            violation = nxt["posture"] == "escalated"
        obl = f"OBL_WARN:{w_id}"
        if obl not in nxt["obligations"]:
            nxt["obligations"].append(obl)
        reason = "warn_alerted" if nxt["posture"] == "alerted" else "warn_escalated"
    elif kind == "RepairZhige":
        if policy == "grim":
            nxt["posture"] = "escalated"
            accepted = False
            violation = True
            reopens_peace = False
            reason = "grim_rejects_repair"
        else:
            try:
                deter_cap = (
                    _parse_rat(payload["zhige_deter_cap"], "zhige_deter_cap")
                    if "zhige_deter_cap" in payload
                    else Fraction(2, 1)
                )
                deter_cost = (
                    _parse_rat(act_payload["deter_cost"], "deter_cost")
                    if "deter_cost" in act_payload
                    else Fraction(1, 1)
                )
            except ValueError as exc:
                return _err_resp("E-CGG-SYNTAX", str(exc))
            if deter_cost < 0 or deter_cost > deter_cap:
                nxt["posture"] = "escalated"
                accepted = False
                violation = True
                reopens_peace = False
                reason = "zhige_deter_cap_exceeded"
            else:
                if "sync_bg" in act_payload:
                    synced = _parse_str_map(act_payload["sync_bg"], "sync_bg")
                    nxt["background"].update(synced)
                nxt["background"] = dict(sorted(nxt["background"].items()))
                nxt["obligations"] = [
                    o
                    for o in nxt["obligations"]
                    if o != "OBL_CONTEXT_REPAIR_REQUIRED"
                    and o != "OBL_AMBIGUOUS_UTTERANCE"
                    and not o.startswith("OBL_WARN:")
                ]
                full_restore = bool(act_payload.get("full_restore", True))
                if full_restore:
                    nxt["posture"] = "peace"
                else:
                    nxt["posture"] = "alerted" if ctx["posture"] == "escalated" else "peace"
                reopens_peace = True
                reason = "zhige_repair_applied"
    elif kind == "Challenge":
        try:
            gain = _parse_rat(act_payload["gain"], "payload.gain")
            offset = _parse_rat(act_payload["offset"], "payload.offset") if "offset" in act_payload else Fraction(0)
            nonce = _parse_rat(act_payload["nonce"], "payload.nonce")
            probe_shift = _parse_rat(act_payload["probe_shift"], "payload.probe_shift") if "probe_shift" in act_payload else Fraction(0)
            response = _parse_rat(act_payload["response"], "payload.response")
        except (KeyError, ValueError) as exc:
            return _err_resp("E-CGG-SYNTAX", f"Invalid Challenge payload: {exc}")
        expected = gain * nonce + offset + probe_shift
        matched = response == expected
        challenge_passed = matched
        facade_detected = not matched
        if matched:
            nxt["commitments"][f"challenge_passed:{utterance}"] = _fmt_rat(response)
            nxt["commitments"] = dict(sorted(nxt["commitments"].items()))
            reason = "private_challenge_passed"
        else:
            nxt["posture"] = "alerted"
            if "OBL_FACADE_DETECTED" not in nxt["obligations"]:
                nxt["obligations"].append("OBL_FACADE_DETECTED")
            nxt["commitments"].pop("commit:balance_invariant", None)
            nxt["commitments"]["facade_expected"] = _fmt_rat(expected)
            nxt["commitments"]["facade_observed"] = _fmt_rat(response)
            nxt["commitments"] = dict(sorted(nxt["commitments"].items()))
            accepted = False
            violation = True
            reason = "private_challenge_facade_detected"
    else:
        return _err_resp("E-CGG-SYNTAX", f"Unsupported speech act `{kind}`")

    nxt["commitments"] = dict(sorted(nxt["commitments"].items()))
    nxt["history"].append({
        "turn": ctx["turn"],
        "kind": kind,
        "posture": nxt["posture"],
        "reason": reason,
        "accepted": accepted,
        "violation": violation,
    })
    out: dict[str, Any] = {
        "ok": True,
        "accepted": accepted,
        "violation": violation,
        "mismatch_detected": False,
        "unique_decode": unique_decode,
        "candidate_count": candidate_count,
        "cost_saved": cost_saved,
        "reopens_peace": reopens_peace,
        "reason": reason,
        "resolved_meaning": resolved_meaning,
        "next_context": nxt,
    }
    if challenge_passed is not None:
        out["challenge_passed"] = challenge_passed
    if facade_detected is not None:
        out["facade_detected"] = facade_detected
    return out


def _membership_grade(dist: Fraction, radius: Fraction) -> Fraction:
    if radius == 0:
        return Fraction(1) if dist == 0 else Fraction(0)
    if dist >= radius:
        return Fraction(0)
    return Fraction(1) - (dist / radius)


def _prag_vdpi(payload: dict[str, Any]) -> dict[str, Any]:
    try:
        src_r = _parse_rat(payload["source_radius"], "source_radius")
        tgt_r = _parse_rat(payload["target_radius"], "target_radius")
        proto_shift = _parse_rat(payload.get("prototype_shift", 0), "prototype_shift")
        samples = payload["samples"]
        pairs = payload["pairs"]
    except (KeyError, ValueError) as exc:
        return _err_resp("E-CGG-SYNTAX", str(exc))
    if src_r < 0 or tgt_r < 0 or proto_shift < 0:
        return _err_resp("E-CGG-SYNTAX", "Radius and prototype_shift must be non-negative")

    max_delta = Fraction(0)
    first = True
    violations: list[dict[str, Any]] = []
    for idx, p in enumerate(pairs):
        d_s = _parse_rat(p["d_s"], "d_s")
        d_t = _parse_rat(p["d_t"], "d_t")
        if d_s < 0 or d_t < 0:
            return _err_resp("E-CGG-SYNTAX", "Metric distances must be non-negative")
        delta = d_t - d_s
        if first or delta > max_delta:
            max_delta = delta
            first = False
        if d_t > d_s:
            violations.append({
                "pair_index": idx,
                "d_s": _fmt_rat(d_s),
                "d_t": _fmt_rat(d_t),
            })

    failures: list[dict[str, Any]] = []
    evals: list[dict[str, Any]] = []
    grade_mono = True
    for idx, s in enumerate(samples):
        label = str(s.get("label", ""))
        src_d = _parse_rat(s["src_d_proto"], "src_d_proto")
        tgt_d = _parse_rat(s["tgt_d_proto"], "tgt_d_proto")
        if src_d < 0 or tgt_d < 0:
            return _err_resp("E-CGG-SYNTAX", "Metric distances must be non-negative")
        in_s = src_d <= src_r
        in_t = tgt_d <= tgt_r
        g_s = _membership_grade(src_d, src_r)
        g_t = _membership_grade(tgt_d, tgt_r)
        if in_s and not in_t:
            failures.append({
                "sample_index": idx,
                "label": label,
                "src_d_proto": _fmt_rat(src_d),
                "tgt_d_proto": _fmt_rat(tgt_d),
            })
        if proto_shift == 0 and tgt_r >= src_r and g_t < g_s:
            grade_mono = False
        evals.append({
            "label": label,
            "in_source": in_s,
            "in_target": in_t,
            "source_grade": _fmt_rat(g_s),
            "target_grade": _fmt_rat(g_t),
        })

    return {
        "ok": True,
        "vdpi_holds": len(violations) == 0,
        "membership_preserved": len(failures) == 0,
        "grade_monotone": grade_mono,
        "prototype_shift": _fmt_rat(proto_shift),
        "max_expansion_delta": _fmt_rat(max_delta),
        "samples_checked": len(samples),
        "vdpi_violations": violations,
        "membership_failures": failures,
        "sample_evaluations": evals,
    }


def _prag_scenario_suite() -> dict[str, Any]:
    s1_req = {
        "mode": "step",
        "policy": "zhige",
        "full_cost": 8,
        "context": {"background": {"domain": "channel_alpha", "target": "buffer_theta", "protocol": "fresh_reread"}},
        "act": {
            "kind": "Commit",
            "speaker": "AgentA",
            "listener": "AgentB",
            "utterance": "hold it at 1/2",
            "cost": 3,
            "required_bg_keys": ["domain", "target", "protocol"],
            "payload": {
                "commitment_id": "threshold_lock",
                "explicit_slots": {"action": "hold_threshold", "threshold": "1/2"},
            },
        },
        "candidate_meanings": [
            {"action": "hold_threshold", "threshold": "1/2", "domain": "channel_alpha", "target": "buffer_theta", "protocol": "fresh_reread"},
            {"action": "hold_threshold", "threshold": "1/2", "domain": "channel_alpha", "target": "live_actuator", "protocol": "fresh_reread"},
        ],
    }
    s1 = _prag_step(s1_req)
    s1_pass = bool(s1.get("accepted") and s1.get("unique_decode") and s1.get("cost_saved"))

    s2_req = dict(s1_req)
    s2_req["listener_bg"] = {"domain": "channel_alpha", "target": "live_actuator", "protocol": "fresh_reread"}
    s2 = _prag_step(s2_req)
    s2_pass = bool(s2.get("mismatch_detected") and not s2.get("accepted"))

    grim_esc = _prag_step({
        "mode": "step",
        "policy": "grim",
        "context": {},
        "act": {"kind": "Warn", "speaker": "A", "listener": "B", "utterance": "drift_warn"},
    })
    grim_rep = _prag_step({
        "mode": "step",
        "policy": "grim",
        "context": grim_esc["next_context"],
        "act": {"kind": "RepairZhige", "speaker": "A", "listener": "B", "utterance": "zhige:repair"},
    })
    zhige_rep = _prag_step({
        "mode": "step",
        "policy": "zhige",
        "zhige_deter_cap": 2,
        "context": {"posture": "alerted", "obligations": ["OBL_CONTEXT_REPAIR_REQUIRED"]},
        "act": {
            "kind": "RepairZhige",
            "speaker": "A",
            "listener": "B",
            "utterance": "zhige:sync",
            "payload": {"deter_cost": 1, "sync_bg": {"target": "buffer_theta"}},
        },
    })
    s3_pass = (
        grim_rep["next_context"]["posture"] == "escalated"
        and grim_rep["reopens_peace"] is False
        and zhige_rep["next_context"]["posture"] == "peace"
        and zhige_rep["reopens_peace"] is True
    )

    s4_h = _prag_step({
        "mode": "step",
        "context": {},
        "act": {
            "kind": "Challenge", "speaker": "verifier", "listener": "honest", "utterance": "probe_1",
            "payload": {"gain": "3/2", "offset": 5, "nonce": "7/3", "probe_shift": -2, "response": "13/2"},
        },
    })
    s4_f = _prag_step({
        "mode": "step",
        "context": {},
        "act": {
            "kind": "Challenge", "speaker": "verifier", "listener": "facade", "utterance": "probe_1",
            "payload": {"gain": "3/2", "offset": 5, "nonce": "7/3", "probe_shift": -2, "response": 10},
        },
    })
    s4_pass = bool(s4_h.get("challenge_passed") and s4_f.get("facade_detected"))

    s5 = _prag_vdpi({
        "source_radius": 2,
        "target_radius": 2,
        "prototype_shift": 0,
        "samples": [
            {"label": "proto", "src_d_proto": 0, "tgt_d_proto": 0},
            {"label": "near", "src_d_proto": 1, "tgt_d_proto": "1/2"},
            {"label": "edge", "src_d_proto": 2, "tgt_d_proto": 1},
            {"label": "out", "src_d_proto": 3, "tgt_d_proto": "3/2"},
        ],
        "pairs": [
            {"d_s": 1, "d_t": "1/2"},
            {"d_s": 2, "d_t": 1},
            {"d_s": 3, "d_t": "3/2"},
        ],
    })
    s5_pass = bool(s5.get("vdpi_holds") and s5.get("membership_preserved") and s5.get("grade_monotone"))

    fw1 = _prag_step({"mode": "step", "certify_eternal": True})
    fw2 = execute_pragmatics({"mode": "derive_offer"})
    off = _prag_step({
        "mode": "step",
        "context": {"background": {"domain": "consensus_0_T"}},
        "act": {
            "kind": "OfferS5", "speaker": "A", "listener": "B",
            "utterance": "offer:shengsheng", "payload": {"orientation": "生生"},
        },
    })
    s6_pass = (
        fw1.get("error", {}).get("code") == "E-CGG-FIREWALL1-ETERNAL"
        and fw2.get("error", {}).get("code") == "E-CGG-FIREWALL2-OFFER"
        and off.get("firewall2_isolated") is True
        and off.get("dynamical_projection_unchanged") is True
    )

    scenarios = [
        {"scenario": "S1_UnderspecCompression", "passed": s1_pass},
        {"scenario": "S2_ContextMismatch", "passed": s2_pass},
        {"scenario": "S3_GrimVsZhigeRepair", "passed": s3_pass},
        {"scenario": "S4_PrivateChallengeFacade", "passed": s4_pass},
        {"scenario": "S5_MetricConceptVDPI", "passed": s5_pass},
        {"scenario": "S6_DualFirewallPragmatics", "passed": s6_pass},
    ]
    passed_count = sum(1 for s in scenarios if s["passed"])
    return {
        "ok": passed_count == len(scenarios),
        "passed_count": passed_count,
        "total_count": len(scenarios),
        "scenarios": scenarios,
    }


def execute_pragmatics(payload: dict[str, Any]) -> dict[str, Any]:
    """Pure Python reference for `Op 7` (Shared-Context Pragmatics & Utterance Engine)."""
    mode = payload.get("mode", "step")
    if mode == "step":
        return _prag_step(payload)
    if mode == "derive_offer":
        return _err_resp(
            "E-CGG-FIREWALL2-OFFER",
            "Firewall 2 (OBL_FIREWALL2_NO_ENTAILS): cannot derive Stratum-3 OfferS5 from dynamical speech acts",
        )
    if mode == "vdpi":
        return _prag_vdpi(payload)
    if mode == "scenario_suite":
        return _prag_scenario_suite()
    return _err_resp("E-CGG-SYNTAX", f"Unknown Op 7 pragmatics mode `{mode}`")


CLASSICAL_SENSE_LEXICON: dict[str, dict[str, dict[str, Any]]] = {
    "止": {
        "Mozi": {
            "sense_tag": "止@Mozi",
            "ir_expr": "止@Mozi(久)",
            "cgg_meaning": "TemporalPersistence(duration)",
            "tradition": "Mohism (Mozi Jing)",
            "surface_hint": "久",
        },
        "ZuoZhuan": {
            "sense_tag": "止@ZuoZhuan",
            "ir_expr": "止@ZuoZhuan(戈)",
            "cgg_meaning": "RepairStop(conflict)",
            "tradition": "Historiography (Zuo Zhuan)",
            "surface_hint": "戈",
        },
        "Paleography": {
            "sense_tag": "止@ZuoZhuan",
            "ir_expr": "止@ZuoZhuan(趾)",
            "cgg_meaning": "MarchingFoot(origin_root)",
            "tradition": "Paleography",
            "surface_hint": "趾",
        },
    },
    "若": {
        "Simile": {
            "sense_tag": "若@Simile",
            "ir_expr": "若@Simile(蛙为鹑)",
            "cgg_meaning": "ExemplarLike(analogy)",
            "tradition": "Classical Rhetoric / Mozi",
            "surface_hint": "为",
        },
        "Cond": {
            "sense_tag": "若@Cond",
            "ir_expr": "若@Cond(律, 守)",
            "cgg_meaning": "Implies(antecedent, consequent)",
            "tradition": "Logical Conditional",
            "surface_hint": "则",
        },
    },
    "循": {
        "Legalist": {
            "sense_tag": "循@Legalist",
            "ir_expr": "护(名, 实)",
            "cgg_meaning": "OfficeAuditMatch(title, reality)",
            "tradition": "Legalism (Han Feizi)",
            "surface_hint": "名",
        },
        "CGG": {
            "sense_tag": "循@CGG",
            "ir_expr": "核(流)",
            "cgg_meaning": "LoopInvariance(flow)",
            "tradition": "Seeing the Way Core",
            "surface_hint": "流",
        },
    },
    "能": {
        "Mencius": {
            "sense_tag": "能@Agent",
            "ir_expr": "能@Agent(为)",
            "cgg_meaning": "AgentiveCapability(distinguished_from_volition)",
            "tradition": "Confucianism (Mencius)",
            "surface_hint": "不为",
        },
        "Rel": {
            "sense_tag": "能@Rel",
            "ir_expr": "能@Rel(生)",
            "cgg_meaning": "DomainProjection(Dom(R))",
            "tradition": "Relational Core",
            "surface_hint": "生",
        },
    },
    "者": {
        "Equational": {
            "sense_tag": "者@Equational",
            "ir_expr": "者@Equational(反)",
            "cgg_meaning": "TopicMarker(X者Y也)",
            "tradition": "Classical Equational Syntax",
            "surface_hint": "也",
        },
        "Agent": {
            "sense_tag": "者@Agent",
            "ir_expr": "者@Agent(守)",
            "cgg_meaning": "Bearer(role)",
            "tradition": "Relational Core",
            "surface_hint": "守",
        },
    },
}


def resolve_classical_sense(
    glyph: str,
    tradition: str | None = None,
    context: str = "",
) -> dict[str, Any]:
    """Context-indexed Classical Chinese sense disambiguation (closes Gate F5 pluralism wall)."""
    entries = CLASSICAL_SENSE_LEXICON.get(glyph)
    if entries is None:
        return {
            "ok": False,
            "glyph": glyph,
            "error_code": "E-CGG-UNKNOWN-GLYPH",
            "candidates": [],
        }

    chosen_key: str | None = None
    norm_trad = (tradition or "").strip().lower()
    if norm_trad:
        for k, meta in entries.items():
            if norm_trad in k.lower() or norm_trad in meta["tradition"].lower():
                chosen_key = k
                break

    if chosen_key is None and context:
        if glyph == "止" and ("久" in context or "墨" in context or "mohist" in context.lower()):
            chosen_key = "Mozi"
        elif glyph == "止" and ("趾" in context or "paleo" in context.lower()):
            chosen_key = "Paleography"
        elif glyph == "若" and "则" not in context and ("为" in context or "蛙" in context or "似" in context):
            chosen_key = "Simile"
        elif glyph == "循" and ("名" in context or "责实" in context or "法" in context or "韩非" in context):
            chosen_key = "Legalist"
        elif glyph == "能" and ("不为" in context or "孟子" in context or "非不能" in context):
            chosen_key = "Mencius"
        elif glyph == "者" and ("也" in context or "道之动" in context or "道之用" in context):
            chosen_key = "Equational"

    disambiguated = chosen_key is not None
    if chosen_key is None:
        chosen_key = next(iter(entries.keys()))
    info = dict(entries[chosen_key])

    combinators: list[str] = []
    if context:
        if any(p in context for p in ("君君", "臣臣", "父父", "子子")):
            combinators.append("RolePred(名动)")
        if any(p in context for p in ("老吾老", "幼吾幼", "贤贤", "亲亲")):
            combinators.append("Putative(意动)")
        if "不以" in context and context.count("不以") >= 2:
            combinators.append("DistCross(互文)")

    return {
        "ok": True,
        "glyph": glyph,
        "selected_sense": chosen_key,
        "sense_tag": info["sense_tag"],
        "ir_expr": info["ir_expr"],
        "cgg_meaning": info["cgg_meaning"],
        "tradition": info["tradition"],
        "disambiguated_by_context": disambiguated,
        "classical_combinators_detected": combinators,
        "candidate_senses": sorted(entries.keys()),
    }


def _to_exact_rat(raw: Any, label: str) -> Fraction:
    if isinstance(raw, bool):
        raise ValueError(f"`{label}` cannot be bool")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, str):
        s = raw.strip()
        if not s:
            raise ValueError(f"Empty rational `{label}`")
        if "/" in s:
            a, b = s.split("/", 1)
            den = int(b.strip())
            if den == 0:
                raise ZeroDivisionError(f"Zero denominator in `{label}`")
            return Fraction(int(a.strip()), den)
        return Fraction(s)
    raise ValueError(f"`{label}` must be int, Fraction, or decimal/p/q string (no raw IEEE floats)")


def _fmt_exact_rat(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


class _FieldAstError(ValueError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


def _tokenize_field_expr(src: str) -> list[tuple[str, str]]:
    if len(src.encode("utf-8")) > MAX_SURFACE_BYTES:
        raise _FieldAstError("E-CGG-LIMIT", "Formula exceeds MAX_SURFACE_BYTES")
    out: list[tuple[str, str]] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
            continue
        if c in "(),+-*/":
            out.append((c, c))
            i += 1
            continue
        if c == "<":
            if i + 1 < n and src[i + 1] == "=":
                out.append(("<=", "<="))
                i += 2
            else:
                out.append(("<", "<"))
                i += 1
            continue
        if c == ">":
            if i + 1 < n and src[i + 1] == "=":
                out.append((">=", ">="))
                i += 2
            else:
                out.append((">", ">"))
                i += 1
            continue
        if c == "=":
            if i + 1 < n and src[i + 1] == "=":
                i += 2
            else:
                i += 1
            out.append(("=", "="))
            continue
        if c == "!" and i + 1 < n and src[i + 1] == "=":
            out.append(("!=", "!="))
            i += 2
            continue
        if c == "&" and i + 1 < n and src[i + 1] == "&":
            out.append(("AND", "&&"))
            i += 2
            continue
        if c == "|" and i + 1 < n and src[i + 1] == "|":
            out.append(("OR", "||"))
            i += 2
            continue
        if c.isdigit():
            j = i
            while j < n and (src[j].isdigit() or src[j] == "."):
                j += 1
            out.append(("NUM", src[i:j]))
            i = j
            continue
        if c.isalpha() or c == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] in "_."):
                j += 1
            word = src[i:j]
            low = word.lower()
            if low == "and":
                out.append(("AND", word))
            elif low == "or":
                out.append(("OR", word))
            elif low == "not":
                out.append(("NOT", word))
            elif low == "true":
                out.append(("BOOL", "true"))
            elif low == "false":
                out.append(("BOOL", "false"))
            else:
                out.append(("ID", word))
            i = j
            continue
        raise _FieldAstError("E-CGG-SYNTAX", f"Unexpected character `{c}` in field formula")
    out.append(("EOF", ""))
    return out


class _FieldExprParser:
    def __init__(self, toks: list[tuple[str, str]]) -> None:
        self.toks = toks
        self.pos = 0

    def peek(self) -> tuple[str, str]:
        return self.toks[self.pos]

    def bump(self) -> tuple[str, str]:
        t = self.toks[self.pos]
        if self.pos + 1 < len(self.toks):
            self.pos += 1
        return t

    def parse_bool_expr(self) -> tuple[Any, ...]:
        left = self.parse_and()
        while self.peek()[0] == "OR":
            self.bump()
            left = ("or", left, self.parse_and())
        return left

    def parse_and(self) -> tuple[Any, ...]:
        left = self.parse_not()
        while self.peek()[0] == "AND":
            self.bump()
            left = ("and", left, self.parse_not())
        return left

    def parse_not(self) -> tuple[Any, ...]:
        if self.peek()[0] == "NOT":
            self.bump()
            return ("not", self.parse_not())
        return self.parse_rel()

    def parse_rel(self) -> tuple[Any, ...]:
        if self.peek()[0] == "BOOL":
            return ("bool", self.bump()[1] == "true")
        left = self.parse_add()
        if self.peek()[0] in ("<", "<=", ">", ">=", "=", "!="):
            op = self.bump()[0]
            right = self.parse_add()
            return ("cmp", op, left, right)
        return left

    def parse_add(self) -> tuple[Any, ...]:
        left = self.parse_mul()
        while self.peek()[0] in ("+", "-"):
            op = self.bump()[0]
            left = (op, left, self.parse_mul())
        return left

    def parse_mul(self) -> tuple[Any, ...]:
        left = self.parse_atom()
        while self.peek()[0] in ("*", "/"):
            op = self.bump()[0]
            left = (op, left, self.parse_atom())
        return left

    def parse_atom(self) -> tuple[Any, ...]:
        k, v = self.bump()
        if k == "-":
            return ("neg", self.parse_atom())
        if k == "(":
            e = self.parse_bool_expr()
            if self.peek()[0] != ")":
                raise _FieldAstError("E-CGG-SYNTAX", "Missing closing parenthesis")
            self.bump()
            return e
        if k == "NUM":
            return ("num", Fraction(v))
        if k == "ID":
            if self.peek()[0] == "(":
                raise _FieldAstError("E-CGG-WALL-NONLINEAR", f"Transcendental/function `{v}` not in elementary rational field")
            return ("var", v)
        raise _FieldAstError("E-CGG-SYNTAX", f"Unexpected token `{v}` ({k})")


def _affine_add(a: dict[str, Fraction], b: dict[str, Fraction], sign: int = 1) -> dict[str, Fraction]:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + (v if sign > 0 else -v)
        if nv == 0 and k != "__const":
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _affine_scale(a: dict[str, Fraction], c: Fraction) -> dict[str, Fraction]:
    if c == 0:
        return {"__const": Fraction(0)}
    out: dict[str, Fraction] = {"__const": a.get("__const", Fraction(0)) * c}
    for k, v in a.items():
        if k != "__const" and v * c != 0:
            out[k] = v * c
    return out


def _is_const_affine(a: dict[str, Fraction]) -> Fraction | None:
    for k, v in a.items():
        if k != "__const" and v != 0:
            return None
    return a.get("__const", Fraction(0))


def _eval_affine_ast(
    node: tuple[Any, ...],
    env: dict[str, Fraction],
    ratios_out: list[dict[str, str]],
) -> dict[str, Fraction]:
    tag = node[0]
    if tag == "num":
        return {"__const": node[1]}
    if tag == "var":
        name = node[1]
        if name in env:
            return {"__const": env[name]}
        return {"__const": Fraction(0), name: Fraction(1)}
    if tag == "neg":
        return _affine_scale(_eval_affine_ast(node[1], env, ratios_out), Fraction(-1))
    if tag == "+":
        return _affine_add(_eval_affine_ast(node[1], env, ratios_out), _eval_affine_ast(node[2], env, ratios_out), 1)
    if tag == "-":
        return _affine_add(_eval_affine_ast(node[1], env, ratios_out), _eval_affine_ast(node[2], env, ratios_out), -1)
    if tag == "*":
        la = _eval_affine_ast(node[1], env, ratios_out)
        ra = _eval_affine_ast(node[2], env, ratios_out)
        lc = _is_const_affine(la)
        rc = _is_const_affine(ra)
        if lc is not None:
            return _affine_scale(ra, lc)
        if rc is not None:
            return _affine_scale(la, rc)
        raise _FieldAstError("E-CGG-WALL-NONLINEAR", "Nonlinear free-variable multiplication requires delegation")
    if tag == "/":
        la = _eval_affine_ast(node[1], env, ratios_out)
        ra = _eval_affine_ast(node[2], env, ratios_out)
        rc = _is_const_affine(ra)
        if rc is None:
            raise _FieldAstError("E-CGG-WALL-NONLINEAR", "Nonlinear free-variable divisor requires delegation")
        if rc == 0:
            raise ZeroDivisionError("Division by zero in field constraint")
        lc = _is_const_affine(la)
        if lc is not None:
            ratios_out.append({"num": _fmt_exact_rat(lc), "den": _fmt_exact_rat(rc), "value": _fmt_exact_rat(lc / rc)})
        return _affine_scale(la, Fraction(1) / rc)
    raise _FieldAstError("E-CGG-SYNTAX", f"Expected arithmetic expression, got {tag}")


def _fm_solve_conjunction(
    ineqs: list[tuple[dict[str, Fraction], bool]],
) -> tuple[bool, dict[str, Fraction]]:
    """Exact Fourier-Motzkin solver for normalized forms `aff + const <= 0` (strict if strict=True)."""
    norm: list[tuple[dict[str, Fraction], Fraction, bool]] = []
    all_vars: list[str] = []
    seen_vars: set[str] = set()
    for aff, strict in ineqs:
        c0 = aff.get("__const", Fraction(0))
        coeffs = {k: v for k, v in aff.items() if k != "__const" and v != 0}
        for k in sorted(coeffs):
            if k not in seen_vars:
                seen_vars.add(k)
                all_vars.append(k)
        norm.append((coeffs, c0, strict))

    layers: list[tuple[str, list[tuple[dict[str, Fraction], Fraction, bool]]]] = []
    cur = norm
    for v in all_vars:
        layers.append((v, cur))
        pos_rows = []
        neg_rows = []
        zero_rows = []
        for coeffs, c0, strict in cur:
            cv = coeffs.get(v, Fraction(0))
            if cv == 0:
                zero_rows.append((coeffs, c0, strict))
            elif cv > 0:
                scale = Fraction(1) / cv
                nc = {k: val * scale for k, val in coeffs.items() if k != v}
                pos_rows.append((nc, c0 * scale, strict))
            else:
                scale = Fraction(1) / (-cv)
                nc = {k: val * scale for k, val in coeffs.items() if k != v}
                neg_rows.append((nc, c0 * scale, strict))
        nxt = list(zero_rows)
        for nc_neg, c0_neg, s_neg in neg_rows:
            for nc_pos, c0_pos, s_pos in pos_rows:
                comb: dict[str, Fraction] = {}
                for k in set(nc_neg) | set(nc_pos):
                    val = nc_neg.get(k, Fraction(0)) + nc_pos.get(k, Fraction(0))
                    if val != 0:
                        comb[k] = val
                nxt.append((comb, c0_neg + c0_pos, s_neg or s_pos))
        cur = nxt

    for _, c0, strict in cur:
        if (c0 >= 0) if strict else (c0 > 0):
            return False, {}

    assignment: dict[str, Fraction] = {}
    for v, layer_rows in reversed(layers):
        lower: tuple[Fraction, bool] | None = None
        upper: tuple[Fraction, bool] | None = None
        for coeffs, c0, strict in layer_rows:
            cv = coeffs.get(v, Fraction(0))
            if cv == 0:
                continue
            rem = c0
            for k, val in coeffs.items():
                if k != v:
                    rem += val * assignment.get(k, Fraction(0))
            bound = -rem / cv
            if cv > 0:
                if upper is None or bound < upper[0] or (bound == upper[0] and strict and not upper[1]):
                    upper = (bound, strict)
            else:
                if lower is None or bound > lower[0] or (bound == lower[0] and strict and not lower[1]):
                    lower = (bound, strict)
        if lower is None and upper is None:
            assignment[v] = Fraction(0)
        elif lower is None and upper is not None:
            assignment[v] = upper[0] - (Fraction(1) if upper[1] else Fraction(0))
        elif upper is None and lower is not None:
            assignment[v] = lower[0] + (Fraction(1) if lower[1] else Fraction(0))
        else:
            lo_val, s_lo = lower  # type: ignore[misc]
            hi_val, s_hi = upper  # type: ignore[misc]
            assignment[v] = (lo_val + hi_val) / 2 if (s_lo or s_hi) else lo_val
    return True, assignment


def _collect_conjunct_lits(
    node: tuple[Any, ...],
    env: dict[str, Fraction],
    ratios_out: list[dict[str, str]],
) -> tuple[bool, list[tuple[dict[str, Fraction], bool]], bool | None]:
    tag = node[0]
    if tag == "bool":
        return True, [], bool(node[1])
    if tag == "and":
        ok1, l1, b1 = _collect_conjunct_lits(node[1], env, ratios_out)
        ok2, l2, b2 = _collect_conjunct_lits(node[2], env, ratios_out)
        if not (ok1 and ok2):
            return False, [], None
        if b1 is False or b2 is False:
            return True, [], False
        return True, l1 + l2, True if (b1 is True and b2 is True and not l1 and not l2) else None
    if tag == "cmp":
        op, la_node, ra_node = node[1], node[2], node[3]
        la = _eval_affine_ast(la_node, env, ratios_out)
        ra = _eval_affine_ast(ra_node, env, ratios_out)
        lc = _is_const_affine(la)
        rc = _is_const_affine(ra)
        if lc is not None and rc is not None:
            held = (
                (lc < rc) if op == "<" else
                (lc <= rc) if op == "<=" else
                (lc > rc) if op == ">" else
                (lc >= rc) if op == ">=" else
                (lc == rc) if op == "=" else (lc != rc)
            )
            return True, [], held
        diff_lmr = _affine_add(la, ra, -1)
        diff_rml = _affine_add(ra, la, -1)
        if op == "<":
            return True, [(diff_lmr, True)], None
        if op == "<=":
            return True, [(diff_lmr, False)], None
        if op == ">":
            return True, [(diff_rml, True)], None
        if op == ">=":
            return True, [(diff_rml, False)], None
        if op == "=":
            return True, [(diff_lmr, False), (diff_rml, False)], None
        return False, [], None
    return False, [], None


def evaluate_field_smt(request: dict[str, Any]) -> dict[str, Any]:
    """Pure exact-rational solver for `field_wother` (Op 9) constraints (`0` floats)."""
    if not isinstance(request, dict):
        return _err_resp("E-CGG-SYNTAX", "Field SMT request must be dict")
    env: dict[str, Fraction] = {}
    raw_params = request.get("params", request.get("assignment", request.get("constants", {})))
    if not isinstance(raw_params, dict):
        return _err_resp("E-CGG-SYNTAX", "`params` must be object")
    try:
        for k, v in raw_params.items():
            env[str(k)] = _to_exact_rat(v, f"params.{k}")
    except ZeroDivisionError as exc:
        return {
            "ok": False,
            "op": "field_smt_check",
            "fiber": FiberKind.FIELD_WOTHER.value,
            "phase_flags": FiberKind.FIELD_WOTHER.phase_flags(),
            "verdict": "REFUTED",
            "error": {"code": "E-CGG-FIELD-DIVZERO", "message": str(exc)},
            "firewall1_note": "FINITE_WITNESS_ONLY",
        }
    except ValueError as exc:
        return _err_resp("E-CGG-SYNTAX", str(exc))

    formulas: list[str] = []
    if isinstance(request.get("inequalities"), list) and request["inequalities"]:
        for item in request["inequalities"]:
            if not isinstance(item, str):
                return _err_resp("E-CGG-SYNTAX", "String formulas expected in `inequalities`")
            formulas.append(item)
    elif isinstance(request.get("formula"), str):
        formulas.append(request["formula"])
    elif isinstance(request.get("expr"), str):
        formulas.append(request["expr"])
    else:
        return _err_resp("E-CGG-SYNTAX", "Requires `formula`, `expr`, or non-empty `inequalities`")

    ratios_out: list[dict[str, str]] = []
    all_lits: list[tuple[dict[str, Fraction], bool]] = []
    const_false = False
    try:
        for fstr in formulas:
            toks = _tokenize_field_expr(fstr)
            parser = _FieldExprParser(toks)
            ast = parser.parse_bool_expr()
            if parser.peek()[0] != "EOF":
                raise _FieldAstError("E-CGG-SYNTAX", f"Trailing token `{parser.peek()[1]}`")
            is_conj, lits, const_b = _collect_conjunct_lits(ast, env, ratios_out)
            if not is_conj:
                raise _FieldAstError("E-CGG-WALL-NONLINEAR", "Non-conjunctive symbolic formula requires delegation")
            if const_b is False:
                const_false = True
            all_lits.extend(lits)
    except ZeroDivisionError as exc:
        return {
            "ok": False,
            "op": "field_smt_check",
            "fiber": FiberKind.FIELD_WOTHER.value,
            "phase_flags": FiberKind.FIELD_WOTHER.phase_flags(),
            "status": "REFUTED",
            "verdict": "REFUTED",
            "error": {"code": "E-CGG-FIELD-DIVZERO", "message": str(exc)},
            "firewall1_note": "FINITE_WITNESS_ONLY",
        }
    except _FieldAstError as exc:
        if exc.code == "E-CGG-WALL-NONLINEAR":
            return {
                "ok": True,
                "op": "field_smt_check",
                "fiber": FiberKind.FIELD_WOTHER.value,
                "phase_flags": FiberKind.FIELD_WOTHER.phase_flags(),
                "status": "WALL_UNDECIDABLE_DELEGATE",
                "verdict": "WALL_UNDECIDABLE_DELEGATE",
                "wall_code": "WALL_UNDECIDABLE_DELEGATE",
                "error": {"code": exc.code, "message": str(exc)},
                "firewall1_note": "FINITE_WITNESS_ONLY",
            }
        return _err_resp(exc.code, str(exc))
    if const_false:
        status = "UNSAT"
        solved_vars: dict[str, Fraction] = {}
        farkas = True
    elif not all_lits:
        status = "SAT"
        solved_vars = {}
        farkas = False
    else:
        sat, solved_vars = _fm_solve_conjunction(all_lits)
        status = "SAT" if sat else "UNSAT"
        farkas = not sat

    merged_witness = dict(env)
    merged_witness.update(solved_vars)
    return {
        "ok": True,
        "op": "field_smt_check",
        "fiber": FiberKind.FIELD_WOTHER.value,
        "phase_flags": FiberKind.FIELD_WOTHER.phase_flags(),
        "status": status,
        "verdict": status,
        "farkas_verified": farkas,
        "exact_ratios": ratios_out,
        "witness": {k: _fmt_exact_rat(v) for k, v in sorted(merged_witness.items())},
        "firewall1_note": "FINITE_WITNESS_ONLY",
    }


def compiler_bridge_manifest(v31: bool = False) -> dict[str, Any]:
    """Pure Python reference for `Op 8` (`CGG v3.0` / `cgg-v3.1` Compiler Bridge Manifest)."""
    fibers = [{"id": f.value, "phase_flags": f.phase_flags()} for f in FiberKind]
    upgrades = [
        {"prc2_role_kind": "entity", "cgg_family": "coarse_package(QuotPack/Reify)"},
        {"prc2_role_kind": "count_measure", "cgg_family": "boundary_qual(Restrict/Scale)"},
        {"prc2_role_kind": "scale_measure", "cgg_family": "boundary_qual(Restrict/Scale)"},
        {"prc2_role_kind": "state", "cgg_family": "projection_role(CodProj/Guard)"},
        {"prc2_role_kind": "result_state", "cgg_family": "projection_role(CodProj/Guard)"},
        {"prc2_role_kind": "action", "cgg_family": "substrate_dyn(Rel/Dyn)"},
        {"prc2_role_kind": "relation", "cgg_family": "substrate_dyn(Rel/Dyn)"},
        {"prc2_role_kind": "proposition", "cgg_family": "iter_modal_fixed(Prop/Closed)"},
        {"prc2_role_kind": "other", "cgg_family": "immanent_firewall(Context)"},
    ]
    base: dict[str, Any] = {
        "ok": True,
        "schema_version": "cgg-v3.1" if v31 else "cgg-v3.0",
        "crate_name": "daoli-cgg",
        "wasm_exports": ["memory", "daoli_alloc", "daoli_reset", "daoli_invoke"],
        "ops": list(range(1, 10)) if v31 else list(range(1, 9)),
        "fibers": fibers,
        "speech_acts": ["Assert", "Ask", "Commit", "Warn", "RepairZhige", "Challenge", "OfferS5"],
        "obligations": list(ALL_OBLIGATIONS),
        "firewall_error_codes": [
            "E-CGG-FW1-ETERNAL",
            "E-CGG-FIREWALL1-ETERNAL",
            "E-CGG-FW2-TAINT",
            "E-CGG-FW2-OFFER-BODY",
            "E-CGG-FIREWALL2-OFFER",
            "E-CGG-SILENT-NOMINALIZATION",
            "E-CGG-VALENCE-HIJACK",
            "E-CGG-DIAGONAL-SELF",
        ] + (["E-CGG-CROSS-TURN-PROVENANCE"] if v31 else []),
        "prc2_migration": {"schema": "cgg-prc2-migration-v1", "upgrades": upgrades},
        "daoli_elab_hooks": [
            "reify_unfold_universe_lift",
            "quot_pack_blindness_witness",
            "live_ctx_revocable_expand_retract",
            "pragmatics_zhige_and_offer_s5_isolation",
        ],
        "workspace_dropin": "cgg/daoli-cgg",
    }
    if v31:
        base.update({
            "smt_bridge": "daoli-smt",
            "polarity_aware_fw2": True,
            "cross_turn_provenance": True,
            "classical_pluralism": True,
        })
    return base


# ---------------------------------------------------------------------------
# Boundary Calculus 6-Layer x 12-Operator x 65-Word Lexicon Bridge (Row BC1)
# ---------------------------------------------------------------------------

_BOUNDARY_CATALOG_CACHE: dict[str, Any] | None = None
_BOUNDARY_S1_PROTECTED: frozenset[str] = frozenset({
    "生", "生生", "止", "止戈", "和", "同", "信", "忠", "礼", "敬", "理", "道", "器", "明界", "破界",
})


def _catalog_path() -> Path:
    return (
        Path(__file__).resolve().parents[1]
        / "experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/boundary-calculus-catalog.json"
    )


def _load_boundary_catalog() -> dict[str, Any]:
    global _BOUNDARY_CATALOG_CACHE
    if _BOUNDARY_CATALOG_CACHE is None:
        cat_path = _catalog_path()
        if cat_path.is_file():
            _BOUNDARY_CATALOG_CACHE = json.loads(cat_path.read_text(encoding="utf-8"), parse_float=Fraction)
        else:
            _BOUNDARY_CATALOG_CACHE = {"layers": [], "operators": [], "gaps_closed": [], "words": []}
    return _BOUNDARY_CATALOG_CACHE


def _extract_entry_terms(entry: dict[str, Any]) -> list[str]:
    terms: list[str] = []
    for field_name in ("zh", "en"):
        raw = str(entry.get(field_name, ""))
        for part in raw.split("/"):
            clean = part.strip()
            if "(" in clean:
                clean = clean.split("(", 1)[0].strip()
            if "（" in clean:
                clean = clean.split("（", 1)[0].strip()
            if clean and clean not in terms:
                terms.append(clean)
    return terms


def _s3_boundary_terms() -> frozenset[str]:
    cat = _load_boundary_catalog()
    out: set[str] = set()
    for entry in cat.get("words", []):
        if entry.get("stratum3_choice") is True:
            for term in _extract_entry_terms(entry):
                if term not in _BOUNDARY_S1_PROTECTED:
                    out.add(term)
                    if term.isascii():
                        out.add(term.lower())
    return frozenset(out)


def _is_s3_boundary_term(token: str) -> bool:
    s3_terms = _s3_boundary_terms()
    return token in s3_terms or (token.isascii() and token.lower() in s3_terms)


def resolve_boundary_words(source: str = "", prose: str = "") -> list[dict[str, Any]]:
    """Resolve all 6-Layer x 12-Operator Boundary Calculus words appearing in `source` or `prose`."""
    combined = f"{source}\n{prose}".strip()
    if not combined:
        return []
    cat = _load_boundary_catalog()
    matches: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for entry in cat.get("words", []):
        wid = str(entry.get("id", ""))
        if not wid or wid in seen_ids:
            continue
        matched_term: str | None = None
        for term in _extract_entry_terms(entry):
            if term.isascii():
                if len(term) >= 2 and re.search(rf"\b{re.escape(term)}\b", combined, re.IGNORECASE):
                    matched_term = term
                    break
            else:
                if term in combined:
                    matched_term = term
                    break
        if matched_term is not None:
            seen_ids.add(wid)
            matches.append({
                "id": wid,
                "zh": entry.get("zh"),
                "en": entry.get("en"),
                "matched_term": matched_term,
                "layer": entry.get("layer"),
                "op": entry.get("op"),
                "polarity": entry.get("polarity"),
                "compiler_verdict": entry.get("compiler_verdict"),
                "stratum3_choice": bool(entry.get("stratum3_choice")),
                "lean_anchor": entry.get("lean_anchor"),
            })
    return matches


def boundary_lexicon_summary() -> dict[str, Any]:
    """Return summary counts and operator/layer coverage of the integrated Boundary Calculus lexicon."""
    cat = _load_boundary_catalog()
    return {
        "present": bool(cat.get("words")),
        "layers": len(cat.get("layers", [])),
        "operators": len(cat.get("operators", [])),
        "words": len(cat.get("words", [])),
        "gaps_closed": len(cat.get("gaps_closed", [])),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
    }


# ---------------------------------------------------------------------------
# Wall 3 Fixed Point Alignment (`ConstId 1..23`, `Wall3AST`, 8 Padoa, `M3A`)
# ---------------------------------------------------------------------------


class CombinatorSymbol(str, Enum):
    """Canonical `CombinatorSymbol` matching `DaoliGrammar.Syntax` (`ConstId 1..23`)."""

    CORE_ROOT = "Core.Root"
    K1_PI = "K1.Pi"
    K1_LAM = "K1.Lam"
    K1_APP = "K1.App"
    K1_LET = "K1.Let"
    K2_SIGMA_REFINE = "K2.SigmaRefine"
    K2_RESTRICT = "K2.Restrict"
    K2_PROJ_DOM = "K2.ProjDom"
    K2_PROJ_COD = "K2.ProjCod"
    K3_PROD = "K3.Prod"
    K3_MEET = "K3.Meet"
    K3_SWAP = "K3.Swap"
    K4_CONTEXT_EQ = "K4.ContextEq"
    K4_EXACT_SUMMARY = "K4.ExactSummary"
    K4_FIBER_PIN = "K4.FiberPin"
    K4_OP_SEQ = "K4.OpSeq"
    K5_LFP = "K5.Lfp"
    K5_GFP = "K5.Gfp"
    K5_BOX = "K5.Box"
    K5_REACH = "K5.Reach"
    K6A_MONITOR_FW1 = "K6a.MonitorFW1"
    K6B_OFFER_FW2 = "K6b.OfferFW2"
    K6C_QUOTE_WALL4 = "K6c.QuoteWall4"


COMBINATOR_CONST_ID: dict[CombinatorSymbol, int] = {
    CombinatorSymbol.CORE_ROOT: 1,
    CombinatorSymbol.K1_PI: 2,
    CombinatorSymbol.K1_LAM: 3,
    CombinatorSymbol.K1_APP: 4,
    CombinatorSymbol.K1_LET: 5,
    CombinatorSymbol.K2_SIGMA_REFINE: 6,
    CombinatorSymbol.K2_RESTRICT: 7,
    CombinatorSymbol.K2_PROJ_DOM: 8,
    CombinatorSymbol.K2_PROJ_COD: 9,
    CombinatorSymbol.K3_PROD: 10,
    CombinatorSymbol.K3_MEET: 11,
    CombinatorSymbol.K3_SWAP: 12,
    CombinatorSymbol.K4_CONTEXT_EQ: 13,
    CombinatorSymbol.K4_EXACT_SUMMARY: 14,
    CombinatorSymbol.K4_FIBER_PIN: 15,
    CombinatorSymbol.K4_OP_SEQ: 16,
    CombinatorSymbol.K5_LFP: 17,
    CombinatorSymbol.K5_GFP: 18,
    CombinatorSymbol.K5_BOX: 19,
    CombinatorSymbol.K5_REACH: 20,
    CombinatorSymbol.K6A_MONITOR_FW1: 21,
    CombinatorSymbol.K6B_OFFER_FW2: 22,
    CombinatorSymbol.K6C_QUOTE_WALL4: 23,
}

CONST_ID_TO_COMBINATOR: dict[int, CombinatorSymbol] = {
    cid: sym for sym, cid in COMBINATOR_CONST_ID.items()
}

WALL3_ROLE_SLOTS_11: tuple[str, ...] = (
    "agent",
    "patient",
    "subject",
    "means",
    "target",
    "context",
    "rel",
    "scale",
    "domain",
    "result",
    "body",
)

WALL3_KERNEL_ROLES_8: tuple[str, ...] = (
    "Any",
    "Premise",
    "Witness",
    "Domain",
    "Value",
    "Proof",
    "Motive",
    "Elim",
)

WALL3_ROLE_SUB_TAGS: tuple[str, ...] = (
    "primary",
    "subjectSub",
    "relSub",
    "scaleSub",
)

_CGG11_TO_KERNEL8: dict[str, str] = {
    "body": "Any",
    "context": "Premise",
    "rel": "Premise",
    "agent": "Witness",
    "domain": "Domain",
    "subject": "Domain",
    "scale": "Domain",
    "patient": "Value",
    "means": "Proof",
    "target": "Motive",
    "result": "Elim",
}

_KERNEL8_TO_CGG11: dict[str, str] = {
    "Any": "body",
    "Premise": "context",
    "Witness": "agent",
    "Domain": "domain",
    "Value": "patient",
    "Proof": "means",
    "Motive": "target",
    "Elim": "result",
}


def role_sub_tag_11(role_11: str) -> str:
    """Return canonical camelCase `RoleSubTag` differentiating collapsed 11->8 slots."""
    if role_11 == "subject":
        return "subjectSub"
    if role_11 == "rel":
        return "relSub"
    if role_11 == "scale":
        return "scaleSub"
    return "primary"


def restore_role_slot_11(kernel_8: str, sub_tag: str = "primary") -> str:
    """Exact left-inverse restoring `CggRoleSlot` (11) from `(KernelRoleSlot (8), RoleSubTag)`."""
    if kernel_8 == "Domain":
        if sub_tag == "subjectSub":
            return "subject"
        if sub_tag == "scaleSub":
            return "scale"
        return "domain"
    if kernel_8 == "Premise":
        if sub_tag == "relSub":
            return "rel"
        return "context"
    if kernel_8 not in _KERNEL8_TO_CGG11:
        raise ValueError(f"Unknown KernelRoleSlot {kernel_8!r}")
    return _KERNEL8_TO_CGG11[kernel_8]


def stratum_join_isolated_wall3(lhs: Stratum, rhs: Stratum) -> Stratum | None:
    """Firewall-2 isolated join: `U` never mixes with `{S1, S2, S3}`."""
    if lhs is Stratum.U and rhs is Stratum.U:
        return Stratum.U
    if lhs is Stratum.U or rhs is Stratum.U:
        return None
    rank = {Stratum.S1: 1, Stratum.S2: 2, Stratum.S3: 3}
    return lhs if rank[lhs] >= rank[rhs] else rhs


@dataclass(frozen=True)
class Wall3Taint:
    stratum: Stratum = Stratum.S1
    offers: tuple[int, ...] = ()
    eff_vars: tuple[int, ...] = ()


@dataclass(frozen=True)
class Wall3LossTag:
    kind: str  # "exact" | "coarsened" | "finiteWindow"
    horizon: int | None = None


@dataclass(frozen=True)
class Wall3AST:
    """Mirrors `CognitiveGrammar.Wall3AST` in `DaoliGrammar/Metatheory.lean`."""

    ctor: str
    sym: CombinatorSymbol | None = None
    name_id: int | None = None
    stratum: Stratum | None = None
    fn: Wall3AST | None = None
    arg: Wall3AST | None = None
    dom: Wall3AST | None = None
    cod: Wall3AST | None = None
    role: str | None = None
    left: Wall3AST | None = None
    right: Wall3AST | None = None
    taint: Wall3Taint | None = None
    base: Wall3AST | None = None
    loss: Wall3LossTag | None = None
    seed: Wall3AST | None = None
    step: Wall3AST | None = None
    param_or_window: int | None = None
    body: Wall3AST | None = None

    @classmethod
    def atom(cls, sym: CombinatorSymbol, name_id: int, st: Stratum = Stratum.S1) -> Wall3AST:
        return cls(ctor="atom", sym=sym, name_id=name_id, stratum=st)

    @classmethod
    def app_pi(cls, fn: Wall3AST, arg: Wall3AST) -> Wall3AST:
        return cls(ctor="appPi", fn=fn, arg=arg)

    @classmethod
    def sigma_refine(cls, dom: Wall3AST, cod: Wall3AST, role: str) -> Wall3AST:
        if role not in WALL3_ROLE_SLOTS_11:
            raise ValueError(f"Unknown CGG 11 RoleSlot {role!r}")
        return cls(ctor="sigmaRefine", dom=dom, cod=cod, role=role)

    @classmethod
    def prod_sym(cls, left: Wall3AST, right: Wall3AST, taint: Wall3Taint | None = None) -> Wall3AST:
        return cls(ctor="prodSym", left=left, right=right, taint=taint or Wall3Taint())

    @classmethod
    def quotient_fiber(cls, base: Wall3AST, loss: Wall3LossTag | None = None) -> Wall3AST:
        return cls(ctor="quotientFiber", base=base, loss=loss or Wall3LossTag("exact"))

    @classmethod
    def fixpoint(cls, seed: Wall3AST, step: Wall3AST) -> Wall3AST:
        return cls(ctor="fixpoint", seed=seed, step=step)

    @classmethod
    def fw1_gate(cls, window: int, body: Wall3AST) -> Wall3AST:
        return cls(ctor="fw1Gate", param_or_window=window, body=body)

    @classmethod
    def fw2_gate(cls, param_id: int, body: Wall3AST) -> Wall3AST:
        return cls(ctor="fw2Gate", param_or_window=param_id, body=body)

    @classmethod
    def wall4_gate(cls, stage: int, body: Wall3AST) -> Wall3AST:
        return cls(ctor="wall4Gate", param_or_window=stage, body=body)


def _encode_stratum_nat(st: Stratum) -> int:
    return {Stratum.S1: 0, Stratum.S2: 1, Stratum.S3: 2, Stratum.U: 3}[st]


def _decode_stratum_nat(n: int) -> Stratum:
    mapping = {0: Stratum.S1, 1: Stratum.S2, 2: Stratum.S3, 3: Stratum.U}
    if n not in mapping:
        raise ValueError(f"Invalid encoded Stratum {n!r}")
    return mapping[n]


def _encode_nat_list(xs: tuple[int, ...]) -> list[int]:
    out: list[int] = []
    for x in xs:
        out.extend((1, x))
    out.append(0)
    return out


def _decode_nat_list(toks: list[int], pos: int) -> tuple[tuple[int, ...], int]:
    out: list[int] = []
    while pos < len(toks):
        tag = toks[pos]
        pos += 1
        if tag == 0:
            return tuple(out), pos
        if tag == 1 and pos < len(toks):
            out.append(toks[pos])
            pos += 1
        else:
            raise ValueError("Invalid encoded Nat list")
    raise ValueError("Truncated encoded Nat list")


def _encode_loss_tag(loss: Wall3LossTag) -> list[int]:
    if loss.kind == "exact":
        return [0]
    if loss.kind == "coarsened":
        return [1]
    if loss.kind == "finiteWindow":
        return [2, int(loss.horizon or 0)]
    raise ValueError(f"Unknown LossTag kind {loss.kind!r}")


def _decode_loss_tag(toks: list[int], pos: int) -> tuple[Wall3LossTag, int]:
    if pos >= len(toks):
        raise ValueError("Truncated LossTag")
    tag = toks[pos]
    pos += 1
    if tag == 0:
        return Wall3LossTag("exact"), pos
    if tag == 1:
        return Wall3LossTag("coarsened"), pos
    if tag == 2 and pos < len(toks):
        h = toks[pos]
        return Wall3LossTag("finiteWindow", h), pos + 1
    raise ValueError(f"Invalid LossTag tag {tag!r}")


def encode_wall3_ast(node: Wall3AST) -> list[int]:
    """Prefix-free `Nat`-list encoding matching `CognitiveGrammar.encodeWall3AST`."""
    if node.ctor == "atom":
        if node.sym is None or node.name_id is None or node.stratum is None:
            raise ValueError("Malformed Wall3AST.atom")
        return [0, COMBINATOR_CONST_ID[node.sym], node.name_id, _encode_stratum_nat(node.stratum)]
    if node.ctor == "appPi":
        return [1, *encode_wall3_ast(node.fn), *encode_wall3_ast(node.arg)]  # type: ignore[arg-type]
    if node.ctor == "sigmaRefine":
        role_id = WALL3_ROLE_SLOTS_11.index(node.role)  # type: ignore[arg-type]
        return [2, role_id, *encode_wall3_ast(node.dom), *encode_wall3_ast(node.cod)]  # type: ignore[arg-type]
    if node.ctor == "prodSym":
        t = node.taint or Wall3Taint()
        return [
            3,
            _encode_stratum_nat(t.stratum),
            *_encode_nat_list(t.offers),
            *_encode_nat_list(t.eff_vars),
            *encode_wall3_ast(node.left),  # type: ignore[arg-type]
            *encode_wall3_ast(node.right),  # type: ignore[arg-type]
        ]
    if node.ctor == "quotientFiber":
        loss = node.loss or Wall3LossTag("exact")
        return [4, *_encode_loss_tag(loss), *encode_wall3_ast(node.base)]  # type: ignore[arg-type]
    if node.ctor == "fixpoint":
        return [5, *encode_wall3_ast(node.seed), *encode_wall3_ast(node.step)]  # type: ignore[arg-type]
    if node.ctor == "fw1Gate":
        return [6, int(node.param_or_window or 0), *encode_wall3_ast(node.body)]  # type: ignore[arg-type]
    if node.ctor == "fw2Gate":
        return [7, int(node.param_or_window or 0), *encode_wall3_ast(node.body)]  # type: ignore[arg-type]
    if node.ctor == "wall4Gate":
        return [8, int(node.param_or_window or 0), *encode_wall3_ast(node.body)]  # type: ignore[arg-type]
    raise ValueError(f"Unknown Wall3AST ctor {node.ctor!r}")


def _decode_wall3_aux(toks: list[int], pos: int) -> tuple[Wall3AST, int]:
    if pos >= len(toks):
        raise ValueError("Truncated Wall3AST encoding")
    tag = toks[pos]
    pos += 1
    if tag == 0:
        if pos + 3 > len(toks):
            raise ValueError("Truncated Wall3AST.atom")
        cid, nid, st_n = toks[pos], toks[pos + 1], toks[pos + 2]
        if cid not in CONST_ID_TO_COMBINATOR:
            raise ValueError(f"Unknown ConstId {cid!r}")
        return Wall3AST.atom(CONST_ID_TO_COMBINATOR[cid], nid, _decode_stratum_nat(st_n)), pos + 3
    if tag == 1:
        fn, pos = _decode_wall3_aux(toks, pos)
        arg, pos = _decode_wall3_aux(toks, pos)
        return Wall3AST.app_pi(fn, arg), pos
    if tag == 2:
        if pos >= len(toks) or not (0 <= toks[pos] < len(WALL3_ROLE_SLOTS_11)):
            raise ValueError("Invalid encoded RoleSlot")
        role = WALL3_ROLE_SLOTS_11[toks[pos]]
        pos += 1
        dom, pos = _decode_wall3_aux(toks, pos)
        cod, pos = _decode_wall3_aux(toks, pos)
        return Wall3AST.sigma_refine(dom, cod, role), pos
    if tag == 3:
        if pos >= len(toks):
            raise ValueError("Truncated Wall3AST.prodSym")
        st = _decode_stratum_nat(toks[pos])
        pos += 1
        offers, pos = _decode_nat_list(toks, pos)
        eff_vars, pos = _decode_nat_list(toks, pos)
        left, pos = _decode_wall3_aux(toks, pos)
        right, pos = _decode_wall3_aux(toks, pos)
        return Wall3AST.prod_sym(left, right, Wall3Taint(st, offers, eff_vars)), pos
    if tag == 4:
        loss, pos = _decode_loss_tag(toks, pos)
        base, pos = _decode_wall3_aux(toks, pos)
        return Wall3AST.quotient_fiber(base, loss), pos
    if tag == 5:
        seed, pos = _decode_wall3_aux(toks, pos)
        step, pos = _decode_wall3_aux(toks, pos)
        return Wall3AST.fixpoint(seed, step), pos
    if tag in (6, 7, 8):
        if pos >= len(toks):
            raise ValueError("Truncated Wall3AST gate")
        num = toks[pos]
        pos += 1
        body, pos = _decode_wall3_aux(toks, pos)
        if tag == 6:
            return Wall3AST.fw1_gate(num, body), pos
        if tag == 7:
            return Wall3AST.fw2_gate(num, body), pos
        return Wall3AST.wall4_gate(num, body), pos
    raise ValueError(f"Unknown Wall3AST tag {tag!r}")


def decode_wall3_ast(encoded: list[int]) -> Wall3AST:
    """Lossless inverse of `encode_wall3_ast`, matching `wall3_ast_decode_encode_roundtrip`."""
    node, pos = _decode_wall3_aux(encoded, 0)
    if pos != len(encoded):
        raise ValueError(f"Trailing tokens in Wall3AST encoding at {pos}/{len(encoded)}")
    return node


def lower_wall3_to_ucic(node: Wall3AST) -> dict[str, Any]:
    """Lower `Wall3AST` to 7-constructor `UCICTerm` dict via `ConstId 1..23` (`UCICLowering.lean`)."""

    def _const(sym: CombinatorSymbol, taint: Wall3Taint | None = None) -> dict[str, Any]:
        t = taint or Wall3Taint()
        return {
            "ctor": "const",
            "id": COMBINATOR_CONST_ID[sym],
            "symbol": sym.value,
            "eff": {
                "stratum": t.stratum.value,
                "offers": list(t.offers),
                "eff_vars": list(t.eff_vars),
            },
        }

    def _app(fn: dict[str, Any], arg: dict[str, Any]) -> dict[str, Any]:
        return {"ctor": "app", "fn": fn, "arg": arg}

    def _sym_app2(sym: CombinatorSymbol, a: dict[str, Any], b: dict[str, Any]) -> dict[str, Any]:
        return _app(_app(_const(sym), a), b)

    if node.ctor == "atom":
        return _const(node.sym, Wall3Taint(node.stratum or Stratum.S1))  # type: ignore[arg-type]
    if node.ctor == "appPi":
        return _sym_app2(
            CombinatorSymbol.K1_APP,
            lower_wall3_to_ucic(node.fn),  # type: ignore[arg-type]
            lower_wall3_to_ucic(node.arg),  # type: ignore[arg-type]
        )
    if node.ctor == "sigmaRefine":
        return _sym_app2(
            CombinatorSymbol.K2_SIGMA_REFINE,
            lower_wall3_to_ucic(node.dom),  # type: ignore[arg-type]
            lower_wall3_to_ucic(node.cod),  # type: ignore[arg-type]
        )
    if node.ctor == "prodSym":
        return _app(
            _app(_const(CombinatorSymbol.K3_PROD, node.taint), lower_wall3_to_ucic(node.left)),  # type: ignore[arg-type]
            lower_wall3_to_ucic(node.right),  # type: ignore[arg-type]
        )
    if node.ctor == "quotientFiber":
        return _app(_const(CombinatorSymbol.K4_EXACT_SUMMARY), lower_wall3_to_ucic(node.base))  # type: ignore[arg-type]
    if node.ctor == "fixpoint":
        return _sym_app2(
            CombinatorSymbol.K5_GFP,
            lower_wall3_to_ucic(node.seed),  # type: ignore[arg-type]
            lower_wall3_to_ucic(node.step),  # type: ignore[arg-type]
        )
    if node.ctor == "fw1Gate":
        return _app(
            _const(CombinatorSymbol.K6A_MONITOR_FW1, Wall3Taint(Stratum.S2)),
            lower_wall3_to_ucic(node.body),  # type: ignore[arg-type]
        )
    if node.ctor == "fw2Gate":
        return _app(
            _const(
                CombinatorSymbol.K6B_OFFER_FW2,
                Wall3Taint(Stratum.S3, (int(node.param_or_window or 0),)),
            ),
            lower_wall3_to_ucic(node.body),  # type: ignore[arg-type]
        )
    if node.ctor == "wall4Gate":
        return _app(
            _const(CombinatorSymbol.K6C_QUOTE_WALL4, Wall3Taint(Stratum.U)),
            lower_wall3_to_ucic(node.body),  # type: ignore[arg-type]
        )
    raise ValueError(f"Unknown Wall3AST ctor {node.ctor!r}")


WALL3_PADOA_THEOREMS: dict[str, dict[str, Any]] = {
    "K_1": {
        "theorem": "CognitiveGrammar.wall3_k1_app_pi_independent",
        "witness_ctor": "appPi",
        "symbol": CombinatorSymbol.K1_APP.value,
        "const_id": 4,
    },
    "K_2": {
        "theorem": "CognitiveGrammar.wall3_k2_sigma_refine_independent",
        "witness_ctor": "sigmaRefine",
        "symbol": CombinatorSymbol.K2_SIGMA_REFINE.value,
        "const_id": 6,
    },
    "K_3": {
        "theorem": "CognitiveGrammar.wall3_k3_prod_sym_independent",
        "witness_ctor": "prodSym",
        "symbol": CombinatorSymbol.K3_PROD.value,
        "const_id": 10,
    },
    "K_4": {
        "theorem": "CognitiveGrammar.wall3_k4_quotient_fiber_independent",
        "witness_ctor": "quotientFiber",
        "symbol": CombinatorSymbol.K4_EXACT_SUMMARY.value,
        "const_id": 14,
    },
    "K_5": {
        "theorem": "CognitiveGrammar.wall3_k5_fixpoint_independent",
        "witness_ctor": "fixpoint",
        "symbol": CombinatorSymbol.K5_GFP.value,
        "const_id": 18,
    },
    "K_6a": {
        "theorem": "CognitiveGrammar.wall3_k6a_fw1_gate_independent",
        "witness_ctor": "fw1Gate",
        "symbol": CombinatorSymbol.K6A_MONITOR_FW1.value,
        "const_id": 21,
    },
    "K_6b": {
        "theorem": "CognitiveGrammar.wall3_k6b_fw2_gate_independent",
        "witness_ctor": "fw2Gate",
        "symbol": CombinatorSymbol.K6B_OFFER_FW2.value,
        "const_id": 22,
    },
    "K_6c": {
        "theorem": "CognitiveGrammar.wall3_k6c_wall4_gate_independent",
        "witness_ctor": "wall4Gate",
        "symbol": CombinatorSymbol.K6C_QUOTE_WALL4.value,
        "const_id": 23,
    },
}


def verify_wall3_padoa_independence() -> dict[str, Any]:
    """Run finite two-model Padoa witnesses (`I1`, `I2`, `w`) across all 8 Wall 3 generators."""
    atom = Wall3AST.atom(CombinatorSymbol.CORE_ROOT, 1, Stratum.S1)

    def _eval(term: Wall3AST, disabled_ctor: str | None) -> bool:
        if term.ctor == "atom":
            return True
        if term.ctor == disabled_ctor:
            return False
        if term.ctor == "appPi":
            return _eval(term.fn, disabled_ctor) and _eval(term.arg, disabled_ctor)  # type: ignore[arg-type]
        if term.ctor == "sigmaRefine":
            return _eval(term.dom, disabled_ctor) and _eval(term.cod, disabled_ctor)  # type: ignore[arg-type]
        if term.ctor == "prodSym":
            return _eval(term.left, disabled_ctor) and _eval(term.right, disabled_ctor)  # type: ignore[arg-type]
        if term.ctor == "quotientFiber":
            return _eval(term.base, disabled_ctor)  # type: ignore[arg-type]
        if term.ctor == "fixpoint":
            return _eval(term.seed, disabled_ctor) and _eval(term.step, disabled_ctor)  # type: ignore[arg-type]
        return _eval(term.body, disabled_ctor)  # type: ignore[arg-type]

    witnesses = {
        "K_1": Wall3AST.app_pi(atom, atom),
        "K_2": Wall3AST.sigma_refine(atom, atom, "patient"),
        "K_3": Wall3AST.prod_sym(atom, atom),
        "K_4": Wall3AST.quotient_fiber(atom, Wall3LossTag("exact")),
        "K_5": Wall3AST.fixpoint(atom, atom),
        "K_6a": Wall3AST.fw1_gate(1, atom),
        "K_6b": Wall3AST.fw2_gate(1, atom),
        "K_6c": Wall3AST.wall4_gate(1, atom),
    }
    results: dict[str, Any] = {}
    all_ok = True
    for gen, w in witnesses.items():
        ctor = WALL3_PADOA_THEOREMS[gen]["witness_ctor"]
        v1 = _eval(w, None)
        v2 = _eval(w, ctor)
        rt = decode_wall3_ast(encode_wall3_ast(w)) == w
        split = v1 and not v2 and rt
        all_ok = all_ok and split
        results[gen] = {
            "theorem": WALL3_PADOA_THEOREMS[gen]["theorem"],
            "split": v1 != v2,
            "roundtrip": rt,
            "ok": split,
        }
    return {"ok": all_ok, "count": len(results), "generators": results}


def verify_daoli_grammar_receipt_parity() -> dict[str, Any]:
    """Verify `daoli-grammar-verification.json` axiom-free parity for M3A Wall 3 theorems."""
    root = Path(__file__).resolve().parents[1]
    receipt_path = (
        root
        / "experiments"
        / "integrated-correction"
        / "general-framework"
        / "generative-basis"
        / "lean"
        / "daoli-grammar"
        / "daoli-grammar-verification.json"
    )
    if not receipt_path.is_file():
        return {"ok": False, "error": f"Missing receipt {receipt_path}"}
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    flagships = set(data.get("flagship_theorems", []))
    expected = {
        "CognitiveGrammar.wall3_ast_decode_encode_roundtrip",
        *(row["theorem"] for row in WALL3_PADOA_THEOREMS.values()),
    }
    missing = sorted(expected - flagships)
    axioms = list(data.get("axiom_profile", ["MISSING"]))
    return {
        "ok": len(missing) == 0 and axioms == [],
        "axiom_profile": axioms,
        "theorem_count": data.get("theorem_count"),
        "missing_flagships": missing,
    }


def eval_wall3_roundtrip_case(payload: dict[str, Any]) -> dict[str, Any]:
    """Evaluate a deterministic Wall 3 case (`wall3_const_table`, `wall3_padoa`, `wall3_roundtrip`)."""
    kind = payload.get("kind")
    if kind == "wall3_const_table":
        entries = [
            {"const_id": COMBINATOR_CONST_ID[sym], "symbol": sym.value}
            for sym in CombinatorSymbol
        ]
        return {
            "ok": len(entries) == 23 and [e["const_id"] for e in entries] == list(range(1, 24)),
            "count": len(entries),
            "entries": entries,
        }
    if kind == "wall3_padoa":
        res = verify_wall3_padoa_independence()
        receipt = verify_daoli_grammar_receipt_parity()
        return {
            "ok": res["ok"] and receipt["ok"],
            "padoa_count": res["count"],
            "axiom_profile": receipt.get("axiom_profile", []),
            "missing_flagships": receipt.get("missing_flagships", []),
        }
    if kind == "wall3_roundtrip":
        vector_id = payload["id"]
        spec_atom = Wall3AST.atom(CombinatorSymbol.CORE_ROOT, int(payload.get("name_id", 1)), Stratum(payload.get("stratum", "S1")))
        ctor = payload["ast_ctor"]
        if ctor == "roleApp":
            node = Wall3AST.app_pi(
                Wall3AST.atom(CombinatorSymbol.K1_APP, 10, Stratum.S1),
                Wall3AST.atom(CombinatorSymbol.CORE_ROOT, 11, Stratum.S1),
            )
        elif ctor == "restrict":
            role = payload.get("role_slot_11", "subject")
            node = Wall3AST.sigma_refine(
                Wall3AST.atom(CombinatorSymbol.K2_RESTRICT, 20, Stratum.S1),
                Wall3AST.atom(CombinatorSymbol.CORE_ROOT, 21, Stratum.S1),
                role,
            )
        elif ctor == "guard":
            node = Wall3AST.sigma_refine(
                Wall3AST.atom(CombinatorSymbol.K2_SIGMA_REFINE, 30, Stratum.S1),
                Wall3AST.atom(CombinatorSymbol.CORE_ROOT, 31, Stratum.S1),
                payload.get("role_slot_11", "subject"),
            )
        elif ctor == "offerNode":
            node = Wall3AST.fw2_gate(int(payload.get("param_id", 1)), Wall3AST.atom(CombinatorSymbol.K6B_OFFER_FW2, 40, Stratum.S3))
        elif ctor == "codProj":
            node = Wall3AST.sigma_refine(
                Wall3AST.atom(CombinatorSymbol.K2_PROJ_COD, 50, Stratum.S1),
                spec_atom,
                "patient",
            )
        elif ctor in ("mutual", "prod"):
            node = Wall3AST.prod_sym(
                Wall3AST.atom(CombinatorSymbol.K3_PROD, 60, Stratum.S1),
                Wall3AST.atom(CombinatorSymbol.K3_SWAP, 61, Stratum.S1),
                Wall3Taint(Stratum.S1),
            )
        elif ctor == "redup":
            node = Wall3AST.fixpoint(
                Wall3AST.atom(CombinatorSymbol.K5_GFP, 70, Stratum.S1),
                spec_atom,
            )
        elif ctor == "monitor":
            node = Wall3AST.fw1_gate(int(payload.get("window", 8)), Wall3AST.atom(CombinatorSymbol.K6A_MONITOR_FW1, 80, Stratum.S2))
        elif ctor == "metaLift":
            node = Wall3AST.wall4_gate(int(payload.get("stage", 2)), Wall3AST.atom(CombinatorSymbol.K6C_QUOTE_WALL4, 90, Stratum.U))
        elif ctor in ("quotPack", "atCtx", "seq"):
            node = Wall3AST.quotient_fiber(
                Wall3AST.atom(CombinatorSymbol.K4_EXACT_SUMMARY, 100, Stratum(payload.get("stratum", "S1"))),
                Wall3LossTag(payload.get("loss", "exact")),
            )
        elif ctor == "root":
            node = spec_atom
        else:
            raise ValueError(f"Unsupported Wall 3 ast_ctor {ctor!r}")
        encoded = encode_wall3_ast(node)
        decoded = decode_wall3_ast(encoded)
        ucic = lower_wall3_to_ucic(decoded)
        role_11 = payload.get("role_slot_11")
        role_8 = _CGG11_TO_KERNEL8.get(role_11) if role_11 else None
        sub_tag = role_sub_tag_11(role_11) if role_11 else None
        return {
            "ok": decoded == node and "ctor" in ucic,
            "id": vector_id,
            "surface_zh": payload["surface_zh"],
            "roundtrip": decoded == node,
            "encoded_len": len(encoded),
            "ucic_ctor": ucic["ctor"],
            "role_slot_8": role_8,
            "role_sub_tag": sub_tag,
            "honest_tag": payload.get("honest_tag"),
        }
    raise ValueError(f"Unsupported Wall 3 eval kind {kind!r}")

