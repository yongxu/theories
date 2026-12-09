"""Canonical Single-Source-of-Truth Lexicon for Seeing the Way (见道).

Thin loader over ``spec/daoli_lexicon.json`` and ``spec/kernel_packages.json``.
Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals).

Serves as the authoritative lexical, relational-unfolding, role-contraction,
Wall 3 combinator, dual-firewall split, and school-normalization spine shared
across:
  - ``daoli.zh_grammar`` (lossless surface compatibility, 23 -> 11 -> 8 roles)
  - ``daoli.semantic_compiler.lexicon``
  - ``daoli.semantic_compiler.bridge_zh_grammar``
  - ``daoli.semantic_compiler.bridge_cgg`` / ``daoli-cgg`` (ConstId 1..23 -> Band 1 128..150)
  - ``daoli.lsp`` / ``daoli.semantic_compiler.cli`` / VS Code extension
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum
import json
from pathlib import Path
from typing import Any

class TimeAtom(str, Enum):
    """Four classical temporal support atoms (`道`, `已`, `今`, `未`)."""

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
    """Bitmask lattice over `TimeAtom` capturing `V4` temporal difference subgroups."""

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

_REPO_ROOT: Path = Path(__file__).resolve().parent.parent
_LEXICON_SPEC_PATH: Path = _REPO_ROOT / "spec" / "daoli_lexicon.json"
_PACKAGES_SPEC_PATH: Path = _REPO_ROOT / "spec" / "kernel_packages.json"


def _reject_float(token: str) -> Any:
    raise ValueError(f"Floating-point literal forbidden in lexicon spec: {token!r}")


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite constant forbidden in lexicon spec: {token!r}")


def _load_json(path: Path) -> dict[str, Any]:
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_nonfinite,
    )


_LEX_SPEC: dict[str, Any] = _load_json(_LEXICON_SPEC_PATH)
_PKG_SPEC: dict[str, Any] = _load_json(_PACKAGES_SPEC_PATH)


# ---------------------------------------------------------------------------
# 1. Eight Relational Unfolding Modes & Positional Specializations
# ---------------------------------------------------------------------------


class UnfoldingMode(str, Enum):
    """Eight relational unfolding modes grounding glyphs in causal unfolding."""

    COUPLING_BEARING = "coupling_bearing"
    HALTING_CLOSING = "halting_closing"
    OPENING_PASSTHROUGH = "opening_passthrough"
    SPLITTING_MERGING = "splitting_merging"
    FEEDBACK_FIXPOINT = "feedback_fixpoint"
    PROJECTING_NAMING = "projecting_naming"
    TURNING_REVERSING = "turning_reversing"
    SUSTAINING_DISSIPATING = "sustaining_dissipating"


class PositionalShiftMode(str, Enum):
    """Classical positional unfolding specializations over a base lexical entry."""

    NONE = "none"
    MING_DONG = "ming_dong"
    YI_DONG = "yi_dong"
    SHI_DONG = "shi_dong"


@dataclass(frozen=True, slots=True)
class UnfoldingModeSpec:
    """Metadata binding an ``UnfoldingMode`` to exemplars, semantics, and Wall 3."""

    mode: UnfoldingMode
    zh_label: str
    exemplars: tuple[str, ...]
    unfolding_semantics: str
    combinator_symbols: tuple[str, ...]
    const_ids: tuple[int, ...]


UNFOLDING_MODE_SPECS: dict[UnfoldingMode, UnfoldingModeSpec] = {
    UnfoldingMode(row["id"]): UnfoldingModeSpec(
        mode=UnfoldingMode(row["id"]),
        zh_label=str(row["zh_label"]),
        exemplars=tuple(str(x) for x in row["exemplars"]),
        unfolding_semantics=str(row["unfolding_semantics"]),
        combinator_symbols=tuple(str(x) for x in row["combinator_symbols"]),
        const_ids=tuple(int(x) for x in row["const_ids"]),
    )
    for row in _LEX_SPEC["unfolding_modes"]
}


@dataclass(frozen=True, slots=True)
class PositionalShiftSpec:
    """Specification of how a base entry specializes in a syntactic position."""

    mode: PositionalShiftMode
    zh_name: str
    role_transform: str
    coupling_effect: str
    description: str


POSITIONAL_SHIFT_SPECS: dict[PositionalShiftMode, PositionalShiftSpec] = {
    PositionalShiftMode(row["id"]): PositionalShiftSpec(
        mode=PositionalShiftMode(row["id"]),
        zh_name=str(row["zh_name"]),
        role_transform=str(row["role_transform"]),
        coupling_effect=str(row["coupling_effect"]),
        description=str(row["description"]),
    )
    for row in _LEX_SPEC["positional_shift_modes"]
}


# ---------------------------------------------------------------------------
# 2. Surface-Compatibility Role Enums, Strata & Contraction Tables (23->11->8)
# ---------------------------------------------------------------------------


def _str_enum(name: str, members: list[list[str]]) -> Any:
    return Enum(name, {m_name: m_val for m_name, m_val in members}, type=str, module=__name__)


_ENUMS = _LEX_SPEC["enums"]

RoleKind = _str_enum("RoleKind", _ENUMS["RoleKind"])
RoleSlot = _str_enum("RoleSlot", _ENUMS["RoleSlot"])
ConstructionKind = _str_enum("ConstructionKind", _ENUMS["ConstructionKind"])
ParticleKind = _str_enum("ParticleKind", _ENUMS["ParticleKind"])
Totality = _str_enum("Totality", _ENUMS["Totality"])
Wall3Generator = _str_enum("Wall3Generator", _ENUMS["Wall3Generator"])
CggRoleSlot = _str_enum("CggRoleSlot", _ENUMS["CggRoleSlot"])
KernelRoleSlot = _str_enum("KernelRoleSlot", _ENUMS["KernelRoleSlot"])
RoleSubTag = _str_enum("RoleSubTag", _ENUMS["RoleSubTag"])
KernelStratum = _str_enum("KernelStratum", _ENUMS["KernelStratum"])


_KERNEL_STRATUM_RANK: dict[Any, int] = {
    KernelStratum.S1: 1,
    KernelStratum.S2: 2,
    KernelStratum.S3: 3,
}


def stratum_le(a: Any, b: Any) -> bool:
    """Partial stratum order: S1 <= S2 <= S3 and U <= U, with U strictly isolated."""
    sa = a if isinstance(a, KernelStratum) else KernelStratum(a)
    sb = b if isinstance(b, KernelStratum) else KernelStratum(b)
    if sa is KernelStratum.U or sb is KernelStratum.U:
        return sa is sb
    return _KERNEL_STRATUM_RANK[sa] <= _KERNEL_STRATUM_RANK[sb]


def stratum_join_isolated(a: Any, b: Any) -> Any:
    """Join-semilattice on {S1, S2, S3}; joining U with any non-U returns None."""
    sa = a if isinstance(a, KernelStratum) else KernelStratum(a)
    sb = b if isinstance(b, KernelStratum) else KernelStratum(b)
    if sa is KernelStratum.U and sb is KernelStratum.U:
        return KernelStratum.U
    if sa is KernelStratum.U or sb is KernelStratum.U:
        return None
    return sa if _KERNEL_STRATUM_RANK[sa] >= _KERNEL_STRATUM_RANK[sb] else sb


_RC = _LEX_SPEC["role_contractions"]

ZH23_TO_CGG11: dict[Any, Any] = {
    RoleSlot(k): CggRoleSlot(v) for k, v in _RC["zh23_to_cgg11"].items()
}
KERNEL8_TO_CGG11: dict[Any, Any] = {
    KernelRoleSlot(k): CggRoleSlot(v) for k, v in _RC["kernel8_to_cgg11"].items()
}
CGG11_TO_KERNEL8: dict[Any, Any] = {
    CggRoleSlot(k): KernelRoleSlot(v) for k, v in _RC["cgg11_to_kernel8"].items()
}
CGG11_TO_SEMANTIC_ROLE: dict[Any, str] = {
    CggRoleSlot(k): str(v) for k, v in _RC["cgg11_to_semantic_role"].items()
}
FINE_ROLE_SLOT_OVERRIDES: dict[Any, str] = {
    RoleSlot(k): str(v) for k, v in _RC["fine_role_slot_overrides"].items()
}
ROLE_KIND_TO_SEMANTIC_SLOT: dict[Any, str] = {
    RoleKind(k): str(v) for k, v in _RC["role_kind_to_semantic_slot"].items()
}


def project_zh23_to_cgg11(slot: Any) -> Any:
    s = slot if isinstance(slot, RoleSlot) else RoleSlot(slot)
    return ZH23_TO_CGG11[s]


def project_cgg11_to_kernel8(slot: Any) -> Any:
    s = slot if isinstance(slot, CggRoleSlot) else CggRoleSlot(slot)
    return CGG11_TO_KERNEL8[s]


def embed_kernel8_to_cgg11(slot: Any) -> Any:
    s = slot if isinstance(slot, KernelRoleSlot) else KernelRoleSlot(slot)
    return KERNEL8_TO_CGG11[s]


def project_zh23_to_kernel8(slot: Any) -> Any:
    return project_cgg11_to_kernel8(project_zh23_to_cgg11(slot))


def role_sub_tag(slot: Any) -> Any:
    s = slot if isinstance(slot, CggRoleSlot) else CggRoleSlot(slot)
    if s is CggRoleSlot.SUBJECT:
        return RoleSubTag.SUBJECT_SUB
    if s is CggRoleSlot.REL:
        return RoleSubTag.REL_SUB
    if s is CggRoleSlot.SCALE:
        return RoleSubTag.SCALE_SUB
    return RoleSubTag.PRIMARY


def restore_role_slot_11(kernel_slot: Any, sub_tag: Any) -> Any:
    k = kernel_slot if isinstance(kernel_slot, KernelRoleSlot) else KernelRoleSlot(kernel_slot)
    tag = sub_tag if isinstance(sub_tag, RoleSubTag) else RoleSubTag(sub_tag)
    if k is KernelRoleSlot.DOMAIN:
        if tag is RoleSubTag.SUBJECT_SUB:
            return CggRoleSlot.SUBJECT
        if tag is RoleSubTag.SCALE_SUB:
            return CggRoleSlot.SCALE
        return KERNEL8_TO_CGG11[k]
    if k is KernelRoleSlot.PREMISE:
        if tag is RoleSubTag.REL_SUB:
            return CggRoleSlot.REL
        return KERNEL8_TO_CGG11[k]
    return KERNEL8_TO_CGG11[k]


ROLE_CONTRACTION_TABLE: tuple[dict[str, Any], ...] = tuple(
    {
        "zh23": tuple(RoleSlot(z) for z in row["zh23"]),
        "cgg11": CggRoleSlot(row["cgg11"]),
        "kernel8": KernelRoleSlot(row["kernel8"]),
        "sub_tag": RoleSubTag(row["sub_tag"]),
        "semantic_slots": tuple(str(s) for s in row["semantic_slots"]),
    }
    for row in _RC["role_contraction_table"]
)


# ---------------------------------------------------------------------------
# 3. Wall 3 Algebra, ConstId 1..23 Combinators & Unified ConstId Bands
# ---------------------------------------------------------------------------


_W3 = _LEX_SPEC["wall3_algebra"]

CONSTRUCTION_TO_WALL3_GENERATOR: dict[Any, Any] = {
    ConstructionKind(k): Wall3Generator(v)
    for k, v in _W3["construction_to_wall3_generator"].items()
}

WALL3_ALGEBRA_SPEC: dict[str, dict[str, Any]] = {
    k: {
        kk: (tuple(vv) if isinstance(vv, list) else vv)
        for kk, vv in spec.items()
    }
    for k, spec in _W3["wall3_algebra_spec"].items()
}

CONST_ID_BANDS: dict[str, dict[str, Any]] = dict(_PKG_SPEC["const_id_bands"])
CGG_COMBINATOR_RELOC_OFFSET: int = int(CONST_ID_BANDS["band_1"]["relocation_offset"])


def relocate_cgg_const_id(local_id: int) -> int:
    """Relocate a local CGG combinator ID (1..=23) into unified Band 1 (128..=191)."""
    if 1 <= local_id <= 23:
        return local_id + CGG_COMBINATOR_RELOC_OFFSET
    raise ValueError(f"Expected local CGG combinator ConstId in 1..=23, got {local_id}")


@dataclass(frozen=True, slots=True)
class CombinatorSpec:
    """Canonical ``ConstId 1..=23`` combinator matching ``daoli-cgg::ir::CombinatorSymbol``."""

    const_id: int
    symbol: str
    kernel_decl: str
    group: str
    binary: bool
    stratum: str = "S1"


CONST_ID_COMBINATORS: dict[str, CombinatorSpec] = {
    str(row["symbol"]): CombinatorSpec(
        const_id=int(row["const_id"]),
        symbol=str(row["symbol"]),
        kernel_decl=str(row["kernel_decl"]),
        group=str(row["group"]),
        binary=bool(row["binary"]),
        stratum=str(row["stratum"]),
    )
    for row in _PKG_SPEC["daoli_cgg_combinators"]
}

CONST_ID_BY_NUMBER: dict[int, CombinatorSpec] = {
    spec.const_id: spec for spec in CONST_ID_COMBINATORS.values()
}


# ---------------------------------------------------------------------------
# 4. Unified Wall 3, Dual-Firewall & Rule 2 Tables
# ---------------------------------------------------------------------------


_R2 = _LEX_SPEC["rule2"]

IDIOM_DRIFT_CRITERIA: tuple[tuple[str, str], ...] = tuple(
    (str(a), str(b)) for a, b in _R2["idiom_drift_criteria"]
)

IDIOM_DRIFT_LEXICON: dict[str, dict[str, Any]] = {
    str(k): {
        kk: (tuple(vv) if isinstance(vv, list) else vv)
        for kk, vv in v.items()
    }
    for k, v in _R2["idiom_drift_lexicon"].items()
}

UNMAPPED_YET_GLYPHS: frozenset[str] = frozenset(str(x) for x in _R2["unmapped_yet_glyphs"])

UNMAPPED_YET_FRAMES: dict[str, tuple[str, ...]] = {
    str(k): tuple(str(x) for x in v) for k, v in _R2["unmapped_yet_frames"].items()
}

CLASSICAL_REDUCTIONS_WALL3: dict[str, tuple[str, ...]] = {
    str(k): tuple(str(x) for x in v) for k, v in _R2["classical_reductions_wall3"].items()
}

CLASSICAL_REDUCTION_LEAN_ANCHORS: dict[str, str] = {
    str(k): str(v) for k, v in _R2["classical_reduction_lean_anchors"].items()
}

_FW2 = _LEX_SPEC["fw2_splits"]

DANG_THREE_WAY_SPLIT: dict[str, dict[str, str]] = {
    str(k): {str(kk): str(vv) for kk, vv in v.items()}
    for k, v in _FW2["dang_three_way_split"].items()
}
DANG_SPLIT_TAGS: dict[str, dict[str, Any]] = {
    str(k): dict(v) for k, v in _FW2["dang_split_tags"].items()
}
CHANG_THREE_WAY_SPLIT: dict[str, dict[str, str]] = {
    str(k): {str(kk): str(vv) for kk, vv in v.items()}
    for k, v in _FW2["chang_three_way_split"].items()
}
CHANG_SPLIT_TAGS: dict[str, dict[str, Any]] = {
    str(k): dict(v) for k, v in _FW2["chang_split_tags"].items()
}
F5_TEMPORAL_LEXICON: dict[str, dict[str, str]] = {
    str(k): {str(kk): str(vv) for kk, vv in v.items()}
    for k, v in _FW2["f5_temporal_lexicon"].items()
}
DANG_SAFE_WORDS: tuple[str, ...] = tuple(str(x) for x in _FW2["dang_safe_words"])
CHANG_SAFE_WORDS: tuple[str, ...] = tuple(str(x) for x in _FW2["chang_safe_words"])
TEMPORAL_CLAUSE_MARKERS: tuple[tuple[str, tuple[str, ...]], ...] = tuple(
    (str(atom), tuple(str(w) for w in words))
    for atom, words in _FW2["temporal_clause_markers"]
)
NORMATIVE_MARKERS: tuple[str, ...] = tuple(str(x) for x in _FW2["normative_markers"])
META_DENIAL_MARKERS: tuple[str, ...] = tuple(str(x) for x in _FW2["meta_denial_markers"])
CANONICAL_TOKEN_DISAMBIGUATION_ROWS: tuple[tuple[str, str, str], ...] = tuple(
    (str(a), str(b), str(c)) for a, b, c in _FW2["canonical_token_disambiguation_rows"]
)
CULTURAL_COLLISION_SPELLINGS: tuple[str, ...] = tuple(
    str(x) for x in _FW2["cultural_collision_spellings"]
)


def _mask_words_longest_first(text: str, words: tuple[str, ...]) -> str:
    masked = text
    for w in sorted(words, key=lambda k: (-len(k), k)):
        masked = masked.replace(w, " ")
    return masked


def detect_unsplit_homographs(clause: str) -> list[dict[str, Any]]:
    """Detect bare unsplit ``当`` / ``常`` homographs in a Chinese clause."""
    leaks: list[dict[str, Any]] = []
    masked_dang = _mask_words_longest_first(clause, (*DANG_SAFE_WORDS, "当且仅当"))
    if "当" in masked_dang:
        leaks.append({
            "code": "E-CGG-FW2-DANG-LEAK",
            "token": "当",
            "allowed_splits": ("当@即", "当@今", "当@应"),
        })

    masked_chang = _mask_words_longest_first(clause, (*CHANG_SAFE_WORDS, "非常道", "非常名"))
    if "常" in masked_chang:
        leaks.append({
            "code": "E-CGG-FW2-CHANG-LEAK",
            "token": "常",
            "allowed_splits": ("常@恒", "常@频", "常@纲"),
        })
    return leaks


def classify_surface_token_rule2(token: str, *, context_tag: str = "") -> dict[str, Any]:
    """Classify Rule 2 boundary tokens (idiom_drift, unmapped_yet, 当/常 split, 否则)."""
    if token in UNMAPPED_YET_GLYPHS:
        return {
            "token": token,
            "rule2_tag": "unmapped_yet",
            "stratum": "S1",
            "preserved": True,
            "note": "依然未知 (Rule 2: zero hits != deadwood)",
        }
    if token in UNMAPPED_YET_FRAMES:
        return {
            "token": token,
            "rule2_tag": "unmapped_yet_frame",
            "parts": UNMAPPED_YET_FRAMES[token],
            "unmapped_part": "如",
            "stratum": "S1",
        }
    if token in IDIOM_DRIFT_LEXICON:
        entry = dict(IDIOM_DRIFT_LEXICON[token])
        if token == "左右" and context_tag == "chiral_pair":
            return {
                "token": token,
                "rule2_tag": "compositional",
                "algebra_ctor": "K_3",
                "target_coord": "chiral_pair",
                "stratum": "S1",
            }
        return {
            "token": token,
            "rule2_tag": entry["tag"],
            "criteria": entry["criteria"],
            "target_coord": entry["target_coord"],
            "stratum": "S1",
        }
    if token in CLASSICAL_REDUCTIONS_WALL3:
        return {
            "token": token,
            "rule2_tag": "closed_reduction",
            "expansion": CLASSICAL_REDUCTIONS_WALL3[token],
            "lean_anchor": CLASSICAL_REDUCTION_LEAN_ANCHORS[token],
            "stratum": "S1",
        }
    if token == "当":
        if context_tag in DANG_THREE_WAY_SPLIT:
            split = DANG_THREE_WAY_SPLIT[context_tag]
            return {
                "token": token,
                "rule2_tag": "dang_split_resolved",
                "resolved_glyph": split["glyph"],
                "substrate_group": split["substrate_group"],
                "stratum": split["stratum"],
            }
        return {
            "token": token,
            "rule2_tag": "homograph_requires_split",
            "error_code": "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
            "allowed_splits": tuple(DANG_THREE_WAY_SPLIT.values()),
        }
    if token == "常":
        if context_tag in CHANG_THREE_WAY_SPLIT:
            split = CHANG_THREE_WAY_SPLIT[context_tag]
            return {
                "token": token,
                "rule2_tag": "chang_split_resolved",
                "resolved_glyph": split["glyph"],
                "substrate_group": split["substrate_group"],
                "stratum": split["stratum"],
                "time_atom": split["time_atom"],
            }
        return {
            "token": token,
            "rule2_tag": "homograph_requires_split",
            "error_code": "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
            "allowed_splits": tuple(CHANG_THREE_WAY_SPLIT.values()),
        }
    return {"token": token, "rule2_tag": "compositional"}


# ---------------------------------------------------------------------------
# 5. Canonical School Alias Normalization
# ---------------------------------------------------------------------------


_SCHOOLS = _LEX_SPEC["schools"]
CANONICAL_SCHOOLS: frozenset[str] = frozenset(str(x) for x in _SCHOOLS["canonical_schools"])
SCHOOL_ALIASES: dict[str, str] = {str(k): str(v) for k, v in _SCHOOLS["school_aliases"].items()}


def normalize_school_name(school: str | None) -> str:
    """Normalize school names across VS Code ``package.json``, ``cli.py``, and ``lexicon.py``."""
    if school is None:
        return "neutral"
    cleaned = school.strip().lower()
    if not cleaned:
        return "neutral"
    return SCHOOL_ALIASES.get(cleaned, cleaned)


# ---------------------------------------------------------------------------
# 6. Canonical Core Glyph Lexicon Loaded from `spec/daoli_lexicon.json`
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class CanonicalLexEntry:
    """Canonical lexical entry carrying epistemic stratum, UnfoldingMode, and shifts."""

    glyph: str
    category: str
    fiber: str
    erlangen: str
    stratum: str
    senses: tuple[dict[str, Any], ...]
    unfolding_mode: UnfoldingMode | None = None
    supported_shifts: tuple[PositionalShiftMode, ...] = (PositionalShiftMode.NONE,)


_SETS = _LEX_SPEC["glyph_sets"]
POLYSEMOUS_GLYPHS: frozenset[str] = frozenset(str(x) for x in _SETS["polysemous_glyphs"])
GRADABLE_PUTATIVE_ADJS: frozenset[str] = frozenset(str(x) for x in _SETS["gradable_putative_adjs"])
CAUSATIVE_CHANGE_VERBS: frozenset[str] = frozenset(str(x) for x in _SETS["causative_change_verbs"])
ROLE_NOUNS: frozenset[str] = frozenset(str(x) for x in _SETS["role_nouns"])
PAIRED_POLES: tuple[tuple[str, str], ...] = tuple(
    (str(a), str(b)) for a, b in _SETS["paired_poles"]
)


def specialize_positional_unfolding(
    entry: Any,
    mode: PositionalShiftMode,
) -> Any:
    """Specialize a lexical entry under a ``PositionalShiftMode`` without POS bolts."""
    if mode is PositionalShiftMode.NONE:
        return entry
    spec = POSITIONAL_SHIFT_SPECS[mode]
    if mode is PositionalShiftMode.MING_DONG:
        new_cat = "NOUN_UNFOLD"
        new_mode = entry.unfolding_mode or UnfoldingMode.COUPLING_BEARING
    elif mode is PositionalShiftMode.YI_DONG:
        new_cat = "VERB_PUTATIVE"
        new_mode = UnfoldingMode.PROJECTING_NAMING
    else:
        new_cat = "DO_INTERVENE"
        new_mode = entry.unfolding_mode or UnfoldingMode.TURNING_REVERSING
    senses = tuple(
        {**s, "positional_shift": spec.zh_name, "coupling_effect": spec.coupling_effect}
        for s in entry.senses
    )
    return replace(
        entry,
        category=new_cat,
        unfolding_mode=new_mode,
        senses=senses,
    )


def _freeze_sense(raw: dict[str, Any]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in raw.items():
        if isinstance(v, list):
            out[str(k)] = tuple(v)
        else:
            out[str(k)] = v
    return out


CANONICAL_LEX_ENTRIES: tuple[CanonicalLexEntry, ...] = tuple(
    CanonicalLexEntry(
        glyph=str(row["glyph"]),
        category=str(row["category"]),
        fiber=str(row["fiber"]),
        erlangen=str(row["erlangen"]),
        stratum=str(row["stratum"]),
        senses=tuple(_freeze_sense(s) for s in row["senses"]),
        unfolding_mode=(
            UnfoldingMode(row["unfolding_mode"])
            if row["unfolding_mode"] is not None
            else None
        ),
        supported_shifts=tuple(PositionalShiftMode(s) for s in row["supported_shifts"]),
    )
    for row in _LEX_SPEC["canonical_entries"]
)

CANONICAL_LEXICON_BY_GLYPH: dict[str, CanonicalLexEntry] = {
    entry.glyph: entry for entry in CANONICAL_LEX_ENTRIES
}

MULTI_FIBER_OPERATOR_GLYPHS: tuple[str, ...] = (
    "当",
    "常",
    "欲",
    "敢",
    "应",
    "宜",
    "勿",
    "莫",
)

_MULTI_FIBER_ALLOWED_SPLITS: dict[str, tuple[str, ...]] = {
    "当": ("当@即", "当@今", "当@应"),
    "常": ("常@恒", "常@频", "常@纲"),
}


def _build_multi_fiber_operator_entry(glyph: str) -> dict[str, Any]:
    entry = CANONICAL_LEXICON_BY_GLYPH[glyph]
    layers = tuple(
        dict.fromkeys(
            str(s["fiber_layer"])
            for s in entry.senses
            if "fiber_layer" in s
        )
    )
    senses_by_layer = {
        layer: tuple(s for s in entry.senses if s.get("fiber_layer") == layer)
        for layer in layers
    }
    return {
        "glyph": entry.glyph,
        "category": entry.category,
        "fiber": entry.fiber,
        "erlangen": entry.erlangen,
        "default_stratum": entry.stratum,
        "unfolding_mode": (
            entry.unfolding_mode.value if entry.unfolding_mode is not None else None
        ),
        "senses": entry.senses,
        "layers": layers,
        "senses_by_layer": senses_by_layer,
        "has_s1_fiber": "S1" in layers,
        "has_s2_fiber": "S2" in layers,
        "has_fa_fiber": "法" in layers,
        "has_s3_fiber": "S3" in layers,
        "s3_forbid_lean_anchors": True,
        "s3_lean_anchors": (),
        "allowed_splits": _MULTI_FIBER_ALLOWED_SPLITS.get(glyph, ()),
    }


MULTI_FIBER_OPERATORS: dict[str, dict[str, Any]] = {
    glyph: _build_multi_fiber_operator_entry(glyph)
    for glyph in MULTI_FIBER_OPERATOR_GLYPHS
    if glyph in CANONICAL_LEXICON_BY_GLYPH
}


def get_multi_fiber_metadata(glyph: str) -> dict[str, Any] | None:
    """Return full multi-fiber coordinate metadata for ``当/常/欲/敢/应/宜/勿/莫``."""
    return MULTI_FIBER_OPERATORS.get(glyph)


def detect_bare_homograph_leaks(clause: str) -> list[dict[str, Any]]:
    """Report genuinely unframed bare ``当``/``常`` as multi-fiber ambiguity (``OPEN-LOCUS-MULTI-FIBER`` / ``缺``).

    Closed ``S1`` ``当且仅当`` (``IFF``), safe compounds, explicit ``@`` tags,
    ``当…则…`` conditionals, and ``既欲V，当A`` / ``既欲V，常守A`` explicit-``Val``
    ``法`` conditionals are never flagged as leaks.
    """
    leaks: list[dict[str, Any]] = []
    has_fa_val = "既欲" in clause

    masked_dang = _mask_words_longest_first(
        clause,
        (*DANG_SAFE_WORDS, "当且仅当", "当今"),
    )
    if "当" in masked_dang:
        is_s1_cond = "则" in clause and not has_fa_val and "应当" not in clause
        is_fa_cond = has_fa_val
        if not is_s1_cond and not is_fa_cond:
            leaks.append({
                "code": "OPEN-LOCUS-MULTI-FIBER",
                "token": "当",
                "epistemic_status": "缺",
                "status": "UNDECIDED_UNMAPPED_YET",
                "allowed_splits": ("当@即", "当@今", "当@应"),
                "candidate_fibers": MULTI_FIBER_OPERATORS["当"]["senses"],
            })

    masked_chang = _mask_words_longest_first(
        clause,
        (*CHANG_SAFE_WORDS, "非常道", "非常名"),
    )
    if "常" in masked_chang and not (has_fa_val and "常守" in clause):
        leaks.append({
            "code": "OPEN-LOCUS-MULTI-FIBER",
            "token": "常",
            "epistemic_status": "缺",
            "status": "UNDECIDED_UNMAPPED_YET",
            "allowed_splits": ("常@恒", "常@频", "常@纲"),
            "candidate_fibers": MULTI_FIBER_OPERATORS["常"]["senses"],
        })
    return leaks


__all__ = [
    "CANONICAL_LEXICON_BY_GLYPH",
    "CANONICAL_LEX_ENTRIES",
    "CANONICAL_SCHOOLS",
    "CANONICAL_TOKEN_DISAMBIGUATION_ROWS",
    "CAUSATIVE_CHANGE_VERBS",
    "CGG11_TO_KERNEL8",
    "CGG11_TO_SEMANTIC_ROLE",
    "CGG_COMBINATOR_RELOC_OFFSET",
    "CHANG_SAFE_WORDS",
    "CHANG_SPLIT_TAGS",
    "CHANG_THREE_WAY_SPLIT",
    "CLASSICAL_REDUCTIONS_WALL3",
    "CLASSICAL_REDUCTION_LEAN_ANCHORS",
    "CONSTRUCTION_TO_WALL3_GENERATOR",
    "CONST_ID_BANDS",
    "CONST_ID_BY_NUMBER",
    "CONST_ID_COMBINATORS",
    "CULTURAL_COLLISION_SPELLINGS",
    "CanonicalLexEntry",
    "CggRoleSlot",
    "CombinatorSpec",
    "ConstructionKind",
    "DANG_SAFE_WORDS",
    "DANG_SPLIT_TAGS",
    "DANG_THREE_WAY_SPLIT",
    "F5_TEMPORAL_LEXICON",
    "FINE_ROLE_SLOT_OVERRIDES",
    "GRADABLE_PUTATIVE_ADJS",
    "IDIOM_DRIFT_CRITERIA",
    "IDIOM_DRIFT_LEXICON",
    "KERNEL8_TO_CGG11",
    "KernelRoleSlot",
    "KernelStratum",
    "META_DENIAL_MARKERS",
    "MULTI_FIBER_OPERATORS",
    "MULTI_FIBER_OPERATOR_GLYPHS",
    "NORMATIVE_MARKERS",
    "PAIRED_POLES",
    "POLYSEMOUS_GLYPHS",
    "POSITIONAL_SHIFT_SPECS",
    "ParticleKind",
    "PositionalShiftMode",
    "PositionalShiftSpec",
    "ROLE_CONTRACTION_TABLE",
    "ROLE_KIND_TO_SEMANTIC_SLOT",
    "ROLE_NOUNS",
    "RoleKind",
    "RoleSlot",
    "RoleSubTag",
    "SCHOOL_ALIASES",
    "TEMPORAL_CLAUSE_MARKERS",
    "TimeAtom",
    "TimeSupport",
    "Totality",
    "UNFOLDING_MODE_SPECS",
    "UNMAPPED_YET_FRAMES",
    "UNMAPPED_YET_GLYPHS",
    "UnfoldingMode",
    "UnfoldingModeSpec",
    "WALL3_ALGEBRA_SPEC",
    "Wall3Generator",
    "ZH23_TO_CGG11",
    "classify_surface_token_rule2",
    "detect_bare_homograph_leaks",
    "detect_unsplit_homographs",
    "embed_kernel8_to_cgg11",
    "get_multi_fiber_metadata",
    "normalize_school_name",
    "project_cgg11_to_kernel8",
    "project_zh23_to_cgg11",
    "project_zh23_to_kernel8",
    "relocate_cgg_const_id",
    "restore_role_slot_11",
    "role_sub_tag",
    "specialize_positional_unfolding",
    "stratum_join_isolated",
    "stratum_le",
]
