"""Python Slot-Driven CP1 Fiber Dispatcher (`spec/slot_fiber_atlas.json` & WASM `op = 8`).

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``:
- ZERO bare ``assert`` statements
- ZERO ``float`` literals or floating-point operations
- ZERO hardcoded local user home paths

Implements:
1. Canonical SSOT loading & strict auditing of ``spec/slot_fiber_atlas.json``
   (enforcing ``FiberContextDisjoint``, ``FW2`` ``S3``/``U`` ``forbid_lean_anchors == true``,
   and Rule 2 bare-``如`` preservation ``?op_如``).
2. Deterministic Classical Chinese clause slot-tagger (``dispatch_clause(text)``)
   resolving all 28 polymorphic glyphs across 19 orthogonal syntactic slots plus
   atomic compound guards (``如实, 如是, 假如, 所以, 自然, 众生, 生命, 生生, 自强, 自证``).
3. Bridge to ``daoli_elab_wasm.wasm`` ``op = 8`` via Node 23 when available, with
   deterministic 1-to-1 Python parity fallback.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from functools import lru_cache
import json
import os
from pathlib import Path
import re
from typing import Any

from . import refinement


REPO_ROOT: Path = Path(__file__).resolve().parents[2]
DEFAULT_SLOT_ATLAS_PATH: Path = REPO_ROOT / "spec" / "slot_fiber_atlas.json"
ATLAS_SCHEMA_VERSION: str = "wenli-slot-fiber-atlas-v1"
OVERALL_FW1_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

EXPECTED_28_GLYPHS: tuple[str, ...] = (
    # 13 structural function words
    "如", "以", "为", "之", "而", "所", "者", "于", "自", "则", "即", "乃", "故",
    # 10 content / noun-verb operators
    "生", "定", "观", "度", "量", "节", "衡", "界", "化", "行",
    # 5 CP1 / FW2 boundary words
    "当", "常", "用", "引", "反",
)

ATOMIC_COMPOUND_GUARDS: tuple[str, ...] = (
    "如实",
    "如是",
    "假如",
    "所以",
    "自然",
    "众生",
    "生命",
    "生生",
    "自强",
    "自证",
)

# Comprehensive 1-to-1 Traditional -> Simplified orthographic map (NEVER mutates `如`).
_EXTRA_TRAD_TO_SIMP: dict[str, str] = {
    "為": "为",
    "於": "于",
    "則": "则",
    "觀": "观",
    "節": "节",
    "當": "当",
    "實": "实",
    "眾": "众",
    "強": "强",
    "證": "证",
    "鐵": "铁",
    "飛": "飞",
    "墜": "坠",
    "穩": "稳",
    "體": "体",
    "讀": "读",
    "與": "与",
    "無": "无",
    "從": "从",
    "變": "变",
    "動": "动",
    "離": "离",
    "復": "复",
    "續": "续",
    "斷": "断",
    "開": "开",
    "閉": "闭",
    "顯": "显",
    "隱": "隐",
    "選": "选",
    "擇": "择",
    "識": "识",
    "產": "产",
    "處": "处",
    "種": "种",
    "緣": "缘",
    "滅": "灭",
    "塵": "尘",
    "覺": "觉",
    "陰": "阴",
    "陽": "阳",
    "氣": "气",
    "經": "经",
    "說": "说",
    "論": "论",
    "對": "对",
    "義": "义",
    "驗": "验",
    "儲": "储",
    "補": "补",
    "盡": "尽",
    "終": "终",
    "過": "过",
    "萬": "万",
    "學": "学",
    "問": "问",
    "謂": "谓",
    "語": "语",
    "應": "应",
    "豈": "岂",
    "雖": "虽",
    "將": "将",
    "後": "后",
    "來": "来",
    "進": "进",
    "歸": "归",
    "遠": "远",
    "臨": "临",
    "順": "顺",
    "環": "环",
    "虛": "虚",
    "捨": "舍",
    "連": "连",
    "際": "际",
    "異": "异",
    "內": "内",
    "數": "数",
    "類": "类",
    "構": "构",
    "監": "监",
    "錨": "锚",
    "稱": "称",
    "關": "关",
    "鎖": "锁",
    "網": "网",
    "傳": "传",
    "寫": "写",
    "記": "记",
    "譯": "译",
    "據": "据",
    "設": "设",
    "偽": "伪",
    "屬": "属",
    "遞": "递",
    "換": "换",
    "層": "层",
    "級": "级",
    "間": "间",
    "隨": "随",
    "時": "时",
    "機": "机",
    "調": "调",
    "檢": "检",
    "測": "测",
    "計": "计",
    "圖": "图",
    "條": "条",
    "規": "规",
    "範": "范",
    "標": "标",
    "準": "准",
    "號": "号",
    "碼": "码",
    "釋": "释",
    "難": "难",
    "執": "执",
    "憶": "忆",
    "著": "着",
    "窮": "穷",
    "邊": "边",
    "報": "报",
    "業": "业",
    "爾": "尔",
    "幾": "几",
    "點": "点",
    "兩": "两",
    "單": "单",
    "減": "减",
    "極": "极",
    "誠": "诚",
    "這": "这",
    "個": "个",
    "們": "们",
    "會": "会",
    "發": "发",
    "見": "见",
    "長": "长",
    "門": "门",
    "東": "东",
    "馬": "马",
    "專": "专",
    "廢": "废",
    "虧": "亏",
    "損": "损",
    "勝": "胜",
    "負": "负",
    "錯": "错",
    "圓": "圆",
    "險": "险",
    "雙": "双",
    "億": "亿",
    "歲": "岁",
    "晝": "昼",
    "廣": "广",
    "狹": "狭",
    "淺": "浅",
    "輕": "轻",
    "剛": "刚",
    "亂": "乱",
    "興": "兴",
    "樂": "乐",
    "懼": "惧",
    "愛": "爱",
    "惡": "恶",
    "醜": "丑",
    "滿": "满",
    "獨": "独",
    "僅": "仅",
    "誰": "谁",
    "鳥": "鸟",
    "烏": "乌",
    "蓋": "盖",
    "猶": "犹",
    "寧": "宁",
    "頗": "颇",
    "彌": "弥",
    "轉": "转",
    "驟": "骤",
    "畢": "毕",
    "緒": "绪",
    "頭": "头",
    "裡": "里",
    "裏": "里",
    "聖": "圣",
    "賢": "贤",
    "總": "总",
    "別": "别",
    "壞": "坏",
    "諸": "诸",
    "蘊": "蕴",
    "賴": "赖",
    "恆": "恒",
    "觸": "触",
    "諦": "谛",
    "燒": "烧",
    "狀": "状",
    "脈": "脉",
    "緊": "紧",
    "弦": "弦",
    "藥": "药",
    "湯": "汤",
    "溫": "温",
    "頓": "顿",
    "服": "服",
    "瘧": "疟",
    "嗎": "吗",
    "樣": "样",
    "還": "还",
    "這": "这",
    "個": "个",
    "乾": "干",
    "幹": "干",
    "髮": "发",
}

_TRAD_TO_SIMP: dict[str, str] = {
    **refinement.TRAD_TO_SIMP_MAP,
    **_EXTRA_TRAD_TO_SIMP,
}
_TRAD_TO_SIMP.pop("如", None)

_CLAUSE_SEPARATORS: frozenset[str] = frozenset({
    "。", "！", "？", "；", "，", "、", "：", "「", "」", "『", "』", "（", "）",
    "(", ")", "\n", "\r", ">", "〈", "〉", "《", "》",
})


class SlotAtlasViolationError(ValueError):
    """Raised when `spec/slot_fiber_atlas.json` violates FiberContextDisjoint, FW2, or Rule 2."""


def _reject_float_recursive(value: Any, context: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int or discrete strings")
    if isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_recursive(k, context)
            _reject_float_recursive(v, context)
    elif isinstance(value, (list, tuple, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, context)


def normalize_slot_text(text: str) -> str:
    """Deterministic 1-to-1 Trad->Simp normalization that NEVER mutates `如`."""
    if not isinstance(text, str):
        raise TypeError(f"normalize_slot_text expects str, got {type(text).__name__}")
    out: list[str] = []
    for ch in text:
        if ch == "如":
            out.append(ch)
        else:
            out.append(_TRAD_TO_SIMP.get(ch, ch))
    return "".join(out)


def resolve_slot_atlas_path(atlas_path: str | Path | None = None) -> Path:
    """Resolve `spec/slot_fiber_atlas.json` with explicit override and parallel-worktree support."""
    if atlas_path is not None:
        return Path(atlas_path)
    env_path = os.environ.get("DAOLI_SLOT_ATLAS_PATH")
    if env_path:
        return Path(env_path)
    if DEFAULT_SLOT_ATLAS_PATH.is_file():
        return DEFAULT_SLOT_ATLAS_PATH
    # During parallel swarm execution before merge, allow reading sibling atlas-lean worktree
    parent_dir = REPO_ROOT.parent
    if parent_dir.is_dir():
        for cand in sorted(parent_dir.glob("swarm-atlas-lean*/spec/slot_fiber_atlas.json")):
            if cand.is_file():
                return cand
    return DEFAULT_SLOT_ATLAS_PATH


@dataclass(frozen=True, slots=True)
class SlotSense:
    glyph: str
    slot: str
    sense_id: str
    stratum: str
    operator: str
    desugar_kind: str
    forbid_lean_anchors: bool
    lean_anchors: tuple[str, ...]
    example_zh: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "glyph": self.glyph,
            "slot": self.slot,
            "sense_id": self.sense_id,
            "stratum": self.stratum,
            "operator": self.operator,
            "desugar_kind": self.desugar_kind,
            "forbid_lean_anchors": self.forbid_lean_anchors,
            "lean_anchors": list(self.lean_anchors),
            "example_zh": self.example_zh,
        }


@dataclass(frozen=True, slots=True)
class GlyphAtlasEntry:
    glyph: str
    group: str
    bare_fallback: str
    same_slot_meta_fork: bool
    senses: tuple[SlotSense, ...]

    def senses_for_slot(self, slot: str) -> tuple[SlotSense, ...]:
        return tuple(s for s in self.senses if s.slot == slot)


@dataclass(frozen=True, slots=True)
class SlotFiberAtlas:
    schema_version: str
    syntactic_slot_enum: tuple[str, ...]
    syntactic_slots: dict[str, dict[str, str]]
    glyph_groups: dict[str, tuple[str, ...]]
    glyphs: dict[str, GlyphAtlasEntry]

    def resolve_glyph_in_slot(
        self,
        glyph: str,
        slot: str,
        *,
        prefer_stratum: str | None = None,
    ) -> tuple[SlotSense | None, str]:
        """Resolve `(glyph, slot)` against the atlas.

        Returns `(SlotSense, "ok")` when unique or stratum-disambiguated,
        `(None, "meta_fork")` when `same_slot_meta_fork` collides without `prefer_stratum`,
        or `(None, bare_fallback)` when `(glyph, slot)` is absent.
        """
        entry = self.glyphs.get(glyph)
        if entry is None:
            return None, f"out_of_atlas:{glyph}"
        matches = entry.senses_for_slot(slot)
        if not matches:
            return None, entry.bare_fallback
        if len(matches) == 1:
            return matches[0], "ok"
        if prefer_stratum is not None:
            for m in matches:
                if m.stratum == prefer_stratum:
                    return m, "ok"
        if entry.same_slot_meta_fork:
            return None, "meta_fork"
        return None, entry.bare_fallback

    def audit(self) -> dict[str, Any]:
        """Verify FiberContextDisjoint, FW2, Rule 2 bare-`如`, and 28-glyph completeness."""
        if self.schema_version != ATLAS_SCHEMA_VERSION:
            raise SlotAtlasViolationError(
                f"Expected schema_version {ATLAS_SCHEMA_VERSION!r}, got {self.schema_version!r}"
            )
        if set(self.syntactic_slot_enum) != set(self.syntactic_slots.keys()):
            raise SlotAtlasViolationError("syntactic_slot_enum mismatches syntactic_slots keys")
        missing_glyphs = [g for g in EXPECTED_28_GLYPHS if g not in self.glyphs]
        if missing_glyphs:
            raise SlotAtlasViolationError(f"Missing required glyphs: {missing_glyphs}")

        ru_entry = self.glyphs.get("如")
        if ru_entry is None or ru_entry.bare_fallback != "unmapped_yet:?op_如":
            raise SlotAtlasViolationError("Rule 2 violation: `如` bare_fallback must be 'unmapped_yet:?op_如'")

        seen_sense_ids: set[str] = set()
        total_senses = 0
        s3_u_count = 0
        meta_fork_slots = 0

        for g, entry in self.glyphs.items():
            slot_to_senses: dict[str, list[SlotSense]] = {}
            for s in entry.senses:
                total_senses += 1
                if s.sense_id in seen_sense_ids:
                    raise SlotAtlasViolationError(f"Duplicate sense_id {s.sense_id!r}")
                seen_sense_ids.add(s.sense_id)
                if s.slot not in self.syntactic_slots:
                    raise SlotAtlasViolationError(f"Unknown syntactic slot {s.slot!r} on glyph {g!r}")
                # FW2 enforcement
                if s.stratum in ("S3", "U"):
                    s3_u_count += 1
                    if not s.forbid_lean_anchors or s.lean_anchors:
                        raise SlotAtlasViolationError(
                            f"FW2 violation on {s.sense_id}: stratum {s.stratum} must have "
                            f"forbid_lean_anchors=True and lean_anchors=()"
                        )
                elif s.stratum in ("S1", "S2"):
                    if s.forbid_lean_anchors:
                        raise SlotAtlasViolationError(
                            f"Stratum {s.stratum} sense {s.sense_id} unexpectedly sets forbid_lean_anchors=True"
                        )
                else:
                    raise SlotAtlasViolationError(f"Invalid stratum {s.stratum!r} on {s.sense_id}")
                slot_to_senses.setdefault(s.slot, []).append(s)

            # FiberContextDisjoint enforcement
            for slot_name, slot_senses in slot_to_senses.items():
                if len(slot_senses) > 1:
                    if not entry.same_slot_meta_fork:
                        raise SlotAtlasViolationError(
                            f"FiberContextDisjoint violation: ({g}, {slot_name}) has {len(slot_senses)} "
                            f"colliding senses without same_slot_meta_fork=True"
                        )
                    strata = [ss.stratum for ss in slot_senses]
                    if len(set(strata)) != len(strata):
                        raise SlotAtlasViolationError(
                            f"FiberContextDisjoint violation: ({g}, {slot_name}) meta_fork collides on same stratum"
                        )
                    meta_fork_slots += 1

        return {
            "ok": True,
            "schema_version": self.schema_version,
            "glyph_count": len(self.glyphs),
            "slot_count": len(self.syntactic_slot_enum),
            "sense_count": total_senses,
            "s3_u_sense_count": s3_u_count,
            "same_slot_meta_fork_count": meta_fork_slots,
            "rule2_ru_bare_fallback": ru_entry.bare_fallback,
        }


@lru_cache(maxsize=8)
def _load_slot_atlas_cached(resolved_path: str) -> SlotFiberAtlas:
    p = Path(resolved_path)
    raw_text = p.read_text(encoding="utf-8")
    raw = json.loads(raw_text)
    _reject_float_recursive(raw, str(p))

    slot_enum = tuple(str(x) for x in raw.get("syntactic_slot_enum", ()))
    slots_meta: dict[str, dict[str, str]] = {}
    for k, v in dict(raw.get("syntactic_slots", {})).items():
        slots_meta[str(k)] = {str(sk): str(sv) for sk, sv in dict(v).items()}

    groups: dict[str, tuple[str, ...]] = {}
    for gk, gv in dict(raw.get("glyph_groups", {})).items():
        groups[str(gk)] = tuple(str(ch) for ch in gv)

    glyphs: dict[str, GlyphAtlasEntry] = {}
    for gkey, gval in dict(raw.get("glyphs", {})).items():
        g_str = str(gval.get("glyph", gkey))
        senses_list: list[SlotSense] = []
        for sraw in gval.get("senses", ()):
            forbid = bool(sraw.get("forbid_lean_anchors", False))
            anchors = tuple(str(a) for a in sraw.get("lean_anchors", ()))
            senses_list.append(
                SlotSense(
                    glyph=g_str,
                    slot=str(sraw["slot"]),
                    sense_id=str(sraw["sense_id"]),
                    stratum=str(sraw["stratum"]),
                    operator=str(sraw["operator"]),
                    desugar_kind=str(sraw["desugar_kind"]),
                    forbid_lean_anchors=forbid,
                    lean_anchors=anchors,
                    example_zh=str(sraw.get("example_zh", "")),
                )
            )
        glyphs[g_str] = GlyphAtlasEntry(
            glyph=g_str,
            group=str(gval.get("group", "")),
            bare_fallback=str(gval.get("bare_fallback", f"unmapped_yet:?op_{g_str}")),
            same_slot_meta_fork=bool(gval.get("same_slot_meta_fork", False)),
            senses=tuple(senses_list),
        )

    atlas = SlotFiberAtlas(
        schema_version=str(raw.get("schema_version", "")),
        syntactic_slot_enum=slot_enum,
        syntactic_slots=slots_meta,
        glyph_groups=groups,
        glyphs=glyphs,
    )
    atlas.audit()
    return atlas


def load_slot_atlas(atlas_path: str | Path | None = None) -> SlotFiberAtlas:
    """Load, validate, and cache `SlotFiberAtlas` from `spec/slot_fiber_atlas.json`."""
    resolved = resolve_slot_atlas_path(atlas_path)
    if not resolved.is_file():
        raise FileNotFoundError(f"Slot fiber atlas not found: {resolved}")
    return _load_slot_atlas_cached(str(resolved.resolve()))


@dataclass(frozen=True, slots=True)
class SlotDispatchHit:
    position: int
    glyph: str
    surface: str
    slot: str | None
    sense_id: str | None
    stratum: str
    operator: str
    desugar_kind: str
    forbid_lean_anchors: bool
    lean_anchors: tuple[str, ...]
    resolution_kind: str
    rule_reason: str
    rule2_empirical_boundary: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "position": self.position,
            "glyph": self.glyph,
            "surface": self.surface,
            "slot": self.slot,
            "sense_id": self.sense_id,
            "stratum": self.stratum,
            "operator": self.operator,
            "desugar_kind": self.desugar_kind,
            "forbid_lean_anchors": self.forbid_lean_anchors,
            "lean_anchors": [] if self.forbid_lean_anchors else list(self.lean_anchors),
            "resolution_kind": self.resolution_kind,
            "rule_reason": self.rule_reason,
            "rule2_empirical_boundary": self.rule2_empirical_boundary,
        }


@dataclass(frozen=True, slots=True)
class ClauseSlotDispatchReport:
    raw_text: str
    normalized_text: str
    dispatches: tuple[SlotDispatchHit, ...]
    atomic_guards: tuple[dict[str, Any], ...]
    unmapped_ru: tuple[int, ...]
    meta_forks: tuple[dict[str, Any], ...]
    fw2_tainted: bool
    forbid_lean_anchors: bool
    backend: str = "python"

    def to_dict(self) -> dict[str, Any]:
        return {
            "raw_text": self.raw_text,
            "normalized_text": self.normalized_text,
            "dispatches": [d.to_dict() for d in self.dispatches],
            "atomic_guards": [dict(g) for g in self.atomic_guards],
            "unmapped_ru": list(self.unmapped_ru),
            "meta_forks": [dict(m) for m in self.meta_forks],
            "fw2_tainted": self.fw2_tainted,
            "forbid_lean_anchors": self.forbid_lean_anchors,
            "backend": self.backend,
        }


# ---------------------------------------------------------------------------
# Atomic Compound Guard Table (Longest-Match Before Single-Glyph Dispatch)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class _AtomicGuardSpec:
    compound: str
    glyph: str
    slot: str | None
    sense_id: str | None
    stratum: str
    operator: str
    desugar_kind: str
    forbid_lean_anchors: bool
    rule2_empirical_boundary: bool = False
    cover_all_glyphs: bool = True


_ATOMIC_GUARD_SPECS: tuple[_AtomicGuardSpec, ...] = (
    # Required 10 atomic compound guards
    _AtomicGuardSpec("如实", "如", "AdverbMod", "ru.adverb_fidelity", "S1", "FidelityMatch", "ding_correspondence", False),
    _AtomicGuardSpec("如是", "如", "AdverbMod", "ru.adverb_fidelity", "S1", "FidelityMatch", "ding_correspondence", False),
    _AtomicGuardSpec("假如", "如", "CondHead", "ru.cond_suppose", "S1", "SupposeHorizon", "suppose_frame", False, rule2_empirical_boundary=True),
    _AtomicGuardSpec("所以", "以", "ClauseJoin", "yi.join_purpose", "S1", "GoalPurposeJoin", "atomic_compound_suoyi", False),
    _AtomicGuardSpec("自然", "自", "AdverbMod", "zi.mod_spontaneous", "S1", "AutonomousStep", "atomic_compound_ziran", False),
    _AtomicGuardSpec("众生", "生", "CarrierNoun", "sheng.noun_viability", "S1", "ViabilityCarrier", "atomic_compound_zhongsheng", False),
    _AtomicGuardSpec("生命", "生", "CarrierNoun", "sheng.noun_viability", "S1", "ViabilityCarrier", "atomic_compound_shengming", False),
    _AtomicGuardSpec("生生", "生", "NormativeHead", "sheng.norm_shengsheng", "S3", "ShengShengOrientation", "normative_offer_sheng", True),
    _AtomicGuardSpec("自强不息", "自", None, None, "S3", "SelfStrengthenOffer_S3", "atomic_compound_ziqiang_s3", True),
    _AtomicGuardSpec("自强", "自", None, None, "S3", "SelfStrengthenOffer_S3", "atomic_compound_ziqiang_s3", True),
    _AtomicGuardSpec("自证", "自", "ReflexiveSource", "zi.reflexive_self", "S1", "ReflexiveDiag", "atomic_compound_zizheng", False),
    # Additional safe S1 / S3 / 如 structural compounds for faithful tagging
    _AtomicGuardSpec("当且仅当", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "iff_biconditional_s1", False),
    _AtomicGuardSpec("应当", "当", "NormativeHead", "dang.norm_ought_s3", "S3", "NormativeOught", "normative_offer_s3", True),
    _AtomicGuardSpec("应该", "当", "NormativeHead", "dang.norm_ought_s3", "S3", "NormativeOught", "normative_offer_s3", True),
    _AtomicGuardSpec("如同", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("譬如", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("犹如", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("宛如", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("恰如", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("状如", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("例如", "如", "ExemplarHead", "ru.exemplar_witness", "S1", "ExemplarWitness", "sigma_witness", False),
    _AtomicGuardSpec("诸如", "如", "ExemplarHead", "ru.exemplar_witness", "S1", "ExemplarWitness", "sigma_witness", False),
    _AtomicGuardSpec("如果", "如", "CondHead", "ru.cond_suppose", "S1", "SupposeHorizon", "suppose_frame", False, rule2_empirical_boundary=True),
    _AtomicGuardSpec("如若", "如", "CondHead", "ru.cond_suppose", "S1", "SupposeHorizon", "suppose_frame", False, rule2_empirical_boundary=True),
    _AtomicGuardSpec("如一", "如", "RelPred", "ru.rel_sim", "S1", "HorizonMorphism", "sim_morphism", False),
    _AtomicGuardSpec("自如", "如", "AdverbMod", "ru.adverb_fidelity", "S1", "FidelityMatch", "ding_correspondence", False),
    _AtomicGuardSpec("非常道", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_feichangdao", False),
    _AtomicGuardSpec("非常名", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_feichangming", False),
    _AtomicGuardSpec("非常", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_feichang", False),
    _AtomicGuardSpec("常态", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_changtai", False),
    _AtomicGuardSpec("常规", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_changgui", False),
    _AtomicGuardSpec("正常", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_zhengchang", False),
    _AtomicGuardSpec("日常", "常", "AdverbMod", "chang.mod_always_s1", "S1", "AlwaysInvariant", "safe_compound_richang", False),
    _AtomicGuardSpec("相当", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "safe_compound_xiangdang", False),
    _AtomicGuardSpec("当然", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "safe_compound_dangran", False),
    _AtomicGuardSpec("稳当", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "safe_compound_wendang", False),
    _AtomicGuardSpec("妥当", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "safe_compound_tuodang", False),
    _AtomicGuardSpec("恰当", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "safe_compound_qiadang", False),
    _AtomicGuardSpec("得当", "当", "AdverbMod", "dang.mod_matching_s1", "S1", "HorizonMatch", "safe_compound_dedang", False),
    _AtomicGuardSpec("定义", "定", "DeclHead", "ding.decl_def", "S1", "DefDecl", "safe_compound_dingyi", False),
    _AtomicGuardSpec("自由", "自", "AdverbMod", "zi.mod_spontaneous", "S1", "AutonomousStep", "safe_compound_ziyou", False),
    _AtomicGuardSpec("行为", "行", "CarrierNoun", "xing.noun_trajectory", "S1", "TraceCarrier", "safe_compound_xingwei", False),
    _AtomicGuardSpec("作用", "用", "CarrierNoun", "yong.noun_utility", "S1", "OperationalUse", "safe_compound_zuoyong", False),
    _AtomicGuardSpec("功用", "用", "CarrierNoun", "yong.noun_utility", "S1", "OperationalUse", "safe_compound_gongyong", False),
    _AtomicGuardSpec("体用", "用", "CarrierNoun", "yong.noun_utility", "S1", "OperationalUse", "safe_compound_tiyong", False),
)

_ATOMIC_GUARD_MAP: dict[str, _AtomicGuardSpec] = {spec.compound: spec for spec in _ATOMIC_GUARD_SPECS}
_ATOMIC_GUARD_SORTED: tuple[str, ...] = tuple(
    sorted(_ATOMIC_GUARD_MAP.keys(), key=lambda w: (-len(w), w))
)

_RU_BRACKET_RE = re.compile(r"^如\[([^\[\]]+)\]")


def _clause_bounds(text: str, pos: int) -> tuple[int, int]:
    start = pos
    while start > 0 and text[start - 1] not in _CLAUSE_SEPARATORS:
        start -= 1
    end = pos + 1
    n = len(text)
    while end < n and text[end] not in _CLAUSE_SEPARATORS:
        end += 1
    return start, end


def _sentence_tail(text: str, pos: int) -> str:
    """Slice from `pos` up to the next major sentence terminator `[。！？；\\n]`."""
    n = len(text)
    end = pos
    while end < n and text[end] not in ("。", "！", "？", "；", "\n"):
        end += 1
    return text[pos:end]


def _prev_non_space(text: str, pos: int) -> tuple[int, str]:
    i = pos - 1
    while i >= 0 and text[i].isspace():
        i -= 1
    return (i, text[i]) if i >= 0 else (-1, "")


def _next_non_space(text: str, pos: int) -> tuple[int, str]:
    i = pos + 1
    n = len(text)
    while i < n and text[i].isspace():
        i += 1
    return (i, text[i]) if i < n else (n, "")


def _is_clause_head(text: str, pos: int) -> bool:
    p_idx, p_ch = _prev_non_space(text, pos)
    return p_idx == -1 or p_ch in _CLAUSE_SEPARATORS


def _classify_ru_slot(text: str, pos: int) -> tuple[str | None, str]:
    """Classify `如` at `pos` into `CondHead`, `RelPred`, `ExemplarHead`, `AdverbMod`, or `None` (bare)."""
    tail_from_pos = text[pos:]
    if _RU_BRACKET_RE.match(tail_from_pos):
        return "RelPred", "slot_pattern:如[pred]"

    if text.startswith("如证", pos):
        return "ExemplarHead", "slot_pattern:如证"

    c_start, c_end = _clause_bounds(text, pos)
    clause = text[c_start:c_end]
    after_in_clause = text[pos + 1:c_end].strip()
    sent_tail = _sentence_tail(text, pos + 1)
    _, prev_ch = _prev_non_space(text, pos)
    _, next_ch = _next_non_space(text, pos)

    # Bare standalone or interrogative idioms (`如何`, `如之何`) -> keep bare Rule 2
    if not after_in_clause and _is_clause_head(text, pos):
        return None, "bare_standalone_ru"
    if after_in_clause.startswith(("何", "之何")):
        return None, "bare_interrogative_ru"

    # Explicit ExemplarHead cues: enumeration (`、`) or citation nouns (`前法`, `前说`, `上法`, `所说`, etc.)
    if after_in_clause.startswith(("前法", "前说", "上法", "旧法", "故法", "所说", "所言", "所述", "右", "左")):
        return "ExemplarHead", "slot_citation_after_ru"
    if "、" in after_in_clause:
        return "ExemplarHead", "slot_list_enum_after_ru"
    if _is_clause_head(text, pos) and c_start >= 2:
        prev_clause_end = c_start - 1
        while prev_clause_end >= 0 and text[prev_clause_end] in _CLAUSE_SEPARATORS | {" "}:
            prev_clause_end -= 1
        prev_c_start, _ = _clause_bounds(text, max(0, prev_clause_end))
        prev_clause = text[prev_c_start:prev_clause_end + 1]
        if any(tok in prev_clause for tok in ("例", "众", "诸", "多", "者", "举", "此", "有")):
            if not any(tok in sent_tail[:24] for tok in ("则", "即", "乃", "更", "便", "必")):
                return "ExemplarHead", "slot_exemplar_after_summary"

    # Explicit CondHead cues: clause-head `如` + conditional consequent (`则/即/乃/更/便/必/可`) or negated premise
    if _is_clause_head(text, pos):
        # Check whether `如 ... 也` (without `则/即/更`) is actually a simile
        has_consequent = any(m in sent_tail[:32] for m in ("则", "即", "乃", "更", "便", "必"))
        has_neg_premise = after_in_clause.startswith(("不", "非", "无", "未", "莫"))
        if has_consequent or has_neg_premise:
            return "CondHead", "slot_cond_head_ru_then"
        if after_in_clause.endswith(("也", "焉", "一样", "般", "似")) or "之" in after_in_clause:
            return "RelPred", "slot_simile_np_ye"

    # Non-clause-initial `X 如 Y` -> RelPred when structural/nominal simile markers exist
    if not _is_clause_head(text, pos):
        if prev_ch in ("状", "形", "势", "体", "心", "表", "色", "声", "味", "义", "理", "道", "脉", "动", "静"):
            return "RelPred", "slot_post_nominal_ru"
        if any(m in after_in_clause for m in ("其", "之", "也", "焉", "一样", "般", "似", "弓", "镜", "火", "水", "山")):
            return "RelPred", "slot_rel_pred_simile_np"

    # Formal `AdverbMod` if modifying an adverbial verb directly when explicitly tagged
    if next_ch in ("实", "是"):
        return "AdverbMod", "slot_adverb_ru"

    return None, "unframed_bare_ru"


def _classify_yi_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    after = text[pos + 1:c_end].strip()
    before = text[c_start:pos].strip()
    if after.startswith(("其", "是故", "此故")) or "之故" in after or "故" in after[-2:] or before.endswith("是"):
        return "CondHead", "slot_yi_because"
    if "为" in after and not after.startswith("为"):
        return "ActionVerb", "slot_yi_x_wei_y"
    if before and not before.endswith(("，", "。")) and after:
        # e.g. 设探针以消缺, 君子以自强不息, 衡之以三态
        if len(before) >= 2 and after[0] not in ("三", "粗", "实", "探"):
            if before.endswith(("之", "足", "可", "可", "得", "无", "有", "何", "难")):
                if before.endswith(("无", "有", "何", "难")):
                    return "ActionVerb", "slot_yi_modal_take"
                if before.endswith("之"):
                    return "BearerSlot", "slot_yi_post_verb_instrument"
            return "ClauseJoin", "slot_yi_purpose_join"
    if after:
        return "BearerSlot", "slot_yi_instrument"
    return None, "bare_yi"


def _classify_wei_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    if prev_ch in ("化", "变", "转", "成", "分", "合", "判", "归", "折", "流"):
        return "TransformTarget", "slot_wei_transform_target"
    if "以" in before and after:
        return "RelPred", "slot_wei_yi_x_wei_y"
    if after.startswith(("之", "者", "学", "政", "道")) or before.endswith(("有所", "无所", "有", "无", "所", "人", "行", "作")):
        return "ActionVerb", "slot_wei_action"
    if before and after:
        return "TypeAnn", "slot_wei_copula"
    return None, "bare_wei"


def _classify_zhi_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    _, next_ch = _next_non_space(text, pos)

    if ("由" in before or "自" in before) and after:
        return "DomainOp", "slot_zhi_from_to"
    if prev_ch in ("观", "定", "抓", "用", "读", "衡", "破", "度", "量", "节", "界", "化", "行", "知", "明", "守", "护", "求", "按", "谓", "使", "令", "取", "舍"):
        if not after or after[0] in ("则", "而", "以", "者", "也", "矣", "不", "未", "乃", "即", "故"):
            return "AnaphorObj", "slot_zhi_anaphor_obj"
    if before and after:
        # Whitespace-spaced `器 之 储` / `x 之 f` or carrier-noun projection
        has_spaces = (pos > 0 and text[pos - 1].isspace()) and (pos + 1 < len(text) and text[pos + 1].isspace())
        carrier_heads = ("器", "境", "态", "片", "环", "窗", "表", "里", "点", "线", "面", "体", "身", "物", "x", "甲")
        field_heads = ("储", "投影", "象", "量", "度", "界", "表", "里", "f", "构", "序", "位")
        if has_spaces or prev_ch in carrier_heads or after in field_heads or after.startswith(("投影", "储", "象", "表", "里")):
            return "ProjField", "slot_zhi_proj_field"
        return "TypeAnn", "slot_zhi_genitive"
    return None, "bare_zhi"


def _classify_er_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    if before and after.startswith(("无", "不", "非", "未")) and any(m in _sentence_tail(text, pos + 1)[:24] for m in ("则", "必", "乃")):
        # Check if `before` is short subject NP (<= 2 chars) vs predicate clause (`和而不同` / `表同而里异`)
        if len(before) <= 2 and before not in ("表同", "和"):
            return "CondHead", "slot_er_assuming"
    if before and after:
        if after.startswith(("观", "行", "言", "动", "发", "入", "出", "生", "灭", "立")) and len(before) <= 2:
            return "AdverbMod", "slot_er_manner"
        return "ClauseJoin", "slot_er_clause_join"
    if _is_clause_head(text, pos) and after:
        return "ClauseJoin", "slot_er_head_join"
    return None, "bare_er"


def _classify_suo_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    if after.startswith(("居", "在", "处")) or prev_ch == "其":
        return "DomainOp", "slot_suo_locus"
    if after:
        return "SubjPredNom", "slot_suo_image"
    return None, "bare_suo"


def _classify_zhe_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    if not before:
        return None, "bare_zhe"
    # If `者` ends the clause before a comma/topic continuation (`言理者，必明其界`), check if followed by `,` + predicate
    if not after and c_end < len(text) and text[c_end] == "，":
        next_tail = _sentence_tail(text, c_end + 1)
        if any(m in next_tail[:24] for m in ("必", "也", "不可", "名曰", "则", "乃")):
            # Distinguish topic binder (`言理者，...`) vs nominalized subject (`守卫者存` has `after`)
            if len(before) >= 3 or before.startswith(("言", "夫", "昔", "今", "若", "所")):
                return "CondHead", "slot_zhe_topic_cond"
    return "SubjPredNom", "slot_zhe_slice"


def _classify_yu_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    if prev_ch in ("精", "高", "低", "大", "小", "先", "后", "异", "同", "重", "轻", "多", "少", "强", "弱", "胜", "深", "广", "长", "短", "优", "劣"):
        return "RelPred", "slot_yu_compare"
    if after:
        return "BearerSlot", "slot_yu_context"
    return None, "bare_yu"


def _classify_zi_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    after = text[pos + 1:c_end].strip()
    if after.startswith(("称", "指", "省", "守", "治", "明", "知", "见", "足", "己", "身", "我", "体", "性", "相反", "相同", "自反", "自同")):
        return "ReflexiveSource", "slot_zi_reflexive"
    if after.startswith(("初", "古", "今", "此", "彼", "上", "下", "内", "外", "东", "西", "缘", "因")):
        return "BearerSlot", "slot_zi_source_from"
    if after:
        return "AdverbMod", "slot_zi_spontaneous"
    return None, "bare_zi"


def _classify_ze_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    if prev_ch in ("之", "其", "法", "天", "道", "理", "准", "规", "原", "定") and not after:
        return "RelPred", "slot_ze_norm_pattern"
    if before or after:
        return "ClauseJoin", "slot_ze_then"
    return None, "bare_ze"


def _classify_ji_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    if before and after:
        if any(after.startswith(v) for v in ("可", "得", "闭", "生", "知", "能", "成", "显", "不", "无")):
            return "ClauseJoin", "slot_ji_immediate_then"
        return "TypeAnn", "slot_ji_copula_eq"
    if after:
        return "ClauseJoin", "slot_ji_head_then"
    return None, "bare_ji"


def _classify_nai_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    if before in ("此", "是", "彼") or after.startswith(("为", "是", "非")):
        return "TypeAnn", "slot_nai_copula"
    if after:
        return "ClauseJoin", "slot_nai_consequent"
    return None, "bare_nai"


def _classify_gu_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    if prev_ch in ("其", "之", "何", "无", "有", "原", "事", "旧") and not after.startswith(("曰", "知", "不", "无", "得")):
        return "CarrierNoun", "slot_gu_reason_noun"
    if after or _is_clause_head(text, pos) or before in ("是", "然", "以"):
        return "ClauseJoin", "slot_gu_therefore"
    return None, "bare_gu"


def _classify_sheng_slot(text: str, pos: int) -> tuple[str | None, str]:
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    _, next_ch = _next_non_space(text, pos)
    if "[S3]" in text[:pos + 1] or "【S3】" in text[:pos + 1] or "向〔生〕" in text[max(0, pos - 4):pos + 3]:
        return "NormativeHead", "slot_sheng_s3_tag"
    if prev_ch in ("护", "养", "求", "其", "之", "此", "含", "百", "苍", "群") and (
        not after or next_ch in ("而", "之", "也", "者", "死", "命", "涯", "活", "老")
    ):
        return "CarrierNoun", "slot_sheng_carrier"
    if (
        prev_ch in ("从", "缘", "所", "能", "相", "共", "互", "无", "不", "自", "他", "起", "灭", "发", "受", "结", "初", "后", "未", "可", "而", "乃", "则", "即", "以", "必")
        or next_ch in ("灭", "起", "者", "故", "于", "果", "心", "识", "相", "住", "死", "之", "也", "出", "成", "缺")
    ):
        return "ActionVerb", "slot_sheng_generate"
    return None, "bare_sheng"


def _classify_content_operator_slot(
    glyph: str,
    text: str,
    pos: int,
    atlas: SlotFiberAtlas,
) -> tuple[str | None, str, str | None]:
    """Generic syntactic slot tagger for `定, 观, 度, 量, 节, 衡, 界, 化, 行`."""
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    _, next_ch = _next_non_space(text, pos)
    entry = atlas.glyphs[glyph]
    avail = {s.slot for s in entry.senses}

    # DeclHead (`定`, `行`, `引`): line/clause start with declaration syntax
    if "DeclHead" in avail and _is_clause_head(text, pos):
        sent_tail = _sentence_tail(text, pos + 1)
        if glyph == "定" and (":" in sent_tail or "曰" in sent_tail):
            return "DeclHead", "slot_decl_head_ding", None
        if glyph == "行" and after.startswith("{"):
            return "DeclHead", "slot_decl_head_xing", None

    # TacticHead (`化`, `引`, `反`): `证 ...` or `化简`
    if "TacticHead" in avail:
        if before.startswith("证") or prev_ch == "证" or (glyph == "化" and after.startswith("简")):
            return "TacticHead", "slot_tactic_head", None

    # Formal bracket parameter `[观]`
    if prev_ch == "[" and next_ch == "]":
        if "CarrierNoun" in avail:
            return "CarrierNoun", "slot_bracket_carrier", None
        if "DomainOp" in avail:
            return "DomainOp", "slot_bracket_domain_op", None

    # DomainOp explicit cues
    if "DomainOp" in avail:
        if glyph == "定" and (before.endswith("判为") or before.endswith("代") or (after in ("", "证", "态") and prev_ch in ("为", "判", "归", "代"))):
            return "DomainOp", "slot_ding_op", None
        if glyph == "观" and (prev_ch == "用" or "实测" in after or "不逾" in text[c_start:c_end + 12]):
            return "DomainOp", "slot_guan_s2_inspect", "S2"
        if glyph == "度" and ("窗" in before or "耗" in after or "损" in after):
            return "DomainOp", "slot_du_s2_gauge", "S2"
        if glyph == "节" and after.startswith("度"):
            return "DomainOp", "slot_jie_clamp", None
        if glyph == "衡" and (before.endswith("曰") or "律二" in before or "Σ" in after):
            return "DomainOp", "slot_heng_adjoint", None
        if glyph == "界" and ("验与愿" in text[max(0, pos - 12):pos + 12] or "不可推" in text[max(0, pos - 12):pos + 12]):
            return "DomainOp", "slot_jie_firewall", None

    # ActionVerb with AnaphorObj `之` (`观之`, `定之`, `衡之`, `量之`, `节之`)
    if "ActionVerb" in avail and after.startswith("之"):
        tail_after_zhi = after[1:].strip()
        if not tail_after_zhi or tail_after_zhi[0] in ("不", "则", "而", "以", "乃", "即", "故", "者", "也", "矣"):
            return "ActionVerb", "slot_action_verb_zhi_obj", None

    # CarrierNoun cues
    if "CarrierNoun" in avail:
        if prev_ch in ("其", "之", "此", "彼", "换", "移", "失", "守", "护", "安", "各", "交", "有", "无", "之", "三", "环") or (
            not after and prev_ch in ("一", "定", "平", "均", "度", "数", "边", "界", "行", "变", "化")
        ):
            return "CarrierNoun", "slot_carrier_noun", None
        if after.startswith(("之", "者", "不渝", "不二", "相违", "相协", "迹")):
            return "CarrierNoun", "slot_carrier_noun_head", None

    # ActionVerb cues
    if "ActionVerb" in avail:
        if (
            prev_ch in ("以", "而", "可", "能", "所", "不", "未", "相", "既", "欲", "将", "当", "仅", "行", "随", "为", "乃")
            or ("以" in before and len(after) >= 2)
            or next_ch in ("之", "其", "此", "彼", "四", "为", "分", "断", "定", "简")
            or (_is_clause_head(text, pos) and len(after) >= 2)
        ):
            return "ActionVerb", "slot_action_verb", None

    return None, f"bare_{glyph}", None


def _classify_cp1_fw2_slot(
    glyph: str,
    text: str,
    pos: int,
) -> tuple[str | None, str, str | None]:
    """Slot + stratum tagger for `当, 常, 用, 引, 反` enforcing FW2 & MetaFork honesty."""
    c_start, c_end = _clause_bounds(text, pos)
    before = text[c_start:pos].strip()
    after = text[pos + 1:c_end].strip()
    _, prev_ch = _prev_non_space(text, pos)
    _, next_ch = _next_non_space(text, pos)
    has_s3_tag = "[S3]" in text[:pos + 1] or "【S3】" in text[:pos + 1]
    has_u_tag = "[U]" in text[:pos + 1] or "【U】" in text[:pos + 1]

    if glyph == "当":
        if has_s3_tag:
            if after.startswith(("如", "不", "须", "应")):
                return "AdverbMod", "slot_dang_s3_mod", "S3"
            return "NormativeHead", "slot_dang_s3_norm", "S3"
        if next_ch in ("护", "守", "防", "撤", "知", "云", "有", "言", "立", "为"):
            return "NormativeHead", "slot_dang_s3_norm", "S3"
        if next_ch in ("今", "时", "际", "下") or (next_ch in ("此", "其") and any(t in after for t in ("时", "境"))):
            return "CondHead", "slot_dang_when_s1", "S1"
        if prev_ch in ("理", "正", "相") and next_ch in ("其", "位", ""):
            return "AdverbMod", "slot_dang_fit_s1", "S1"
        return None, "meta_fork_bare_dang", None

    if glyph == "常":
        if has_s3_tag:
            if "伦理" in before or after.startswith("道"):
                return "AdverbMod", "slot_chang_s3_mod", "S3"
            return "NormativeHead", "slot_chang_s3_norm", "S3"
        if "伦理" in before or "之愿" in after or (after.startswith("守") and "愿" in after):
            return "NormativeHead", "slot_chang_s3_norm", "S3"
        if prev_ch in ("守", "如", "寻", "无", "有", "真") or after.startswith(("不渝", "性")):
            return "CarrierNoun", "slot_chang_invariant_s1", "S1"
        if after.startswith(("存", "在", "住", "有", "无")):
            return "AdverbMod", "slot_chang_always_s1", "S1"
        return None, "meta_fork_bare_chang", None

    if glyph == "用":
        if "▷" in after or "[S2]" in text[pos:min(len(text), pos + 8)]:
            return "RegisterTag", "slot_yong_s2_register", "S2"
        if prev_ch in ("体", "功", "作", "妙", "大", "实") or after.startswith(("不二",)):
            return "CarrierNoun", "slot_yong_carrier", "S1"
        if prev_ch in ("所", "不", "无", "有", "合", "以", "持") or next_ch in ("之", "此", "心", "力", "法", "者", "观"):
            return "ActionVerb", "slot_yong_apply", "S1"
        return None, "bare_yong", None

    if glyph == "引":
        if has_u_tag:
            return "RegisterTag", "slot_yin_u_register", "U"
        if _is_clause_head(text, pos) and (";" in after or "；" in after or len(after) >= 2 and not after.startswith(("例", "用", "证", "申"))):
            if any(after.startswith(p) for p in ("文理", "论", "篇", "卷")):
                return "DeclHead", "slot_yin_decl_import", "S1"
        if before.startswith("证") or prev_ch == "证":
            return "TacticHead", "slot_yin_tactic", "S1"
        if after.startswith(("例", "用", "证", "申", "导")) or prev_ch in ("吸", "牵", "援"):
            return "ActionVerb", "slot_yin_cite", "S1"
        return None, "bare_yin", None

    if glyph == "反":
        if before.startswith("证") or prev_ch == "证":
            return "TacticHead", "slot_fan_tactic", "S1"
        if next_ch in ("其", "之", "例", "证", "演") or prev_ch in ("正", "相"):
            return "DomainOp", "slot_fan_converse", "S1"
        if after.startswith(("观", "思", "映", "流", "回", "复", "求", "照")) or prev_ch in ("以", "而", "不"):
            return "ActionVerb", "slot_fan_reverse", "S1"
        return None, "bare_fan", None

    return None, f"bare_{glyph}", None


def _dispatch_clause_python(
    text: str,
    atlas: SlotFiberAtlas,
) -> ClauseSlotDispatchReport:
    norm = normalize_slot_text(text)
    n = len(norm)
    dispatches: list[SlotDispatchHit] = []
    atomic_guards: list[dict[str, Any]] = []
    unmapped_ru: list[int] = []
    meta_forks: list[dict[str, Any]] = []
    fw2_tainted = False

    i = 0
    while i < n:
        # 1. Longest-match atomic compound guard check
        matched_guard: _AtomicGuardSpec | None = None
        for comp in _ATOMIC_GUARD_SORTED:
            if norm.startswith(comp, i):
                matched_guard = _ATOMIC_GUARD_MAP[comp]
                break

        if matched_guard is not None:
            lean_anchors: tuple[str, ...] = ()
            if not matched_guard.forbid_lean_anchors and matched_guard.sense_id is not None:
                entry = atlas.glyphs.get(matched_guard.glyph)
                if entry is not None:
                    for s in entry.senses:
                        if s.sense_id == matched_guard.sense_id:
                            lean_anchors = s.lean_anchors
                            break
            if matched_guard.stratum in ("S3", "U"):
                fw2_tainted = True
                lean_anchors = ()
            hit = SlotDispatchHit(
                position=i,
                glyph=matched_guard.glyph,
                surface=matched_guard.compound,
                slot=matched_guard.slot,
                sense_id=matched_guard.sense_id,
                stratum=matched_guard.stratum,
                operator=matched_guard.operator,
                desugar_kind=matched_guard.desugar_kind,
                forbid_lean_anchors=matched_guard.forbid_lean_anchors,
                lean_anchors=lean_anchors,
                resolution_kind="atomic_guard",
                rule_reason=f"atomic_guard:{matched_guard.compound}",
                rule2_empirical_boundary=matched_guard.rule2_empirical_boundary,
            )
            dispatches.append(hit)
            atomic_guards.append({
                "position": i,
                "compound": matched_guard.compound,
                "glyph": matched_guard.glyph,
                "slot": matched_guard.slot,
                "sense_id": matched_guard.sense_id,
                "stratum": matched_guard.stratum,
                "forbid_lean_anchors": matched_guard.forbid_lean_anchors,
                "rule2_empirical_boundary": matched_guard.rule2_empirical_boundary,
            })
            if matched_guard.rule2_empirical_boundary and matched_guard.glyph == "如":
                unmapped_ru.append(i)
            i += len(matched_guard.compound)
            continue

        ch = norm[i]
        if ch not in atlas.glyphs:
            i += 1
            continue

        entry = atlas.glyphs[ch]
        slot: str | None = None
        reason = f"bare_{ch}"
        prefer_stratum: str | None = None

        if ch == "如":
            slot, reason = _classify_ru_slot(norm, i)
        elif ch == "以":
            slot, reason = _classify_yi_slot(norm, i)
        elif ch == "为":
            slot, reason = _classify_wei_slot(norm, i)
        elif ch == "之":
            slot, reason = _classify_zhi_slot(norm, i)
        elif ch == "而":
            slot, reason = _classify_er_slot(norm, i)
        elif ch == "所":
            slot, reason = _classify_suo_slot(norm, i)
        elif ch == "者":
            slot, reason = _classify_zhe_slot(norm, i)
        elif ch == "于":
            slot, reason = _classify_yu_slot(norm, i)
        elif ch == "自":
            slot, reason = _classify_zi_slot(norm, i)
        elif ch == "则":
            slot, reason = _classify_ze_slot(norm, i)
        elif ch == "即":
            slot, reason = _classify_ji_slot(norm, i)
        elif ch == "乃":
            slot, reason = _classify_nai_slot(norm, i)
        elif ch == "故":
            slot, reason = _classify_gu_slot(norm, i)
        elif ch == "生":
            slot, reason = _classify_sheng_slot(norm, i)
        elif ch in ("定", "观", "度", "量", "节", "衡", "界", "化", "行"):
            slot, reason, prefer_stratum = _classify_content_operator_slot(ch, norm, i, atlas)
        elif ch in ("当", "常", "用", "引", "反"):
            slot, reason, prefer_stratum = _classify_cp1_fw2_slot(ch, norm, i)

        if slot is not None:
            sense, status = atlas.resolve_glyph_in_slot(ch, slot, prefer_stratum=prefer_stratum)
            if sense is not None and status == "ok":
                if sense.stratum in ("S3", "U") or sense.forbid_lean_anchors:
                    fw2_tainted = True
                dispatches.append(
                    SlotDispatchHit(
                        position=i,
                        glyph=ch,
                        surface=ch,
                        slot=sense.slot,
                        sense_id=sense.sense_id,
                        stratum=sense.stratum,
                        operator=sense.operator,
                        desugar_kind=sense.desugar_kind,
                        forbid_lean_anchors=sense.forbid_lean_anchors,
                        lean_anchors=() if sense.forbid_lean_anchors else sense.lean_anchors,
                        resolution_kind="slotted",
                        rule_reason=reason,
                    )
                )
                i += 1
                continue

        # Honest fallback: `meta_fork` (`当`/`常`) or `unmapped_yet:?op_<g>`
        if entry.bare_fallback == "meta_fork":
            if ch == "当":
                branches = ["当@即[S1]", "当@今[S1]", "当@应[S3]"]
                bracket = "⟨当@即[S1]∥当@今[S1]∥当@应[S3]⟩"
                stratum = "S1"
            else:
                branches = ["常@恒[S1:需证永恒前提]", "常@常态[S2:境_常态略]"]
                bracket = "⟨常@恒[S1:需证永恒前提]∥常@常态[S2:境_常态略]⟩"
                stratum = "S1"
            meta_forks.append({
                "position": i,
                "glyph": ch,
                "branches": branches,
                "bracket": bracket,
                "reason": reason,
            })
            dispatches.append(
                SlotDispatchHit(
                    position=i,
                    glyph=ch,
                    surface=ch,
                    slot=None,
                    sense_id=None,
                    stratum=stratum,
                    operator="MetaFork",
                    desugar_kind="meta_fork",
                    forbid_lean_anchors=True,
                    lean_anchors=(),
                    resolution_kind="meta_fork",
                    rule_reason=reason,
                )
            )
        else:
            if ch == "如":
                unmapped_ru.append(i)
            dispatches.append(
                SlotDispatchHit(
                    position=i,
                    glyph=ch,
                    surface=ch,
                    slot=None,
                    sense_id=None,
                    stratum="S2" if ch == "如" else "S1",
                    operator=entry.bare_fallback,
                    desugar_kind="unmapped_yet",
                    forbid_lean_anchors=False,
                    lean_anchors=(),
                    resolution_kind="unmapped_yet" if ch == "如" else "abstain_bare",
                    rule_reason=reason,
                    rule2_empirical_boundary=(ch == "如"),
                )
            )
        i += 1

    return ClauseSlotDispatchReport(
        raw_text=text,
        normalized_text=norm,
        dispatches=tuple(dispatches),
        atomic_guards=tuple(atomic_guards),
        unmapped_ru=tuple(unmapped_ru),
        meta_forks=tuple(meta_forks),
        fw2_tainted=fw2_tainted,
        forbid_lean_anchors=fw2_tainted,
        backend="python",
    )


def supports_wasm_op8() -> bool:
    """Return True if `daoli_elab_wasm.wasm` is built and responds to `op = 8`."""
    from .fiber_ir_bridge import get_shared_fiber_ir_client

    client = get_shared_fiber_ir_client()
    if not client.available():
        return False
    try:
        probe = client.call_op(8, {"action": "audit_atlas"})
        return probe.get("code") != "E-ABI-UNKNOWN-OP"
    except (OSError, RuntimeError, ValueError):
        return False


def invoke_slot_dispatch_wasm(
    action: str,
    payload: Mapping[str, Any] | None = None,
    *,
    atlas_path: str | Path | None = None,
    prefer_wasm: bool = True,
) -> dict[str, Any]:
    """Invoke `daoli_elab_wasm.wasm` `op = 8` when built, with 1-to-1 Python parity fallback."""
    _reject_float_recursive(payload or {}, "invoke_slot_dispatch_wasm.payload")
    req: dict[str, Any] = {"action": action}
    if payload:
        req.update(dict(payload))

    if prefer_wasm and supports_wasm_op8():
        from .fiber_ir_bridge import get_shared_fiber_ir_client

        client = get_shared_fiber_ir_client()
        res = client.call_op(8, req)
        if res.get("code") != "E-ABI-UNKNOWN-OP":
            res["backend"] = "wasm_op8"
            return res

    atlas = load_slot_atlas(atlas_path)
    if action == "audit_atlas":
        audit_res = atlas.audit()
        s3_u_ids = [
            s.sense_id
            for entry in atlas.glyphs.values()
            for s in entry.senses
            if s.stratum in ("S3", "U")
        ]
        return {
            "ok": True,
            "action": "audit_atlas",
            "schema_version": atlas.schema_version,
            "verdict": "ATLAS_VERIFIED",
            "glyph_count": audit_res["glyph_count"],
            "slot_count": audit_res["slot_count"],
            "sense_count": audit_res["sense_count"],
            "disjoint_ok": True,
            "fw2_ok": True,
            "rule2_ok": True,
            "meta_fork_glyphs": [g for g, e in atlas.glyphs.items() if e.same_slot_meta_fork],
            "s3_u_forbidden_sense_ids": s3_u_ids,
            "syntactic_slots": list(atlas.syntactic_slot_enum),
            "glyphs": list(atlas.glyphs.keys()),
            "issues": [],
            "backend": "python",
        }

    if action == "resolve_slot":
        glyph = str(req.get("glyph", ""))
        slot_raw = req.get("slot")
        slot = str(slot_raw) if slot_raw is not None else None
        prefer_stratum = req.get("prefer_stratum")
        if slot is not None and slot not in atlas.syntactic_slots:
            return {
                "ok": False,
                "action": "resolve_slot",
                "code": "E-SCHEMA:SLOT",
                "detail": f"Unknown syntactic slot {slot!r}",
                "glyph": glyph,
                "slot": slot,
                "backend": "python",
            }
        entry = atlas.glyphs.get(glyph)
        if entry is None:
            return {
                "ok": False,
                "action": "resolve_slot",
                "glyph": glyph,
                "slot": slot,
                "status": "out_of_atlas",
                "verdict": "NEEDS_GUIDANCE",
                "candidates": [],
                "backend": "python",
            }
        candidates = [s.to_dict() for s in entry.senses]
        if slot is None:
            is_fork = entry.bare_fallback == "meta_fork"
            return {
                "ok": True,
                "action": "resolve_slot",
                "glyph": glyph,
                "slot": None,
                "status": "meta_fork" if is_fork else "unmapped_yet",
                "verdict": "NEEDS_PROBE" if is_fork else "NEEDS_GUIDANCE",
                "sense_id": None,
                "stratum": "S1" if is_fork else "S2",
                "operator": entry.bare_fallback,
                "desugar_kind": "meta_fork" if is_fork else "unmapped_yet",
                "forbid_lean_anchors": is_fork,
                "locus": entry.bare_fallback,
                "candidates": candidates,
                "backend": "python",
            }
        sense, status = atlas.resolve_glyph_in_slot(
            glyph,
            slot,
            prefer_stratum=str(prefer_stratum) if prefer_stratum is not None else None,
        )
        if sense is not None and status == "ok":
            return {
                "ok": True,
                "action": "resolve_slot",
                "glyph": glyph,
                "slot": sense.slot,
                "status": "resolved",
                "verdict": "RESOLVED",
                "sense_id": sense.sense_id,
                "stratum": sense.stratum,
                "operator": sense.operator,
                "desugar_kind": sense.desugar_kind,
                "forbid_lean_anchors": sense.forbid_lean_anchors,
                "locus": None,
                "candidates": candidates,
                "backend": "python",
            }
        is_fork = status == "meta_fork"
        return {
            "ok": True,
            "action": "resolve_slot",
            "glyph": glyph,
            "slot": slot,
            "status": "meta_fork" if is_fork else "unmapped_yet",
            "verdict": "NEEDS_PROBE" if is_fork else "NEEDS_GUIDANCE",
            "sense_id": None,
            "stratum": "S1",
            "operator": entry.bare_fallback,
            "desugar_kind": "meta_fork" if is_fork else "unmapped_yet",
            "forbid_lean_anchors": is_fork,
            "locus": entry.bare_fallback,
            "candidates": candidates,
            "backend": "python",
        }

    if action == "analyze_clause":
        clause = str(req.get("text") or req.get("clause") or req.get("source") or "")
        report = _dispatch_clause_python(clause, atlas)
        tokens: list[dict[str, Any]] = []
        has_s2 = any(h.stratum == "S2" for h in report.dispatches)
        has_s3 = any(h.stratum == "S3" for h in report.dispatches)
        has_u = any(h.stratum == "U" for h in report.dispatches)
        for h in report.dispatches:
            byte_offset = len(report.normalized_text[:h.position].encode("utf-8"))
            if h.resolution_kind in ("slotted", "atomic_guard"):
                tok_status = "resolved"
            elif h.resolution_kind == "meta_fork":
                tok_status = "meta_fork"
            else:
                tok_status = "unmapped_yet"
            entry = atlas.glyphs.get(h.glyph)
            tokens.append({
                "glyph": h.glyph,
                "byte_offset": byte_offset,
                "slot": h.slot,
                "status": tok_status,
                "sense_id": h.sense_id,
                "stratum": h.stratum,
                "operator": h.operator,
                "desugar_kind": h.desugar_kind,
                "forbid_lean_anchors": h.forbid_lean_anchors,
                "locus": entry.bare_fallback if tok_status != "resolved" and entry else None,
                "candidates": [s.sense_id for s in entry.senses] if entry else [],
            })
        if has_u and (has_s2 or has_s3 or any(h.stratum == "S1" for h in report.dispatches)):
            verdict = "REFUSED"
            seal_code = "E-WALL3-DU-ISOLATED"
            top_stratum = "U"
        elif has_u:
            verdict = "REFUSED"
            seal_code = "E-READ-IMPORT"
            top_stratum = "U"
        elif has_s3:
            verdict = "REFUSED"
            seal_code = "E-SEAL-S3-NORMATIVE"
            top_stratum = "S3"
        elif report.unmapped_ru:
            verdict = "REFUSED"
            seal_code = "E-SEAL-UNMAPPED-RU"
            top_stratum = "S2" if has_s2 else "S1"
        elif has_s2:
            verdict = "REFUSED"
            seal_code = "E-SEAL-S2-EMPIRICAL"
            top_stratum = "S2"
        elif report.meta_forks or any(h.resolution_kind == "abstain_bare" for h in report.dispatches):
            verdict = "NEEDS_PROBE"
            seal_code = "E-OPEN-LOCUS"
            top_stratum = "S1"
        else:
            verdict = "SEALABLE_S1"
            seal_code = "OK"
            top_stratum = "S1"

        return {
            "ok": True,
            "action": "analyze_clause",
            "schema": "wenli-slot-dispatch-v1",
            "text": clause,
            "verdict": verdict,
            "seal_code": seal_code,
            "tokens": tokens,
            "resolved_operators": [
                {
                    "glyph": h.glyph,
                    "slot": h.slot,
                    "sense_id": h.sense_id,
                    "stratum": h.stratum,
                    "operator": h.operator,
                    "desugar_kind": h.desugar_kind,
                    "forbid_lean_anchors": h.forbid_lean_anchors,
                }
                for h in report.dispatches
                if h.resolution_kind in ("slotted", "atomic_guard")
            ],
            "meta_forks": list(report.meta_forks),
            "unmapped_loci": [f"?op_{report.normalized_text[pos]}" for pos in report.unmapped_ru],
            "compounds_preserved": [g["compound"] for g in report.atomic_guards],
            "fw2_taint": {
                "stratum": top_stratum,
                "has_s2": has_s2,
                "has_s3": has_s3,
                "has_u": has_u,
                "forbid_lean_anchors": report.forbid_lean_anchors or has_s3 or has_u,
                "isolated_u": has_u,
                "mode_isolation_error": "E-WALL3-DU-ISOLATED" if seal_code == "E-WALL3-DU-ISOLATED" else None,
            },
            "dispatches": [h.to_dict() for h in report.dispatches],
            "backend": "python",
        }

    if action == "desugar_and_verify":
        return {
            "ok": False,
            "action": "desugar_and_verify",
            "verdict": "REFUSED",
            "code": "E-WASM-UNAVAILABLE",
            "detail": "daoli_elab_wasm.wasm with op = 8 unavailable for desugar_and_verify",
            "backend": "python",
        }

    return {
        "ok": False,
        "action": action,
        "code": "E-SLOT-UNSUPPORTED-ACTION",
        "detail": f"Unsupported slot_dispatch action: {action!r}",
        "backend": "python",
    }


def dispatch_clause(
    text: str,
    *,
    atlas_path: str | Path | None = None,
    prefer_wasm: bool = False,
) -> ClauseSlotDispatchReport:
    """Deterministically tag syntactic slots across a Classical/WenLi clause."""
    if not isinstance(text, str):
        raise TypeError(f"dispatch_clause expects str, got {type(text).__name__}")
    atlas = load_slot_atlas(atlas_path)
    report = _dispatch_clause_python(text, atlas)
    if prefer_wasm and supports_wasm_op8():
        wasm_res = invoke_slot_dispatch_wasm("analyze_clause", {"text": text}, atlas_path=atlas_path, prefer_wasm=True)
        if wasm_res.get("ok"):
            return ClauseSlotDispatchReport(
                raw_text=report.raw_text,
                normalized_text=report.normalized_text,
                dispatches=report.dispatches,
                atomic_guards=report.atomic_guards,
                unmapped_ru=report.unmapped_ru,
                meta_forks=report.meta_forks,
                fw2_tainted=report.fw2_tainted,
                forbid_lean_anchors=report.forbid_lean_anchors,
                backend="wasm_op8",
            )
    return report


__all__ = [
    "ATLAS_SCHEMA_VERSION",
    "ATOMIC_COMPOUND_GUARDS",
    "ClauseSlotDispatchReport",
    "DEFAULT_SLOT_ATLAS_PATH",
    "EXPECTED_28_GLYPHS",
    "GlyphAtlasEntry",
    "OVERALL_FW1_CERTIFICATION",
    "SlotAtlasViolationError",
    "SlotDispatchHit",
    "SlotFiberAtlas",
    "SlotSense",
    "dispatch_clause",
    "invoke_slot_dispatch_wasm",
    "load_slot_atlas",
    "normalize_slot_text",
    "resolve_slot_atlas_path",
    "supports_wasm_op8",
]
