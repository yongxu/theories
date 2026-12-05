"""Classical Chinese structural reduction preprocessor & Firewall-2 dual-position watchlist.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert` statements, ZERO raw `float`s;
uses exact `int` arithmetic only).

Design principles:
1. ZERO hardcoded passage-ID lookup tables (`BF1`, `Unseen-16`, `BF3`, etc.).
2. P0 Firewall-2 (`(字, 位)`) dual-position watchlist over the 16 cross-stratum glyphs
   (`当 则 为 宜 应 勿 故 上 而 以 可 必 宁 微 诚 信 常`, with `诚/信` paired in the 16-slot
   table), including explicit 3-way disambiguation of `当` (`即` / `今` / `应`) while
   respecting signed-polarity meta-denials such as `非(若 律 则 愿)`.
3. P1-2 A-grade consensus classical reduction table (>= 35 equations `X -> Y` with exact
   `span_start`/`span_end` audit trace) plus B-grade disputed hypotheses (`弗`, `勿`)
   flagged with `evidence_grade="B_disputed"` and `counterexample_watch` without
   destructively rewriting disputed forms.
4. Non-destructive `O(n)` single-pass surface normalization and telemetry.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any


# ---------------------------------------------------------------------------
# Data Structures (Zero floats, -B -O safe)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ClassicalReductionRule:
    """Single-char or compound Classical Chinese reduction rule `source -> target`."""

    rule_id: str
    source: str
    target: str
    decomposition: str
    axis: str
    evidence_grade: str = "A_consensus"
    counterexample_watch: str = ""


@dataclass(frozen=True, slots=True)
class AppliedReduction:
    """Exact span and audit trace for a matched classical reduction or B-grade watch."""

    rule_id: str
    source: str
    target: str
    decomposition: str
    axis: str
    span_start: int
    span_end: int
    evidence_grade: str
    applied_to_surface: bool
    counterexample_watch: str = ""

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-safe, zero-float dictionary representation."""
        return {
            "rule_id": self.rule_id,
            "source": self.source,
            "target": self.target,
            "decomposition": self.decomposition,
            "axis": self.axis,
            "span_start": self.span_start,
            "span_end": self.span_end,
            "evidence_grade": self.evidence_grade,
            "applied_to_surface": self.applied_to_surface,
            "counterexample_watch": self.counterexample_watch,
        }


@dataclass(frozen=True, slots=True)
class FW2DualPositionEntry:
    """Firewall-2 dual-position specification for a cross-stratum glyph `(字, 位)`."""

    slot_index: int
    glyph: str
    in_existing_54_substrate: bool
    s1_role: str
    s3_role: str
    disambiguation_rule: str
    canonical_replacements: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class FW2DualPositionHazard:
    """Deterministic warning for an unguarded Stratum-1 -> Stratum-3 dual-position hazard."""

    glyph: str
    span_start: int
    span_end: int
    detected_role: str
    disambiguation: str
    context_snippet: str
    reason_zh: str
    guarded: bool = False

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-safe, zero-float dictionary representation."""
        return {
            "glyph": self.glyph,
            "span_start": self.span_start,
            "span_end": self.span_end,
            "detected_role": self.detected_role,
            "disambiguation": self.disambiguation,
            "context_snippet": self.context_snippet,
            "reason_zh": self.reason_zh,
            "guarded": self.guarded,
        }


@dataclass(frozen=True, slots=True)
class DangDisambiguation:
    """Three-way disambiguation (`即` / `今` / `应` / `未定`) for an occurrence of `当`."""

    span_start: int
    span_end: int
    sense_glyph: str
    sense_code: str
    context_snippet: str

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-safe dictionary representation."""
        return {
            "span_start": self.span_start,
            "span_end": self.span_end,
            "sense_glyph": self.sense_glyph,
            "sense_code": self.sense_code,
            "context_snippet": self.context_snippet,
        }


# ---------------------------------------------------------------------------
# P1-2: A-Grade Consensus Reduction Table (>=35) + B-Grade Disputed Rules
# ---------------------------------------------------------------------------

CLASSICAL_REDUCTION_RULES: tuple[ClassicalReductionRule, ...] = (
    # --- Compound A-grade consensus equations (len 3 and len 2) ---
    ClassicalReductionRule("CR-A-001", "而已矣", "耳矣", "耳+矣", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-002", "而已", "耳", "耳", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-003", "焉耳", "焉耳", "焉+耳", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-004", "云尔", "云尔", "云+尔", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-005", "矣夫", "矣夫", "矣+夫", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-006", "也哉", "也哉", "也+哉", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-007", "乎哉", "乎哉", "乎+哉", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-008", "也夫", "也夫", "也+夫", "复音合式·句末语力"),
    ClassicalReductionRule("CR-A-009", "非夫", "非夫", "非+夫", "复音合式·否定"),
    ClassicalReductionRule("CR-A-010", "乃若", "乃若", "乃+若", "复音合式·承转"),
    ClassicalReductionRule("CR-A-011", "苟非", "苟非", "苟+非", "复音合式·条件"),
    ClassicalReductionRule("CR-A-012", "假令", "假令", "假+令", "复音合式·条件"),
    ClassicalReductionRule("CR-A-013", "假使", "假使", "假+使", "复音合式·条件"),
    ClassicalReductionRule("CR-A-014", "庶几", "殆", "殆/几", "复音合式·模态"),
    ClassicalReductionRule("CR-A-015", "岂非", "岂非", "岂+非", "复音合式·反诘"),
    ClassicalReductionRule("CR-A-016", "无乃", "莫乃", "莫+乃", "复音合式·测度"),
    ClassicalReductionRule("CR-A-017", "得无", "得无", "得+无", "复音合式·测度"),
    ClassicalReductionRule("CR-A-018", "宁非", "宁非", "宁+非", "复音合式·反诘"),
    ClassicalReductionRule("CR-A-019", "况乎", "况乎", "况+乎", "复音合式·递进"),
    ClassicalReductionRule("CR-A-020", "是以", "以是", "以+是", "复音合式·因果"),
    ClassicalReductionRule("CR-A-021", "所以", "所以", "所+以", "复音合式·因果"),
    ClassicalReductionRule("CR-A-022", "何以", "何以", "何+以", "复音合式·探询"),
    ClassicalReductionRule("CR-A-023", "于是", "于是", "于+是", "复音合式·承接"),
    ClassicalReductionRule("CR-A-024", "从而", "从而", "从+而", "复音合式·承接"),
    ClassicalReductionRule("CR-A-025", "因而", "因而", "因+而", "复音合式·因果"),
    ClassicalReductionRule("CR-A-026", "进而", "进而", "进+而", "复音合式·递进"),
    ClassicalReductionRule("CR-A-027", "虽然", "虽然", "虽+然", "复音合式·让步"),
    ClassicalReductionRule("CR-A-028", "然而", "然而", "然+而", "复音合式·转折"),
    ClassicalReductionRule("CR-A-029", "否则", "否则", "否+则", "复音合式·条件"),
    ClassicalReductionRule("CR-A-030", "不然", "不然", "不+然", "复音合式·条件"),
    ClassicalReductionRule("CR-A-031", "除非", "除非", "除+非", "复音合式·例外"),
    # --- Single-char A-grade consensus fusion & variant equations ---
    ClassicalReductionRule("CR-A-032", "叵", "不可", "不+可", "轴二·存无与是非"),
    ClassicalReductionRule("CR-A-033", "盍", "何不", "何+不", "轴四·承转与脉络"),
    ClassicalReductionRule(
        "CR-A-034",
        "诸",
        "之于",
        "之+于",
        "轴一·指称与系属",
        counterexample_watch="多义提醒：句首/名词前作「众」时非「之+于」",
    ),
    ClassicalReductionRule("CR-A-035", "旃", "之焉", "之+焉", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-036", "靡", "无", "无", "轴二·存无与是非"),
    ClassicalReductionRule("CR-A-037", "罔", "无", "无", "轴二·存无与是非"),
    ClassicalReductionRule("CR-A-038", "蔑", "无", "无", "轴二·存无与是非"),
    ClassicalReductionRule("CR-A-039", "匪", "非", "非", "轴二·存无与是非"),
    ClassicalReductionRule("CR-A-040", "厥", "其", "其", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-041", "攸", "所", "所", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-042", "曷", "何", "何", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-043", "胡", "何", "何", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-044", "奚", "何", "何", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-045", "於", "于", "于", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-046", "毋", "勿", "勿", "轴二·存无与是非"),
    ClassicalReductionRule("CR-A-047", "兹", "此", "此", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-048", "伊", "彼", "彼", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-049", "寔", "是", "是", "轴一·指称与系属"),
    ClassicalReductionRule("CR-A-050", "爰", "于", "于", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-051", "聿", "乃", "乃", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-052", "粤", "于", "于", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-053", "暨", "与", "与", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-054", "迨", "及", "及", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-055", "迄", "至", "至", "轴三·际涉与向位"),
    ClassicalReductionRule("CR-A-056", "惟", "唯", "唯", "轴四·承转与脉络"),
    ClassicalReductionRule("CR-A-057", "佥", "皆", "皆", "轴五·周遍与分际"),
    ClassicalReductionRule("CR-A-058", "祗", "唯", "唯", "轴五·周遍与分际"),
    ClassicalReductionRule("CR-A-059", "祇", "唯", "唯", "轴五·周遍与分际"),
    ClassicalReductionRule("CR-A-060", "啻", "仅", "仅", "轴五·周遍与分际"),
    ClassicalReductionRule("CR-A-061", "遽", "忽", "忽", "轴七·时序与态变"),
    ClassicalReductionRule("CR-A-062", "讫", "终", "终", "轴七·时序与态变"),
    ClassicalReductionRule("CR-A-063", "逮", "及", "及", "轴七·时序与态变"),
    ClassicalReductionRule("CR-A-064", "曩", "昔", "昔", "轴七·时序与态变"),
    ClassicalReductionRule("CR-A-065", "渠", "岂", "岂", "轴九·气脉与断疑"),
    ClassicalReductionRule("CR-A-066", "耶", "乎", "乎", "轴九·气脉与断疑"),
    ClassicalReductionRule("CR-A-067", "邪", "乎", "乎", "轴九·气脉与断疑"),
    ClassicalReductionRule("CR-A-068", "咨", "嗟", "嗟", "轴九·气脉与断疑"),
    ClassicalReductionRule("CR-A-069", "俩", "两", "两", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-070", "叁", "三", "三", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-071", "伍", "五", "五", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-072", "陆", "六", "六", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-073", "柒", "七", "七", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-074", "捌", "八", "八", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-075", "玖", "九", "九", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-076", "拾", "十", "十", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-077", "佰", "百", "百", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-078", "仟", "千", "千", "轴八·计度与比拟"),
    ClassicalReductionRule("CR-A-079", "萬", "万", "万", "轴八·计度与比拟"),
    # --- B-grade disputed fusion hypotheses (never rewritten silently) ---
    ClassicalReductionRule(
        "CR-B-001",
        "弗",
        "不之",
        "不+之",
        "轴二·存无与是非",
        evidence_grade="B_disputed",
        counterexample_watch="带显性宾语即反例候选（丁声树合音说存在已知先秦反例）",
    ),
    ClassicalReductionRule(
        "CR-B-002",
        "勿",
        "毋之",
        "毋+之",
        "轴二·存无与是非",
        evidence_grade="B_disputed",
        counterexample_watch="带显性宾语或纯粹禁止模态（FW2 F）即反例候选",
    ),
)

A_CONSENSUS_COUNT: int = sum(
    1 for _r in CLASSICAL_REDUCTION_RULES if _r.evidence_grade == "A_consensus"
)
B_DISPUTED_COUNT: int = sum(
    1 for _r in CLASSICAL_REDUCTION_RULES if _r.evidence_grade == "B_disputed"
)

_RULES_BY_LEN: dict[int, dict[str, ClassicalReductionRule]] = {1: {}, 2: {}, 3: {}}
for _rule in CLASSICAL_REDUCTION_RULES:
    _RULES_BY_LEN[len(_rule.source)][_rule.source] = _rule

_RULES_LEN3 = _RULES_BY_LEN[3]
_RULES_LEN2 = _RULES_BY_LEN[2]
_RULES_LEN1 = _RULES_BY_LEN[1]


# ---------------------------------------------------------------------------
# P0-1: 16-Slot (17-Glyph) Firewall-2 Dual-Position Watchlist & Registry
# ---------------------------------------------------------------------------

FW2_WATCHLIST_STRING: str = "当 则 为 宜 应 勿 故 上 而 以 可 必 宁 微 诚 信 常"
FW2_DUAL_POSITION_WATCHLIST: tuple[str, ...] = tuple(FW2_WATCHLIST_STRING.split())
NORMATIVE_MODALS_FW2: tuple[str, ...] = ("勿", "应", "宜", "欲", "敢")

DANG_THREE_WAY_SENSES: dict[str, str] = {
    "即": "S1_BICONDITIONAL_IFF",
    "今": "S1_TEMPORAL_NOW",
    "应": "S3_NORMATIVE_OUGHT",
}

FW2_DUAL_POSITION_ENTRIES: tuple[FW2DualPositionEntry, ...] = (
    FW2DualPositionEntry(
        1,
        "当",
        True,
        "即(↔ 当且仅当) / 今(now 当际·当下) / 结构相值(当牛非马)",
        "应(FW2 O 应当·当为·当防·当撤)",
        "三义严格拆位：当且仅当/相当→即；当际/当下/当前/当时→今；当为/当防/当撤/应当→应(FW2 O)",
        ("即", "今", "应"),
    ),
    FW2DualPositionEntry(
        2,
        "则",
        True,
        "条件蕴涵或演化后件(→ 若…则… / 穷则变)",
        "规范准则或从实然推应然之桥(则当 / 则应 / 则宜 / 准则)",
        "仅作 S1→S1 蕴涵或条件连接；跨入 S3 须标定『则当/则应/则宜』为 FW2 边界",
        ("乃", "应"),
    ),
    FW2DualPositionEntry(
        3,
        "为",
        True,
        "结构系联、构成或相变(谓之 / 化为 / 止戈为武)",
        "目的性/规范性『以为善 / 当为 / 为准则』",
        "S1 仅表构成/谓述；若后接规范评价或『以…为善/义/法』则触发 FW2 检查",
        ("是", "行"),
    ),
    FW2DualPositionEntry(
        4,
        "宜",
        False,
        "S1 禁用（仅作为 ParamIndep 外部评价参量槽）",
        "规范合宜性(宜 / 所宜 / 皆宜)",
        "严禁混入 S1 动力学前提；与 S1 前提连用而无元否护栏即判定 FW2 越界",
        ("宜",),
    ),
    FW2DualPositionEntry(
        5,
        "应",
        False,
        "对应或因果响应(对应 / 相应 / 反应)",
        "道义义务算子 O(应当 / 应予 / 应遵循)",
        "区分『对应/相应/反应』(S1) 与『应当/理应/应为』(S3 FW2 O)",
        ("应",),
    ),
    FW2DualPositionEntry(
        6,
        "勿",
        False,
        "无纯 S1 义（B 级假说：毋之）",
        "道义禁止算子 F(勿 / 切勿 / 勿以)",
        "归入 FW2 规范模态隔离槽；在 S1 推论中无护栏出现即触发警示",
        ("勿",),
    ),
    FW2DualPositionEntry(
        7,
        "故",
        True,
        "因果或推论理由(故 / 因故 / 缘故)",
        "从实然理由直接跨推规范义务(故当 / 故应 / 故宜)",
        "检查『故』后是否直接引入 S3 义务词且无『并不推出』元否护栏",
        ("因",),
    ),
    FW2DualPositionEntry(
        8,
        "上",
        True,
        "序关系或拓扑上位(上限 / 上界 / 上兵 / 形而上)",
        "价值至上或伦理优位(至上 / 为上 / 道德至上)",
        "区分序极/拓扑位序(S1) 与价值至上断言(S3)",
        ("高",),
    ),
    FW2DualPositionEntry(
        9,
        "而",
        True,
        "序列复合、并列或转折(化而裁之 / 然而 / 从而)",
        "暗度陈仓之『因实然而应当』转折桥(…而当为 / …而应当)",
        "检查『而』连接 S1 动力学主句与 S3 规范谓词时是否缺失元否护栏",
        ("且",),
    ),
    FW2DualPositionEntry(
        10,
        "以",
        True,
        "工具、凭借或边界判据(以久也 / 以此 / 可以 / 所以)",
        "规范准则或目的评价(以…为善 / 以…为义 / 以…为准则)",
        "区分工具因依(S1) 与规范评价标准(S3)",
        ("用", "依"),
    ),
    FW2DualPositionEntry(
        11,
        "可",
        True,
        "动力学可达性或可撤回模态 ◇(可撤 / 可返 / 可逆 / 可行)",
        "道义许可算子 P(可奉为 / 尽可 / 可为法)",
        "区分结构可达/可撤(S1/S2) 与规范许可(S3)",
        ("能",),
    ),
    FW2DualPositionEntry(
        12,
        "必",
        True,
        "模态必然性或结构不变量 □(必然 / 必定 / 必要)",
        "规范强制义务(必当 / 必应 / 必须奉为 / 必须遵循)",
        "区分不变量必然(S1/S2) 与规范服从义务(S3)",
        ("固", "须"),
    ),
    FW2DualPositionEntry(
        13,
        "宁",
        False,
        "反事实权衡比较(与其…宁… / 宁可)",
        "伦理牺牲与价值抉择(宁死不… / 宁为…)",
        "权衡算子在无规范词时属 S1/S2 比较；带道德牺牲靶标属 S3",
        ("宁",),
    ),
    FW2DualPositionEntry(
        14,
        "微",
        False,
        "反事实『若无』或微小扰动(微…则… / 微观 / 细微)",
        "规范微瑕或微言大义评价(微瑕 / 微言大义)",
        "区分微扰/反事实否定(S1) 与价值评判(S3)",
        ("殆", "若非"),
    ),
    FW2DualPositionEntry(
        15,
        "诚",
        False,
        "条件/让步真值假设『诚然 / 诚如 / 诚能』",
        "伦理诚德(诚意 / 至诚 / 诚信)",
        "与『信』同组防漂移：区分让步假设(S1) 与道德诚德(S3)",
        ("苟", "实"),
    ),
    FW2DualPositionEntry(
        15,
        "信",
        False,
        "贝叶斯置信度或信道信号(信道 / 信号 / 置信 / 确信)",
        "契约信义德目(立信 / 守信 / 诚信 / 无信不立)",
        "区分信道/置信(S1/S2) 与规范德目『信义』(S3)",
        ("置信",),
    ),
    FW2DualPositionEntry(
        16,
        "常",
        False,
        "时间定态、常量或不变量(常态 / 常量 / 常数 / 非常道)",
        "永恒伦理常道/纲常义务(五常 / 恒常义务 / 常理当守)",
        "区分稳态不变(S1) 与规范常道(S3)",
        ("永", "恒"),
    ),
)

FW2_DUAL_POSITION_BY_GLYPH: dict[str, FW2DualPositionEntry] = {
    entry.glyph: entry for entry in FW2_DUAL_POSITION_ENTRIES
}


# ---------------------------------------------------------------------------
# Dang 3-Way Disambiguation & FW2 Hazard Detector (O(n) Single-Pass)
# ---------------------------------------------------------------------------

_DANG_NOW_WORDS: tuple[str, ...] = (
    "当际",
    "当下",
    "当前",
    "当时",
    "当代",
    "当日",
    "当今",
    "当年",
    "当世",
    "当场",
    "当刻",
)
_DANG_IFF_WORDS: tuple[str, ...] = (
    "当且仅当",
    "相当",
    "充当",
    "担当",
    "正当性",
    "恰当",
    "妥当",
    "当牛",
    "当作",
    "当成",
)
_DANG_OUGHT_FOLLOWERS: frozenset[str] = frozenset(
    "为防撤行守止禁避立弃从遵奉取舍慎敬"
)
_DANG_OUGHT_MODAL_PREFIXES: frozenset[str] = frozenset("应理自必")
_DANG_OUGHT_CLAUSE_PREFIXES: frozenset[str] = frozenset("则故诚")

_RE_SENTENCE_SPLIT = re.compile(r"[^。！？；\n]+[。！？；\n]?")

_RE_META_DENIAL = re.compile(
    r"(?:"
    r"非\s*[（(]\s*若[^)）]+则[^)）]+[)）]|"
    r"并非\s*若[^，。；！？]+则|"
    r"并不推出|并不蕴涵|不蕴涵|不能推出|推不出|不构成.*?(?:义务|应然|规范)|"
    r"独立于动力学|没有预定的价值方向|不能简单定义为|"
    r"not\s*\(\s*if\b[^)]+\)|"
    r"does\s+not\s+entail|never\s+entails?|cannot\s+entail|do\s+not\s+imply|"
    r"cannot\s+be\s+derived\s+from|independent\s+of\s+dynamics"
    r")",
    re.IGNORECASE,
)

_RE_S1_DYNAMICS_CUE = re.compile(
    r"(?:"
    r"动力学|演化|选择|筛选|竞争|适应度|优胜劣汰|稳态|收敛|复制|"
    r"涨落|算力|效率|自然律|物理律|机械律|因果律|分布律|势能|占优|存亡之势|"
    r"selection\s+(?:dynamics|pressure|filter)|replicator|fitness|long-?run\s+growth|"
    r"optimization\s+(?:loop|dynamics|criterion)|converges?\s+to"
    r")",
    re.IGNORECASE,
)

_RE_S3_NORMATIVE_BRIDGE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "则",
        re.compile(
            r"则\s*(?:当|应|应当|理应|宜|勿|必须(?:奉为|采纳|遵循|服从)|必当|必应|可为法|为上|为善|为义|构成(?:伦理|道德)?义务)"
        ),
    ),
    (
        "故",
        re.compile(
            r"故\s*(?:当|应|应当|理应|宜|勿|必当|必应|必须(?:奉为|采纳|遵循|服从)|可(?:奉为|为法)|以[^\s，。；！？]{1,8}为(?:上|善|义|准则))"
        ),
    ),
    (
        "而",
        re.compile(
            r"而\s*(?:当|应|应当|理应|宜|勿|必当|必应|必须(?:奉为|采纳|遵循|服从)|可为法)"
        ),
    ),
    (
        "以",
        re.compile(
            r"以[^\s，。；！？]{1,10}为(?:至上|上策|准则|伦理|善|义|天下法)"
        ),
    ),
    (
        "宜",
        re.compile(
            r"(?:宜乎|实宜|所宜|尤宜|皆宜|宜(?:奉|遵|守|行|防|禁|采纳|服从))"
        ),
    ),
    (
        "应",
        re.compile(
            r"(?:应当|理应|应予|应为|应采纳|应遵循|应服从|应奉为|应受)"
        ),
    ),
    (
        "勿",
        re.compile(
            r"(?:切勿|请勿|勿以|勿为|勿忘|勿违|勿逆|勿施)"
        ),
    ),
    (
        "必",
        re.compile(
            r"(?:必当|必应|必须(?:奉为|采纳|遵循|服从)|必宜)"
        ),
    ),
    (
        "可",
        re.compile(
            r"(?:可奉为|可为法|可作(?:伦理|道德)?准则|尽可奉行)"
        ),
    ),
    (
        "为",
        re.compile(
            r"(?:当为|以为善|以为义|为天下法|为伦理准则|为道德至上|为上)"
        ),
    ),
    (
        "上",
        re.compile(
            r"(?:为上|至上|道德至上|伦理至上)"
        ),
    ),
    (
        "宁",
        re.compile(
            r"(?:宁死不|宁舍生|宁为玉碎|宁弃.*?(?:而|以)求(?:义|仁|善))"
        ),
    ),
    (
        "微",
        re.compile(
            r"(?:微言大义|微损而当|微瑕亦宜)"
        ),
    ),
    (
        "诚",
        re.compile(
            r"(?:诚如是则(?:应|宜|必当)|至诚之道|诚意正心)"
        ),
    ),
    (
        "信",
        re.compile(
            r"(?:立信|守信|无信不立|信义为本)"
        ),
    ),
    (
        "常",
        re.compile(
            r"(?:五常|恒常义务|常理当守|常道不可违)"
        ),
    ),
)

_RE_STANDALONE_NEG_GUARD = re.compile(
    r"(?:绝不|永不|不可|不得|并非|并不|不以|切忌|禁止|严禁|推不出|不能推出)\s*[^，。；！？]{0,10}$"
)


def _disambiguate_dang_at(text: str, pos: int) -> tuple[str, str]:
    """Classify a single `当` occurrence at `pos` into `(sense_glyph, sense_code)` in O(1)."""
    n = len(text)
    if text.startswith("当且仅当", pos) or (pos >= 3 and text.startswith("当且仅当", pos - 3)):
        return "即", DANG_THREE_WAY_SENSES["即"]

    if pos > 0 and text[pos - 1] in _DANG_OUGHT_MODAL_PREFIXES:
        return "应", DANG_THREE_WAY_SENSES["应"]

    left = text[max(0, pos - 2) : min(n, pos + 3)]
    right2 = text[pos : min(n, pos + 2)]
    right3 = text[pos : min(n, pos + 3)]

    for kw in _DANG_NOW_WORDS:
        if right2 == kw or right3 == kw:
            return "今", DANG_THREE_WAY_SENSES["今"]

    for kw in _DANG_IFF_WORDS:
        if kw in left or right2 == kw or right3 == kw:
            return "即", DANG_THREE_WAY_SENSES["即"]

    if pos + 1 < n and text[pos + 1] in _DANG_OUGHT_FOLLOWERS:
        return "应", DANG_THREE_WAY_SENSES["应"]

    if pos > 0 and text[pos - 1] in _DANG_OUGHT_CLAUSE_PREFIXES:
        return "应", DANG_THREE_WAY_SENSES["应"]

    return "未定", "AMBIGUOUS_DANG"


def disambiguate_dang(text: str) -> list[DangDisambiguation]:
    """Return 3-way disambiguation (`即` / `今` / `应`) for every `当` in `text` in O(n)."""
    results: list[DangDisambiguation] = []
    n = len(text)
    for idx, ch in enumerate(text):
        if ch != "当":
            continue
        sense_glyph, sense_code = _disambiguate_dang_at(text, idx)
        snippet = text[max(0, idx - 6) : min(n, idx + 8)]
        results.append(
            DangDisambiguation(
                span_start=idx,
                span_end=idx + 1,
                sense_glyph=sense_glyph,
                sense_code=sense_code,
                context_snippet=snippet,
            )
        )
    return results


def detect_fw2_dual_position_hazards(text: str) -> list[FW2DualPositionHazard]:
    """Detect unguarded Firewall-2 dual-position S1->S3 slippage in `text` (O(n) single pass).

    Respects signed-polarity meta-denials (e.g. `非(若 律 则 愿)`, `并不推出`,
    `does not entail`, `independent of dynamics`), returning zero unguarded hazards
    for guarded meta-denials.
    """
    hazards: list[FW2DualPositionHazard] = []
    if not text:
        return hazards

    seen_spans: set[tuple[int, int, str]] = set()
    for sent_m in _RE_SENTENCE_SPLIT.finditer(text):
        sent = sent_m.group(0)
        sent_start = sent_m.start()
        if not sent.strip():
            continue

        # Signed-polarity meta-denials cleanly guard the entire sentence scope.
        if _RE_META_DENIAL.search(sent):
            continue

        has_s1_dynamics = bool(_RE_S1_DYNAMICS_CUE.search(sent))

        # 1. Explicit 3-way check on `当`: flag `当[应]` (FW2 O) when unguarded.
        for rel_idx, ch in enumerate(sent):
            if ch != "当":
                continue
            abs_idx = sent_start + rel_idx
            sense_glyph, sense_code = _disambiguate_dang_at(text, abs_idx)
            if sense_glyph != "应":
                continue
            prefix = sent[max(0, rel_idx - 8) : rel_idx]
            if _RE_STANDALONE_NEG_GUARD.search(prefix):
                continue
            # Avoid false positive on purely modern descriptive uses of `应当` when no S1 dynamics
            # and no normative target is present; flag whenever S1 dynamics exists OR `当+verb`
            # (`当为/当防/当撤/当行/当守/当止/当禁`) leaks FW2 O inside S1-capable glyph `当`.
            is_bare_dang_modal = (
                abs_idx + 1 < len(text) and text[abs_idx + 1] in _DANG_OUGHT_FOLLOWERS
            ) or (abs_idx > 0 and text[abs_idx - 1] in frozenset("理自必则故诚"))
            if has_s1_dynamics or is_bare_dang_modal:
                span_key = (abs_idx, abs_idx + 1, "当")
                if span_key not in seen_spans:
                    seen_spans.add(span_key)
                    snippet = text[max(0, abs_idx - 6) : min(len(text), abs_idx + 10)]
                    hazards.append(
                        FW2DualPositionHazard(
                            glyph="当",
                            span_start=abs_idx,
                            span_end=abs_idx + 1,
                            detected_role="S3_normative_slippage" if has_s1_dynamics else "unguarded_FW2_O",
                            disambiguation=f"应({sense_code})",
                            context_snippet=snippet,
                            reason_zh=(
                                "双面字『当』在此呈规范义务义『应』(FW2 O)，"
                                "须拆位明示为『应』或以防火墙二元否隔离实然前提。"
                            ),
                            guarded=False,
                        )
                    )

        # 2. Cross-watchlist S1 -> S3 slippage check when S1 dynamics cue is present.
        if not has_s1_dynamics:
            continue

        for glyph, pat in _RE_S3_NORMATIVE_BRIDGE_PATTERNS:
            for m in pat.finditer(sent):
                abs_s = sent_start + m.start()
                abs_e = sent_start + m.end()
                prefix = sent[max(0, m.start() - 10) : m.start()]
                if _RE_STANDALONE_NEG_GUARD.search(prefix):
                    continue
                # Avoid duplicate report if `当` was already caught on the same character.
                glyph_offset = m.group(0).find(glyph)
                g_start = abs_s + (glyph_offset if glyph_offset >= 0 else 0)
                g_end = g_start + 1
                span_key = (g_start, g_end, glyph)
                if span_key in seen_spans:
                    continue
                seen_spans.add(span_key)
                entry = FW2_DUAL_POSITION_BY_GLYPH[glyph]
                snippet = text[max(0, abs_s - 6) : min(len(text), abs_e + 6)]
                hazards.append(
                    FW2DualPositionHazard(
                        glyph=glyph,
                        span_start=g_start,
                        span_end=g_end,
                        detected_role="S1_to_S3_slippage",
                        disambiguation=f"{entry.s1_role} -> {entry.s3_role}",
                        context_snippet=snippet,
                        reason_zh=(
                            f"检测到双面字『{glyph}』在第一层动力学语境中无护栏滑向第三层规范断言（{entry.disambiguation_rule}）。"
                        ),
                        guarded=False,
                    )
                )

    hazards.sort(key=lambda h: (h.span_start, h.span_end, h.glyph))
    return hazards


# ---------------------------------------------------------------------------
# Non-Destructive O(n) Single-Pass Surface Normalizer & Telemetry
# ---------------------------------------------------------------------------


def normalize_classical_surface(
    text: str,
) -> tuple[str, list[AppliedReduction], list[FW2DualPositionHazard]]:
    """Apply A-grade classical reductions non-destructively and detect FW2 hazards in O(n).

    Returns `(normalized_text, applied_reductions, fw2_hazards)`:
    - `normalized_text`: surface string with A-grade consensus equations applied;
      B-grade disputed rules (`弗`, `勿`) are NOT rewritten on surface, keeping raw form intact.
    - `applied_reductions`: exact span/audit list covering both `A_consensus` and `B_disputed`.
    - `fw2_hazards`: deterministic Firewall-2 dual-position hazard list from `text`.
    """
    n = len(text)
    out_chunks: list[str] = []
    applied_reductions: list[AppliedReduction] = []

    i = 0
    while i < n:
        matched_rule: ClassicalReductionRule | None = None
        if i + 3 <= n:
            matched_rule = _RULES_LEN3.get(text[i : i + 3])
        if matched_rule is None and i + 2 <= n:
            matched_rule = _RULES_LEN2.get(text[i : i + 2])
        if matched_rule is None:
            cand = _RULES_LEN1.get(text[i])
            if cand is not None:
                # Preserve Zhuangzi lexicalized binome `罔两` without mis-reducing `罔` -> `无`.
                if cand.source == "罔" and i + 1 < n and text[i + 1] == "两":
                    matched_rule = None
                else:
                    matched_rule = cand

        if matched_rule is None:
            out_chunks.append(text[i])
            i += 1
            continue

        span_end = i + len(matched_rule.source)
        is_a = matched_rule.evidence_grade == "A_consensus"
        if is_a:
            out_chunks.append(matched_rule.target)
        else:
            out_chunks.append(matched_rule.source)

        applied_reductions.append(
            AppliedReduction(
                rule_id=matched_rule.rule_id,
                source=matched_rule.source,
                target=matched_rule.target,
                decomposition=matched_rule.decomposition,
                axis=matched_rule.axis,
                span_start=i,
                span_end=span_end,
                evidence_grade=matched_rule.evidence_grade,
                applied_to_surface=is_a,
                counterexample_watch=matched_rule.counterexample_watch,
            )
        )
        i = span_end

    normalized_text = "".join(out_chunks)
    fw2_hazards = detect_fw2_dual_position_hazards(text)
    return normalized_text, applied_reductions, fw2_hazards


def compute_classical_substrate_telemetry(text: str) -> dict[str, Any]:
    """Compute exact zero-float `O(n)` single-pass telemetry for classical substrate analysis."""
    normalized_text, applied_reductions, fw2_hazards = normalize_classical_surface(text)
    a_count = sum(1 for r in applied_reductions if r.evidence_grade == "A_consensus")
    b_count = sum(1 for r in applied_reductions if r.evidence_grade == "B_disputed")
    dang_senses = disambiguate_dang(text)
    char_count = len(text)
    step_cost = char_count + (2 * len(applied_reductions)) + (3 * len(fw2_hazards))
    return {
        "complexity_class": "O(n)_LINEAR_SINGLE_PASS",
        "zero_floats": True,
        "char_count": char_count,
        "normalized_char_count": len(normalized_text),
        "a_consensus_table_size": A_CONSENSUS_COUNT,
        "b_disputed_table_size": B_DISPUTED_COUNT,
        "watchlist_size": len(FW2_DUAL_POSITION_WATCHLIST),
        "reduction_count": len(applied_reductions),
        "a_consensus_reductions": a_count,
        "b_disputed_flags": b_count,
        "fw2_hazard_count": len(fw2_hazards),
        "dang_disambiguation_count": len(dang_senses),
        "step_cost_estimate": step_cost,
        "normalized_text": normalized_text,
        "classical_reductions": [r.to_dict() for r in applied_reductions],
        "fw2_dual_position_warnings": [h.to_dict() for h in fw2_hazards],
        "dang_senses": [d.to_dict() for d in dang_senses],
    }


__all__ = [
    "A_CONSENSUS_COUNT",
    "AppliedReduction",
    "B_DISPUTED_COUNT",
    "CLASSICAL_REDUCTION_RULES",
    "ClassicalReductionRule",
    "DANG_THREE_WAY_SENSES",
    "DangDisambiguation",
    "FW2DualPositionEntry",
    "FW2DualPositionHazard",
    "FW2_DUAL_POSITION_BY_GLYPH",
    "FW2_DUAL_POSITION_ENTRIES",
    "FW2_DUAL_POSITION_WATCHLIST",
    "FW2_WATCHLIST_STRING",
    "NORMATIVE_MODALS_FW2",
    "compute_classical_substrate_telemetry",
    "detect_fw2_dual_position_hazards",
    "disambiguate_dang",
    "normalize_classical_surface",
]
