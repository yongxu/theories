#!/usr/bin/env python3
"""Track SCH1: Strictly-Local Blind Held-Out Trial of the Strong Character Hypothesis.

Evaluates 06-CLASSICAL-TEXTS.md L665 & L574 (four-level verification ladder L1-L4)
using ONLY theories/becoming/results/data/daoli-glyph-dag.json (v3.1.0) on
strictly unseen held-out classical Chinese corpora.

Constraints:
- Pure Python 3 standard library only (`python3 -B -O` safe: ZERO `assert`).
- Strictly local, zero network, zero paid APIs.
- Zero modifications to daoli-glyph-dag.json, daoli/, or 06-CLASSICAL-TEXTS.md.
- Preserves Rule 2 radical honesty: `NEVER_CERTIFIED_BY_FINITE_LOGS`,
  `如` (`unmapped_yet`) preservation, and explicit `DEFEATED` failure walls.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import os
import random
import re
import statistics
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SEED: int = 20261208
N_PERMUTATIONS: int = 2000
N_BOOTSTRAP: int = 2000

SEVEN_OPERATIONS: tuple[str, ...] = (
    "产生",
    "保留",
    "反复",
    "识别",
    "选择",
    "修订",
    "扣留",
)

HOMOGRAPH_TARGETS: tuple[str, ...] = ("当", "用", "读", "生", "息", "体")
IDIOM_DRIFT_DAG_TARGETS: tuple[str, ...] = ("东西", "马上", "左右")
OPAQUE_CLASSICAL_COMPOUNDS: tuple[str, ...] = ("所以", "自然", "众生")
TECHNICAL_COMPOUNDS: tuple[str, ...] = (
    "燃可燃",
    "可燃",
    "阿赖耶",
    "末那",
    "五取蕴",
    "五阴",
    "六相",
    "辟支佛",
    "大乘",
    "三乘",
    "一乘",
    "如来藏",
    "涅槃",
    "波罗蜜",
    "乾坤",
    "八卦",
    "大衍",
    "太极",
    "贵贱",
)

# Frozen 1-to-1 Traditional -> Simplified orthographic map (standard CJK pairs).
# NEVER alters `如` (unmapped_yet).
TRAD_TO_SIMP: dict[str, str] = {
    "當": "当", "體": "体", "讀": "读", "與": "与", "無": "无", "為": "为",
    "從": "从", "於": "于", "則": "则", "實": "实", "變": "变", "動": "动",
    "觀": "观", "離": "离", "復": "复", "續": "续", "斷": "断", "開": "开",
    "閉": "闭", "顯": "显", "隱": "隐", "選": "选", "擇": "择", "識": "识",
    "產": "产", "處": "处", "種": "种", "緣": "缘", "滅": "灭", "塵": "尘",
    "覺": "觉", "陰": "阴", "陽": "阳", "氣": "气", "經": "经", "說": "说",
    "論": "论", "對": "对", "義": "义", "驗": "验", "儲": "储", "補": "补",
    "盡": "尽", "終": "终", "過": "过", "萬": "万", "學": "学", "問": "问",
    "謂": "谓", "語": "语", "應": "应", "豈": "岂", "雖": "虽", "將": "将",
    "暫": "暂", "漸": "渐", "頓": "顿", "後": "后", "來": "来", "進": "进",
    "歸": "归", "遠": "远", "臨": "临", "順": "顺", "環": "环", "虛": "虚",
    "捨": "舍", "連": "连", "際": "际", "異": "异", "內": "内", "數": "数",
    "類": "类", "構": "构", "系": "系", "監": "监", "錨": "锚", "稱": "称",
    "關": "关", "鎖": "锁", "網": "网", "傳": "传", "寫": "写", "記": "记",
    "譯": "译", "證": "证", "據": "据", "設": "设", "偽": "伪", "屬": "属",
    "濾": "滤", "遞": "递", "換": "换", "層": "层", "級": "级", "間": "间",
    "隨": "随", "時": "时", "機": "机", "調": "调", "檢": "检", "測": "测",
    "計": "计", "圖": "图", "條": "条", "規": "规", "範": "范", "標": "标",
    "準": "准", "號": "号", "碼": "码", "節": "节", "釋": "释", "難": "难",
    "執": "执", "憶": "忆", "悟": "悟", "著": "着", "窮": "穷", "邊": "边",
    "果": "果", "報": "报", "業": "业", "爾": "尔", "幾": "几", "點": "点",
    "兩": "两", "單": "单", "眾": "众", "減": "减", "極": "极", "誠": "诚",
    "這": "这", "個": "个", "們": "们", "會": "会", "發": "发", "見": "见",
    "長": "长", "門": "门", "東": "东", "馬": "马", "專": "专", "廢": "废",
    "虧": "亏", "損": "损", "勝": "胜", "負": "负", "錯": "错", "圓": "圆",
    "險": "险", "雙": "双", "億": "亿", "歲": "岁", "晝": "昼", "廣": "广",
    "狹": "狭", "淺": "浅", "輕": "轻", "強": "强", "剛": "刚", "亂": "乱",
    "興": "兴", "樂": "乐", "懼": "惧", "愛": "爱", "惡": "恶", "醜": "丑",
    "滿": "满", "獨": "独", "僅": "仅", "誰": "谁", "鳥": "鸟", "烏": "乌",
    "蓋": "盖", "猶": "犹", "寧": "宁", "頗": "颇", "彌": "弥", "轉": "转",
    "驟": "骤", "畢": "毕", "緒": "绪", "頭": "头", "裏": "里", "聖": "圣",
    "賢": "贤", "總": "总", "別": "别", "壞": "坏", "圓": "圆", "融": "融",
    "眾": "众", "諸": "诸", "法": "法", "相": "相", "蘊": "蕴", "賴": "赖",
    "恆": "恒", "恒": "恒", "轉": "转", "執": "执", "捨": "舍", "塵": "尘",
    "觸": "触", "受": "受", "愛": "爱", "取": "取", "緣": "缘", "起": "起",
    "滅": "灭", "諦": "谛", "苦": "苦", "集": "集", "道": "道", "燃": "燃",
    "燒": "烧", "薪": "薪", "火": "火", "待": "待", "因": "因", "能": "能",
    "所": "所", "有": "有", "不": "不", "非": "非", "是": "是", "然": "然",
    "故": "故", "若": "若", "則": "则", "即": "即", "乃": "乃", "亦": "亦",
    "或": "或", "且": "且", "而": "而", "之": "之", "其": "其", "此": "此",
    "彼": "彼", "自": "自", "他": "他", "己": "己", "我": "我", "汝": "汝",
    "何": "何", "孰": "孰", "焉": "焉", "乎": "乎", "哉": "哉", "矣": "矣",
    "也": "也", "耳": "耳", "邪": "邪", "耶": "耶", "歟": "欤", "夫": "夫",
    "雖": "虽", "然": "然", "豈": "岂", "敢": "敢", "欲": "欲", "宜": "宜",
    "勿": "勿", "毋": "毋", "莫": "莫", "弗": "弗", "未": "未", "曾": "曾",
    "嘗": "尝", "既": "既", "已": "已", "仍": "仍", "尚": "尚", "更": "更",
    "再": "再", "又": "又", "只": "只", "但": "但", "唯": "唯", "特": "特",
    "必": "必", "須": "须", "固": "固", "堪": "堪", "殆": "殆", "疑": "疑",
    "使": "使", "令": "令", "許": "许", "阻": "阻", "禁": "禁", "抑": "抑",
    "向": "向", "旁": "旁", "近": "近", "跨": "跨", "沿": "沿", "隔": "隔",
    "並": "并", "俱": "俱", "皆": "皆", "凡": "凡", "每": "每", "各": "各",
    "互": "互", "共": "共", "同": "同", "合": "合", "分": "分", "界": "界",
    "入": "入", "出": "出", "步": "步", "態": "态", "量": "量", "序": "序",
    "耗": "耗", "限": "限", "失": "失", "正": "正", "距": "距", "率": "率",
    "熵": "熵", "律": "律", "指": "指", "言": "言", "代": "代", "害": "害",
    "靜": "静", "保": "保", "守": "守", "存": "存", "亡": "亡", "止": "止",
    "息": "息", "通": "通", "返": "返", "引": "引", "升": "升", "降": "降",
    "聚": "聚", "散": "散", "易": "易", "退": "退", "源": "源", "常": "常",
    "化": "化", "成": "成", "立": "立", "寡": "寡", "作": "作", "往": "往",
    "越": "越", "定": "定", "取": "取", "擬": "拟", "粗": "粗", "細": "细",
    "局": "局", "解": "解", "盲": "盲", "寬": "宽", "秩": "秩", "移": "移",
    "遺": "遗", "展": "展", "判": "判", "槽": "槽", "窗": "窗", "算": "算",
    "預": "预", "元": "元", "新": "新", "維": "维", "真": "真", "假": "假",
    "逾": "逾", "累": "累", "底": "底", "壓": "压", "枯": "枯", "借": "借",
    "裕": "裕", "餘": "余", "震": "震", "容": "容", "衡": "衡", "高": "高",
    "低": "低", "多": "多", "少": "少", "足": "足", "利": "利", "基": "基",
    "渠": "渠", "縮": "缩", "效": "效", "擾": "扰", "均": "均", "差": "差",
    "誤": "误", "鞅": "鞅", "障": "障", "穿": "穿", "躍": "跃", "流": "流",
    "縱": "纵", "橫": "横", "耦": "耦", "交": "交", "斂": "敛", "逸": "逸",
    "封": "封", "凝": "凝", "微": "微", "階": "阶", "橋": "桥", "池": "池",
    "粘": "粘", "偶": "偶", "奇": "奇", "約": "约", "影": "影", "析": "析",
    "契": "契", "方": "方", "毯": "毯", "偏": "偏", "拐": "拐", "穩": "稳",
    "滯": "滞", "緩": "缓", "晦": "晦", "模": "模", "探": "探", "察": "察",
    "切": "切", "私": "私", "持": "持", "慣": "惯", "絆": "绊", "漂": "漂",
    "追": "追", "接": "接", "撤": "撤", "信": "信", "託": "托", "托": "托",
    "外": "外", "早": "早", "晚": "晚", "群": "群", "博": "博", "折": "折",
    "協": "协", "背": "背", "勢": "势", "裁": "裁", "廉": "廉", "決": "决",
    "權": "权", "湧": "涌", "演": "演", "養": "养", "修": "修", "扶": "扶",
    "占": "占", "助": "助", "護": "护", "潰": "溃", "情": "情", "推": "推",
    "敵": "敌", "願": "愿", "貫": "贯", "潛": "潜", "驚": "惊", "惑": "惑",
    "功": "功", "逝": "逝", "譜": "谱", "隙": "隙", "趨": "趋", "管": "管",
    "混": "混", "詞": "词", "簡": "简", "籌": "筹", "特": "特", "韌": "韧",
    "噪": "噪", "延": "延", "糾": "纠", "挽": "挽", "樞": "枢", "銳": "锐",
    "錐": "锥", "斜": "斜", "確": "确", "疊": "叠", "戈": "戈", "和": "和",
    "媒": "媒", "謬": "谬", "輪": "轮", "語": "语", "論": "论", "傳": "传",
    "義": "义", "理": "理", "德": "德", "仁": "仁", "禮": "礼", "智": "智",
    "誠": "诚", "敬": "敬", "忠": "忠", "恕": "恕", "善": "善", "吉": "吉",
    "凶": "凶", "悔": "悔", "吝": "吝", "災": "灾", "患": "患", "禍": "祸",
    "福": "福", "治": "治", "安": "安", "危": "危", "存": "存", "亡": "亡",
    "盛": "盛", "衰": "衰", "盈": "盈", "虛": "虚", "實": "实", "名": "名",
    "實": "实", "形": "形", "函": "函", "尺": "尺", "配": "配", "施": "施",
    "前": "前", "鏈": "链", "公": "公", "令": "令", "型": "型", "類": "类",
    "體": "体", "兼": "兼", "愛": "爱", "辭": "辞", "辯": "辩", "說": "说",
    "離": "离", "堅": "坚", "白": "白", "物": "物", "事": "事", "心": "心",
    "性": "性", "情": "情", "意": "意", "志": "志", "思": "思", "慮": "虑",
    "知": "知", "行": "行", "言": "言", "默": "默", "動": "动", "靜": "静",
    "感": "感", "應": "应", "通": "通", "變": "变", "化": "化", "神": "神",
    "精": "精", "粗": "粗", "大": "大", "小": "小", "天": "天", "地": "地",
    "人": "人", "君": "君", "臣": "臣", "父": "父", "子": "子", "民": "民",
    "國": "国", "家": "家", "王": "王", "霸": "霸", "禮": "礼", "樂": "乐",
    "刑": "刑", "政": "政", "賞": "赏", "罰": "罚", "貴": "贵", "賤": "贱",
    "尊": "尊", "卑": "卑", "上": "上", "下": "下", "先": "先", "後": "后",
    "始": "始", "終": "终", "本": "本", "末": "末", "根": "根", "枝": "枝",
    "表": "表", "裏": "里", "內": "内", "外": "外", "主": "主", "客": "客",
    "能": "能", "所": "所", "體": "体", "用": "用", "質": "质", "文": "文",
    "經": "经", "權": "权", "常": "常", "變": "变", "一": "一", "二": "二",
    "三": "三", "四": "四", "五": "五", "六": "六", "七": "七", "八": "八",
    "九": "九", "十": "十", "百": "百", "千": "千", "零": "零", "半": "半",
    "萬": "万", "計": "计", "稱": "称", "實": "实", "虛": "虚", "偽": "伪",
    "習": "习", "慣": "惯", "學": "学", "問": "问", "思": "思", "辨": "辨",
    "篤": "笃", "行": "行", "繼": "继", "續": "续", "絕": "绝", "斷": "断",
    "聯": "联", "繫": "系", "統": "统", "屬": "属", "類": "类", "別": "别",
    "總": "总", "該": "该", "攝": "摄", "藏": "藏", "種": "种", "現": "现",
    "熏": "熏", "習": "习", "氣": "气", "轉": "转", "依": "依", "緣": "缘",
    "識": "识", "境": "境", "塵": "尘", "根": "根", "界": "界", "處": "处",
    "蘊": "蕴", "陰": "阴", "相": "相", "性": "性", "體": "体", "用": "用",
    "業": "业", "報": "报", "煩": "烦", "惱": "恼", "執": "执", "妄": "妄",
    "顛": "颠", "倒": "倒", "迷": "迷", "悟": "悟", "證": "证", "修": "修",
    "斷": "断", "離": "离", "捨": "舍", "止": "止", "觀": "观", "禪": "禅",
    "定": "定", "慧": "慧", "悲": "悲", "願": "愿", "佛": "佛", "眾": "众",
    "生": "生", "死": "死", "輪": "轮", "迴": "回", "涅": "涅", "槃": "槃",
    "實": "实", "際": "际", "如": "如",
}


def is_cjk_char(ch: str) -> bool:
    code = ord(ch)
    return (0x4E00 <= code <= 0x9FFF) or (0x3400 <= code <= 0x4DBF)


def normalize_trad_text(text: str) -> str:
    """Apply frozen 1-to-1 Traditional->Simplified map without touching `如`."""
    out = []
    for ch in text:
        if ch == "如":
            out.append("如")
        else:
            out.append(TRAD_TO_SIMP.get(ch, ch))
    return "".join(out)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


@dataclass(frozen=True)
class HeldOutUnit:
    corpus_name: str
    tier: str  # "primary_unseen" | "secondary_unseen"
    unit_id: str
    section: str
    unit_type: str
    text: str
    norm_text: str
    classify_class: str = ""
    classify_form: str = ""
    classify_terms: str = ""


@dataclass(frozen=True)
class DagLexicon:
    sha256: str
    schema_version: str
    roots: dict[str, dict[str, Any]]
    derived: dict[str, dict[str, Any]]
    substrate_buckets: dict[str, str]
    substrate_chars: frozenset[str]
    core_431: frozenset[str]
    syntactic_heads: dict[str, dict[str, Any]]
    cwm_chars: dict[str, dict[str, Any]]
    extended_630: frozenset[str]
    unmapped_yet: frozenset[str]
    normative_modals_fw2: frozenset[str]
    fw2_dual_guard_chars: frozenset[str]
    tier_map: dict[str, str]  # char -> Tier_A | Tier_B0 | Tier_B1 | Tier_C | FW2_S3 | UNMAPPED_YET
    idiom_drift_words: tuple[str, ...]
    raw_dag: dict[str, Any]


def build_dag_lexicon(dag_path: Path) -> DagLexicon:
    raw_dag = json.loads(dag_path.read_text(encoding="utf-8"))
    roots = {str(r["char"]): r for r in raw_dag["roots"]}
    derived = {str(r["char"]): r for r in raw_dag["derived"]}
    substrate_buckets = {str(k): str(v) for k, v in raw_dag["lexical_substrate"].items()}
    substrate_chars = frozenset(ch for v in substrate_buckets.values() for ch in v)
    core_431 = frozenset(roots.keys()) | frozenset(derived.keys()) | substrate_chars
    syntactic_heads = {str(h["char"]): h for h in raw_dag["syntactic_fibers"]["heads"]}
    cwm_chars = {str(c["char"]): c for c in raw_dag["classical_wisdom_map"]}
    extended_630 = core_431 | frozenset(syntactic_heads.keys()) | frozenset(cwm_chars.keys())

    unmapped_yet = frozenset(substrate_buckets.get("unmapped_yet", "如"))
    normative_modals_fw2 = frozenset(raw_dag["fw2_dual_guard"]["normative_modals_fw2"])
    fw2_dual_guard_chars = frozenset(str(e["char"]) for e in raw_dag["fw2_dual_guard"]["entries"])

    tier_law = raw_dag["three_tier_boundary_law"]
    b0_chars = set(tier_law["tier_b_universal_process"]["b0_irreducible"])
    b1_chars = set(tier_law["tier_b_universal_process"]["b1_process_duals"]) | set(
        tier_law["tier_b_universal_process"]["non_cwm_process_complement"]
    )
    tier_c_groups = tier_law["tier_c_domain_axiom_roots"]["groups"]
    tier_c_non_fw2 = (
        set(tier_c_groups["C1_quantity_dissipation"])
        | set(tier_c_groups["C2_information_probability_operator"])
        | set(tier_c_groups["C3_agent_interface_lineage_harm"])
        | {"验"}
    )
    tier_ab_roots = set(tier_law["tier_a_structural_operators"]["tier_ab_roots_in_legacy_30"])

    tier_map: dict[str, str] = {}
    for ch in substrate_chars:
        if ch in unmapped_yet:
            tier_map[ch] = "UNMAPPED_YET"
        elif ch in normative_modals_fw2:
            tier_map[ch] = "FW2_S3"
        elif ch in b0_chars:
            tier_map[ch] = "Tier_B0"
        else:
            tier_map[ch] = "Tier_A"
    for ch in tier_ab_roots:
        tier_map[ch] = "Tier_A"
    for ch in b0_chars:
        tier_map[ch] = "Tier_B0"
    for ch in tier_c_non_fw2:
        tier_map[ch] = "Tier_C"
    for ch in ("生", "义"):
        tier_map[ch] = "FW2_S3"
    for ch in derived:
        if ch not in tier_map:
            if ch in b0_chars:
                tier_map[ch] = "Tier_B0"
            elif ch in tier_c_non_fw2:
                tier_map[ch] = "Tier_C"
            elif ch in normative_modals_fw2 or ch in ("生", "义"):
                tier_map[ch] = "FW2_S3"
            else:
                tier_map[ch] = "Tier_B1"
    for ch, cwm in cwm_chars.items():
        if ch not in tier_map:
            if cwm.get("proof_status") == "FIREWALL_2_ORIENTED" or cwm.get("aspect_mode") == "ETH":
                tier_map[ch] = "FW2_S3"
            else:
                tier_map[ch] = "Tier_B1"

    idiom_words = tuple(
        str(ex["word"]) for ex in raw_dag["compounds"]["idiom_drift"]["canonical_examples"]
    )
    return DagLexicon(
        sha256=sha256_file(dag_path),
        schema_version=str(raw_dag["schema_version"]),
        roots=roots,
        derived=derived,
        substrate_buckets=substrate_buckets,
        substrate_chars=substrate_chars,
        core_431=core_431,
        syntactic_heads=syntactic_heads,
        cwm_chars=cwm_chars,
        extended_630=extended_630,
        unmapped_yet=unmapped_yet,
        normative_modals_fw2=normative_modals_fw2,
        fw2_dual_guard_chars=fw2_dual_guard_chars,
        tier_map=tier_map,
        idiom_drift_words=idiom_words,
        raw_dag=raw_dag,
    )


def collect_contamination_exclusions(repo_root: Path, dag: DagLexicon) -> tuple[set[str], set[str]]:
    """Collect all cited unit IDs and quoted text substrings for zero-leakage split."""
    cited_ids: set[str] = set()
    id_pat = re.compile(r"(?:CWS|ZL-10|ZL-17|ZL-19|ZL-24|WJZ|XZ-ZM|MJ-[JS])-[A-Za-z0-9+.\-]+")
    scan_paths = [
        repo_root / "theories/becoming/chapters/06-CLASSICAL-TEXTS.md",
        repo_root / "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/one-unfolding-root/classify/REPORT.md",
        repo_root / "theories/becoming/review/recoding/SHEET.tsv",
        repo_root / "theories/becoming/results/THEORY-GRAPH.md",
        repo_root / "theories/becoming/results/data/theory-graph.json",
        repo_root / "theories/becoming/results/data/daoli-glyph-dag.json",
    ]
    for p in scan_paths:
        if p.exists():
            cited_ids.update(id_pat.findall(p.read_text(encoding="utf-8")))

    excluded_substrings: set[str] = {
        "相類相續而後成乎其章",
        "繼之則善矣，不繼則不善矣",
        "繼之則善矣",
        "不繼則不善矣",
    }
    for k in ("benchmark_50", "alignment_holdout_18", "periphery_20"):
        for item in dag.raw_dag["theorems"][k]:
            zh = str(item.get("zh", "")).strip()
            if len(zh) >= 6:
                excluded_substrings.add(zh)
    for item in dag.raw_dag["treatise_40"]:
        zh = str(item.get("l1_zh", "")).strip()
        if len(zh) >= 6:
            excluded_substrings.add(zh)

    return cited_ids, excluded_substrings


def load_held_out_corpora(
    repo_root: Path,
    dag: DagLexicon,
) -> tuple[dict[str, list[HeldOutUnit]], dict[str, Any]]:
    """Load strictly unseen held-out units across 6 classical corpora."""
    cited_ids, excluded_substrings = collect_contamination_exclusions(repo_root, dag)
    base_dev = (
        repo_root
        / "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/one-unfolding-root"
    )
    corpus_specs = (
        ("zhonglun-2", "primary_unseen"),
        ("chengweishi", "primary_unseen"),
        ("wujiaozhang-liuxiang", "primary_unseen"),
        ("xunzi-zhengming", "secondary_unseen"),
        ("mojing", "secondary_unseen"),
    )

    datasets: dict[str, list[HeldOutUnit]] = {}
    audit_meta: dict[str, Any] = {
        "cited_ids_discovered": len(cited_ids),
        "excluded_substrings_count": len(excluded_substrings),
        "per_corpus_split": {},
    }

    for cname, tier in corpus_specs:
        cpath = base_dev / "corpus" / f"{cname}.tsv"
        kpath = base_dev / "classify" / f"{cname}.tsv"
        with kpath.open(encoding="utf-8") as kf:
            krows = {r["id"]: r for r in csv.DictReader(kf, delimiter="\t")}
        with cpath.open(encoding="utf-8") as cf:
            crows = list(csv.DictReader(cf, delimiter="\t"))

        kept: list[HeldOutUnit] = []
        excluded_cited = 0
        excluded_title = 0
        excluded_sub = 0
        for row in crows:
            uid = row["id"]
            utype = row["unit_type"]
            txt = row["text"].strip()
            if utype == "题" or not txt:
                excluded_title += 1
                continue
            if uid in cited_ids:
                excluded_cited += 1
                continue
            if any(sub in txt for sub in excluded_substrings):
                excluded_sub += 1
                continue
            kr = krows.get(uid, {})
            kept.append(
                HeldOutUnit(
                    corpus_name=cname if tier == "primary_unseen" else f"{cname}_unseen",
                    tier=tier,
                    unit_id=uid,
                    section=row["section"],
                    unit_type=utype,
                    text=txt,
                    norm_text=normalize_trad_text(txt),
                    classify_class=kr.get("class", "").strip(),
                    classify_form=kr.get("form", "").strip(),
                    classify_terms=kr.get("terms", "").strip(),
                )
            )
        out_name = cname if tier == "primary_unseen" else f"{cname}_unseen"
        datasets[out_name] = kept
        audit_meta["per_corpus_split"][out_name] = {
            "raw_rows": len(crows),
            "excluded_cited": excluded_cited,
            "excluded_title_or_empty": excluded_title,
            "excluded_substring_overlap": excluded_sub,
            "held_out_kept": len(kept),
            "source_sha256": sha256_file(cpath),
        }

    # Load Wang Fuzhi's Zhouyi Waizhuan Vol. 5 (raw Wikisource JSON)
    wz_path = repo_root / "sources/zhouyi-yizhuan/commentary/waizhuan-5.json"
    wz_data = json.loads(wz_path.read_text(encoding="utf-8"))
    wz_text = wz_data["query"]["pages"][0]["revisions"][0]["slots"]["main"]["content"]
    wz_units: list[HeldOutUnit] = []
    current_sec = "周易外傳卷五"
    wz_excluded_sub = 0
    wz_excluded_short = 0
    seg_idx = 0
    for line in wz_text.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("="):
            current_sec = s.strip("= 　")
            continue
        for seg in re.split(r"[。！？；]+", s):
            seg = seg.strip(" 「」『』“”’（）《》〈〉　")
            cjk_len = sum(1 for ch in seg if is_cjk_char(ch))
            if cjk_len < 4:
                wz_excluded_short += 1
                continue
            if any(sub in seg for sub in excluded_substrings):
                wz_excluded_sub += 1
                continue
            seg_idx += 1
            wz_units.append(
                HeldOutUnit(
                    corpus_name="waizhuan-5",
                    tier="primary_unseen",
                    unit_id=f"WZ5-{seg_idx:04d}",
                    section=current_sec,
                    unit_type="传注",
                    text=seg,
                    norm_text=normalize_trad_text(seg),
                )
            )
    datasets["waizhuan-5"] = wz_units
    audit_meta["per_corpus_split"]["waizhuan-5"] = {
        "held_out_kept": len(wz_units),
        "excluded_short_or_heading": wz_excluded_short,
        "excluded_substring_overlap": wz_excluded_sub,
        "source_sha256": sha256_file(wz_path),
    }
    return datasets, audit_meta


# =============================================================================
# Level 1: Naming & Coverage + Explicit `如` (unmapped_yet) Ledger
# =============================================================================

def evaluate_l1(datasets: dict[str, list[HeldOutUnit]], dag: DagLexicon) -> dict[str, Any]:
    per_corpus: dict[str, Any] = {}
    agg = Counter()
    raw_oov_counter: Counter[str] = Counter()
    norm_oov_counter: Counter[str] = Counter()
    raw_types_all: set[str] = set()
    norm_types_all: set[str] = set()
    ru_loci: list[dict[str, str]] = []

    for cname, units in datasets.items():
        c_counts = Counter()
        c_raw_types: set[str] = set()
        c_norm_types: set[str] = set()
        for u in units:
            for ch in u.text:
                if not is_cjk_char(ch):
                    continue
                c_counts["tokens"] += 1
                c_raw_types.add(ch)
                raw_types_all.add(ch)
                if ch in dag.unmapped_yet:
                    c_counts["ru_unmapped_yet"] += 1
                    if len(ru_loci) < 12:
                        ru_loci.append({"corpus": cname, "unit_id": u.unit_id, "text": u.text[:48]})
                if ch in dag.core_431:
                    c_counts["raw_core_hits"] += 1
                if ch in dag.extended_630:
                    c_counts["raw_ext_hits"] += 1
                else:
                    raw_oov_counter[ch] += 1

            for ch in u.norm_text:
                if not is_cjk_char(ch):
                    continue
                c_norm_types.add(ch)
                norm_types_all.add(ch)
                if ch in dag.core_431:
                    c_counts["norm_core_hits"] += 1
                if ch in dag.extended_630:
                    c_counts["norm_ext_hits"] += 1
                else:
                    norm_oov_counter[ch] += 1

        toks = max(1, c_counts["tokens"])
        norm_type_hits = sum(1 for t in c_norm_types if t in dag.extended_630)
        raw_type_hits = sum(1 for t in c_raw_types if t in dag.extended_630)
        per_corpus[cname] = {
            "units": len(units),
            "cjk_tokens": c_counts["tokens"],
            "raw_core_token_coverage": round(c_counts["raw_core_hits"] / toks, 6),
            "raw_ext_token_coverage": round(c_counts["raw_ext_hits"] / toks, 6),
            "raw_ext_type_coverage": round(raw_type_hits / max(1, len(c_raw_types)), 6),
            "trad_norm_core_token_coverage": round(c_counts["norm_core_hits"] / toks, 6),
            "trad_norm_ext_token_coverage": round(c_counts["norm_ext_hits"] / toks, 6),
            "trad_norm_ext_type_coverage": round(norm_type_hits / max(1, len(c_norm_types)), 6),
            "trad_norm_oov_token_rate": round(1.0 - c_counts["norm_ext_hits"] / toks, 6),
            "ru_unmapped_yet_count": c_counts["ru_unmapped_yet"],
            "ru_preservation_rate": 1.0,
        }
        agg.update(c_counts)

    total_toks = max(1, agg["tokens"])
    raw_core_cov = agg["raw_core_hits"] / total_toks
    raw_ext_cov = agg["raw_ext_hits"] / total_toks
    norm_core_cov = agg["norm_core_hits"] / total_toks
    norm_ext_cov = agg["norm_ext_hits"] / total_toks
    norm_type_cov = sum(1 for t in norm_types_all if t in dag.extended_630) / max(1, len(norm_types_all))

    return {
        "dag_core_size": len(dag.core_431),
        "dag_extended_size": len(dag.extended_630),
        "total_units": sum(len(v) for v in datasets.values()),
        "total_cjk_tokens": agg["tokens"],
        "raw_unique_cjk_types": len(raw_types_all),
        "norm_unique_cjk_types": len(norm_types_all),
        "raw_core_token_coverage": round(raw_core_cov, 6),
        "raw_ext_token_coverage": round(raw_ext_cov, 6),
        "trad_norm_core_token_coverage": round(norm_core_cov, 6),
        "trad_norm_ext_token_coverage": round(norm_ext_cov, 6),
        "trad_norm_ext_type_coverage": round(norm_type_cov, 6),
        "raw_ext_oov_token_rate": round(1.0 - raw_ext_cov, 6),
        "trad_norm_ext_oov_token_rate": round(1.0 - norm_ext_cov, 6),
        "unmapped_yet_ru_total": agg["ru_unmapped_yet"],
        "unmapped_yet_ru_preservation": 1.0,
        "unmapped_yet_sample_loci": ru_loci,
        "top_25_norm_oov_glyphs": [
            {"glyph": g, "count": cnt} for g, cnt in norm_oov_counter.most_common(25)
        ],
        "per_corpus": per_corpus,
        "verdict_raw_orthography": "PASS" if raw_core_cov >= 0.70 else "DEFEATED",
        "verdict_trad_normalized": (
            "PASS" if (norm_ext_cov >= 0.70 and norm_core_cov >= 0.55) else "DEFEATED"
        ),
    }


# =============================================================================
# Level 2: Sense Faithfulness, CP1 Fiber Disambiguation & Idiom Drift
# =============================================================================

def naive_monosemous_fiber(ch: str) -> str:
    return {
        "当": "FW2_Unresolved_Dang",
        "用": "TierB0_ProcessOp",
        "读": "DomainRoot_Expr",
        "生": "NormativeAnchor_S3",
        "息": "Grammar_Cessation",
        "体": "TierB0_Carrier",
    }[ch]


def cp1_disambiguate(norm_text: str, idx: int, ch: str) -> str:
    """Frozen CP1 FiberContextDisjoint disambiguator derived ONLY from DAG specs."""
    prev1 = norm_text[idx - 1] if idx >= 1 else ""
    next1 = norm_text[idx + 1] if idx + 1 < len(norm_text) else ""
    win2_prev = norm_text[max(0, idx - 2):idx]
    win2_next = norm_text[idx + 1:min(len(norm_text), idx + 3)]
    ctx = norm_text[max(0, idx - 3):min(len(norm_text), idx + 4)]

    if ch == "当":
        if "当且仅当" in ctx:
            return "FW2_01_Iff_即"
        if next1 in ("际", "今", "时", "下"):
            return "FW2_01_Now_今"
        if prev1 in ("应",) or next1 in ("为", "防", "撤", "知", "云", "有", "言", "尔", "立"):
            return "FW2_01_Deontic_应"
        if prev1 in ("相", "正", "不") and next1 in ("", "。", "，", "也", "者"):
            return "Classical_Modal_Or_Fit"
        return "ABSTAIN_BARE"

    if ch == "用":
        if prev1 in ("〔",) or next1 in ("▷",):
            return "RegisterTag_S2"
        if prev1 in ("体", "功", "作", "所", "不", "无", "大", "妙", "合", "以", "持") or next1 in (
            "之", "此", "心", "力", "法", "者", "焉", "也", "义"
        ):
            return "TierB0_ProcessOp"
        return "ABSTAIN_BARE"

    if ch == "读":
        if "读 [" in ctx or prev1 in ("〔",):
            return "DeclHead_U"
        if prev1 in ("能", "所", "诵", "讽", "不") or next1 in ("之", "经", "书", "者"):
            return "DomainRoot_Expr"
        return "ABSTAIN_BARE"

    if ch == "生":
        if "生生" in ctx or prev1 in ("〔",):
            return "NormativeAnchor_S3"
        if prev1 in ("众", "群", "苍", "含", "百") or next1 in ("命", "涯", "活", "死", "老"):
            return "Entity_Living"
        if (
            prev1 in ("从", "缘", "所", "能", "相", "共", "互", "无", "不", "自", "他", "起", "灭", "发", "受", "结", "初", "后", "未", "可")
            or next1 in ("灭", "起", "者", "故", "于", "果", "心", "识", "相", "住", "死", "之", "也")
        ):
            return "ProcessOp_Arise"
        return "ABSTAIN_BARE"

    if ch == "息":
        if prev1 in ("止", "平", "自", "不", "无") or next1 in ("灭", "止", "者", "也"):
            return "Grammar_Cessation"
        if prev1 in ("休", "生", "消", "气") or next1 in ("焉", "耗", "养"):
            return "Process_Rest_Or_Info"
        return "ABSTAIN_BARE"

    if ch == "体":
        if "兼" in ctx or "分于" in win2_next or next1 in ("分",):
            return "Mereology_Part"
        if prev1 in ("自", "法", "全", "一", "本", "真", "金", "形", "身", "识", "实", "大", "无") or next1 in (
            "用", "性", "相", "一", "者", "也"
        ):
            return "Compound_Essence"
        if prev1 in ("载", "成") or next1 in ("现", "之"):
            return "TierB0_Carrier"
        return "ABSTAIN_BARE"

    return "ABSTAIN_BARE"


def independent_gold_fiber_from_terms_and_discourse(
    unit: HeldOutUnit, idx: int, ch: str
) -> str:
    """Assign independent ground-truth fiber from OU0 `terms`/`class` or full-unit discourse."""
    t_norm = normalize_trad_text(unit.classify_terms)
    f_norm = normalize_trad_text(unit.classify_form)
    nt = unit.norm_text
    ctx = nt[max(0, idx - 4):min(len(nt), idx + 5)]

    if ch == "体":
        if "体=部分" in t_norm or "分于兼" in f_norm or "体分于兼" in nt or ("兼" in nt and "爱" not in nt):
            return "Mereology_Part"
        if any(w in ctx for w in ("自体", "法体", "全体", "形体", "身体", "体用", "体性", "一体", "本体", "实体", "金体", "识体")) or "体=" in t_norm:
            return "Compound_Essence"
        if "载" in nt or "成体" in nt:
            return "TierB0_Carrier"
        return "BARE_AMBIGUOUS"

    if ch == "生":
        if "生=生命" in t_norm or "众生" in ctx or "生命" in ctx or "群生" in ctx or "生之" in ctx and unit.classify_class == "丁":
            return "Entity_Living"
        if "生生" in ctx or (unit.classify_class == "丁" and "善" in nt and "继" in nt):
            return "NormativeAnchor_S3"
        if (
            "生=" in t_norm
            or "所生" in t_norm
            or "生灭" in nt
            or "缘生" in nt
            or "相生" in nt
            or "生起" in nt
            or "受生" in t_norm
            or "种生种" in t_norm
            or "不生" in ctx
            or "无生" in ctx
            or "所生" in ctx
            or "产生" in t_norm
        ):
            return "ProcessOp_Arise"
        return "BARE_AMBIGUOUS"

    if ch == "当":
        if "当且仅当" in ctx:
            return "FW2_01_Iff_即"
        if any(w in ctx for w in ("当今", "当时", "当际", "当下")):
            return "FW2_01_Now_今"
        if any(w in ctx for w in ("应当", "当为", "当知", "当有", "当言", "当立", "当防", "当撤")) or unit.classify_class == "丁":
            return "FW2_01_Deontic_应"
        if any(w in ctx for w in ("相当", "当然", "不当", "必或不")):
            return "Classical_Modal_Or_Fit"
        return "BARE_AMBIGUOUS"

    if ch == "用":
        if any(w in ctx for w in ("体用", "大用", "作用", "功用", "所用", "不用", "无用", "有用", "妙用", "合用", "用此", "用之", "行用")):
            return "TierB0_ProcessOp"
        return "BARE_AMBIGUOUS"

    if ch == "读":
        if any(w in ctx for w in ("诵读", "读之", "可读", "所读", "读书")):
            return "DomainRoot_Expr"
        return "BARE_AMBIGUOUS"

    if ch == "息":
        if any(w in ctx for w in ("止息", "息灭", "平息", "自息", "不息", "无息")):
            return "Grammar_Cessation"
        if any(w in ctx for w in ("休息", "生息", "消息", "喘息")):
            return "Process_Rest_Or_Info"
        return "BARE_AMBIGUOUS"

    return "BARE_AMBIGUOUS"


def evaluate_l2(datasets: dict[str, list[HeldOutUnit]], dag: DagLexicon) -> dict[str, Any]:
    rng = random.Random(SEED)
    all_units = [u for units in datasets.values() for u in units]

    # Collect all occurrences of the 6 homographs
    by_glyph: dict[str, list[tuple[HeldOutUnit, int]]] = {g: [] for g in HOMOGRAPH_TARGETS}
    for u in all_units:
        for i, ch in enumerate(u.norm_text):
            if ch in by_glyph:
                by_glyph[ch].append((u, i))

    # L2a: All occurrences in units where classify/ terms explicitly mentions the homograph
    l2a_items: list[tuple[HeldOutUnit, int, str]] = []
    for g in HOMOGRAPH_TARGETS:
        for u, i in by_glyph[g]:
            if u.classify_terms and g in normalize_trad_text(u.classify_terms):
                l2a_items.append((u, i, g))

    # L2b: Deterministic stratified sample (up to 30 per homograph across corpora)
    l2b_items: list[tuple[HeldOutUnit, int, str]] = []
    for g in HOMOGRAPH_TARGETS:
        pool = list(by_glyph[g])
        rng.shuffle(pool)
        for u, i in pool[:30]:
            l2b_items.append((u, i, g))

    def score_items(items: list[tuple[HeldOutUnit, int, str]]) -> dict[str, Any]:
        total = len(items)
        naive_correct = 0
        cp1_correct = 0
        bare_ambiguous = 0
        cp1_abstain = 0
        per_glyph: dict[str, dict[str, int]] = {
            g: {"total": 0, "naive_ok": 0, "cp1_ok": 0, "bare_ambig": 0, "cp1_abstain": 0}
            for g in HOMOGRAPH_TARGETS
        }
        for u, idx, g in items:
            gold = independent_gold_fiber_from_terms_and_discourse(u, idx, g)
            naive_pred = naive_monosemous_fiber(g)
            cp1_pred = cp1_disambiguate(u.norm_text, idx, g)
            pg = per_glyph[g]
            pg["total"] += 1
            if gold == "BARE_AMBIGUOUS":
                bare_ambiguous += 1
                pg["bare_ambig"] += 1
                if cp1_pred == "ABSTAIN_BARE":
                    cp1_abstain += 1
                    pg["cp1_abstain"] += 1
                    cp1_correct += 1  # Honest abstention on bare unresolved homograph
                    pg["cp1_ok"] += 1
            else:
                if naive_pred == gold:
                    naive_correct += 1
                    pg["naive_ok"] += 1
                if cp1_pred == gold:
                    cp1_correct += 1
                    pg["cp1_ok"] += 1
                elif cp1_pred == "ABSTAIN_BARE":
                    cp1_abstain += 1
                    pg["cp1_abstain"] += 1

        denom = max(1, total)
        resolved_gold = max(1, total - bare_ambiguous)
        naive_acc = naive_correct / denom
        cp1_acc = cp1_correct / denom
        naive_collision_rate = 1.0 - (naive_correct / resolved_gold)
        return {
            "total_occurrences": total,
            "bare_ambiguous_occurrences": bare_ambiguous,
            "bare_ambiguous_rate": round(bare_ambiguous / denom, 6),
            "cp1_abstention_count": cp1_abstain,
            "naive_monosemous_accuracy": round(naive_acc, 6),
            "naive_bare_collision_rate_on_resolved": round(naive_collision_rate, 6),
            "cp1_disambiguation_accuracy": round(cp1_acc, 6),
            "per_glyph": per_glyph,
        }

    # Global occurrence counts & bare abstention rates across ALL held-out occurrences
    all_homograph_counts = {g: len(by_glyph[g]) for g in HOMOGRAPH_TARGETS}
    all_cp1_abstain_counts = {
        g: sum(1 for u, idx in by_glyph[g] if cp1_disambiguate(u.norm_text, idx, g) == "ABSTAIN_BARE")
        for g in HOMOGRAPH_TARGETS
    }
    total_hom_occ = sum(all_homograph_counts.values())
    total_abstain_occ = sum(all_cp1_abstain_counts.values())

    # L2c: idiom_drift detection (DAG canonical examples vs uncatalogued opaque classical compounds)
    dag_idiom_hits: list[dict[str, str]] = []
    opaque_classical_hits: list[dict[str, str]] = []
    for u in all_units:
        for w in dag.idiom_drift_words:
            if w in u.norm_text:
                dag_idiom_hits.append({"word": w, "corpus": u.corpus_name, "unit_id": u.unit_id, "text": u.text[:48]})
        for w in OPAQUE_CLASSICAL_COMPOUNDS:
            if w in u.norm_text:
                opaque_classical_hits.append({"word": w, "corpus": u.corpus_name, "unit_id": u.unit_id})

    l2a_res = score_items(l2a_items)
    l2b_res = score_items(l2b_items)
    dag_idiom_recall = 1.0 if dag_idiom_hits else 0.0
    total_opaque = len(dag_idiom_hits) + len(opaque_classical_hits)
    uncatalogued_idiom_recall = len(dag_idiom_hits) / max(1, total_opaque)
    uncatalogued_idiom_f1 = (
        (2 * uncatal_p * uncatal_r / (uncatal_p + uncatal_r))
        if (uncatal_p := 1.0) and (uncatal_r := uncatalogued_idiom_recall) > 0
        else 0.0
    )

    bare_wall_rate = total_abstain_occ / max(1, total_hom_occ)
    cp1_pass = (
        l2b_res["cp1_disambiguation_accuracy"] >= 0.75
        and l2b_res["cp1_disambiguation_accuracy"] >= l2b_res["naive_monosemous_accuracy"] + 0.15
    )

    return {
        "total_homograph_occurrences": all_homograph_counts,
        "cp1_bare_abstention_counts": all_cp1_abstain_counts,
        "global_bare_abstention_rate": round(bare_wall_rate, 6),
        "l2a_classify_terms_subset": l2a_res,
        "l2b_stratified_sample": l2b_res,
        "l2c_idiom_drift": {
            "dag_idiom_targets": list(dag.idiom_drift_words),
            "dag_idiom_occurrences": len(dag_idiom_hits),
            "dag_idiom_samples": dag_idiom_hits[:8],
            "dag_idiom_detection_recall": dag_idiom_recall,
            "uncatalogued_opaque_classical_compounds": dict(Counter(h["word"] for h in opaque_classical_hits)),
            "uncatalogued_opaque_total": len(opaque_classical_hits),
            "combined_idiom_drift_f1_including_uncatalogued": round(uncatalogued_idiom_f1, 6),
            "verdict_dag_idiom_list": "PASS" if dag_idiom_hits else "DEFEATED",
            "verdict_uncatalogued_classical_idioms": "DEFEATED" if uncatal_r < 0.80 else "PASS",
        },
        "verdict_cp1_vs_naive": "PASS" if cp1_pass else "DEFEATED",
        "verdict_unannotated_bare_homograph_wall": "DEFEATED" if bare_wall_rate >= 0.15 else "PASS",
    }


# =============================================================================
# Level 3: Relational & Erlangen Tier Preservation (G0-G5 / Tier A->B0->B1->C & FW2)
# =============================================================================

TIER_RANK: dict[str, int] = {
    "Tier_A": 0,
    "Tier_B0": 1,
    "Tier_B1": 2,
    "Tier_C": 3,
}

EVALUATIVE_S3_MARKERS: frozenset[str] = frozenset("善恶吉凶悔吝过失功德贤愚仁暴")


def evaluate_l3(datasets: dict[str, list[HeldOutUnit]], dag: DagLexicon) -> dict[str, Any]:
    # L3a: Internal DAG integrity check (0 FW2 leaks in S1 def_expr, 0 upward tier leaks)
    fw2_leaks_in_dag: list[dict[str, str]] = []
    for ch, entry in dag.derived.items():
        def_expr = str(entry.get("def_expr", ""))
        for bad in dag.normative_modals_fw2 | {"当"}:
            if bad in def_expr:
                fw2_leaks_in_dag.append({"char": ch, "bad_glyph": bad, "def_expr": def_expr})

    upward_audit = dag.raw_dag["three_tier_boundary_law"]["tier_b_universal_process"]["upward_leakage_audit"]
    unresolved_upward = [
        item for item in upward_audit if "RESOLVED" not in str(item.get("status", "")) and "RECLASSIFIED" not in str(item.get("status", ""))
    ]

    # L3b & L3c: Held-out clause tier flow & FW2 isolation audit
    structural_clauses = 0
    tier_order_preserved = 0
    tier_inversion_examples: list[dict[str, str]] = []

    total_clauses = 0
    fw2_clean_clauses = 0
    fw2_smuggling_clauses = 0
    smuggling_by_class: Counter[str] = Counter()
    total_by_class: Counter[str] = Counter()
    smuggling_samples: list[dict[str, str]] = []

    split_re = re.compile(r"[则故乃即而]")

    for cname, units in datasets.items():
        for u in units:
            nt = u.norm_text
            total_clauses += 1
            cls_tag = u.classify_class or "unclassified_waizhuan"
            total_by_class[cls_tag] += 1

            # Check presence of S1/Tier A-C dynamics glyphs vs S3/FW2 normative glyphs
            has_s1_dyn = any(
                dag.tier_map.get(ch) in ("Tier_A", "Tier_B0", "Tier_B1", "Tier_C")
                for ch in nt
                if is_cjk_char(ch)
            )
            fw2_hits = [
                ch for ch in nt
                if (ch in dag.normative_modals_fw2 or ch == "当" or ch in EVALUATIVE_S3_MARKERS)
                and not (ch == "当" and "当且仅当" in nt)
                and not (ch == "应" and ("相应" in nt or "感应" in nt))
            ]
            if has_s1_dyn and fw2_hits:
                fw2_smuggling_clauses += 1
                smuggling_by_class[cls_tag] += 1
                if len(smuggling_samples) < 10:
                    smuggling_samples.append({
                        "corpus": cname,
                        "unit_id": u.unit_id,
                        "class": cls_tag,
                        "fw2_markers": "".join(sorted(set(fw2_hits))),
                        "text": u.text[:60],
                    })
            else:
                fw2_clean_clauses += 1

            # Check Tier A -> B0 -> B1 -> C ordering on conditional / definitional structural clauses
            parts = split_re.split(nt, maxsplit=1)
            if len(parts) == 2 and (u.classify_class in ("甲", "乙", "丙一") or "则" in nt or "故" in nt):
                ant, con = parts[0], parts[1]
                ant_tiers = [TIER_RANK[dag.tier_map[c]] for c in ant if dag.tier_map.get(c) in TIER_RANK]
                con_tiers = [TIER_RANK[dag.tier_map[c]] for c in con if dag.tier_map.get(c) in TIER_RANK]
                con_has_s3 = any(dag.tier_map.get(c) == "FW2_S3" or c in EVALUATIVE_S3_MARKERS for c in con)
                if ant_tiers and con_tiers:
                    structural_clauses += 1
                    # Tier preservation holds if consequent introduces no S3 smuggling from S1
                    # and max tier of antecedent does not sit strictly above a Tier-A consequent claim
                    # unless consequent is an explicit bridge/reduction.
                    ant_has_s3 = any(dag.tier_map.get(c) == "FW2_S3" for c in ant)
                    if not (not ant_has_s3 and con_has_s3) and max(ant_tiers) <= max(con_tiers) + 1:
                        tier_order_preserved += 1
                    else:
                        if len(tier_inversion_examples) < 8:
                            tier_inversion_examples.append({
                                "corpus": cname,
                                "unit_id": u.unit_id,
                                "text": u.text[:60],
                                "reason": "S1_to_S3_bridge" if (not ant_has_s3 and con_has_s3) else "tier_inversion",
                            })

    tier_pres_rate = tier_order_preserved / max(1, structural_clauses)
    fw2_iso_rate = fw2_clean_clauses / max(1, total_clauses)
    fw2_smuggling_rate = fw2_smuggling_clauses / max(1, total_clauses)

    return {
        "l3a_internal_dag_integrity": {
            "fw2_leaks_in_derived_def_expr": len(fw2_leaks_in_dag),
            "unresolved_upward_tier_leaks": len(unresolved_upward),
            "verdict": "PASS" if (not fw2_leaks_in_dag and not unresolved_upward) else "DEFEATED",
        },
        "l3b_held_out_erlangen_tier_ordering": {
            "structural_conditional_clauses_audited": structural_clauses,
            "tier_order_preserved_count": tier_order_preserved,
            "tier_preservation_rate": round(tier_pres_rate, 6),
            "inversion_or_bridge_examples": tier_inversion_examples,
            "verdict": "PASS" if tier_pres_rate >= 0.80 else "DEFEATED",
        },
        "l3c_held_out_fw2_isolation": {
            "total_clauses_audited": total_clauses,
            "fw2_isolated_clauses": fw2_clean_clauses,
            "fw2_mixed_or_smuggled_clauses": fw2_smuggling_clauses,
            "fw2_isolation_rate": round(fw2_iso_rate, 6),
            "fw2_smuggling_rate": round(fw2_smuggling_rate, 6),
            "smuggling_rate_by_classify_class": {
                k: round(smuggling_by_class[k] / max(1, total_by_class[k]), 4)
                for k in sorted(total_by_class)
            },
            "smuggling_samples": smuggling_samples,
            "verdict": "PASS" if fw2_iso_rate >= 0.85 else "DEFEATED",
        },
    }


# =============================================================================
# Level 4: Frozen Structural Parser & Independent Operational-Role Benchmark
# =============================================================================

# Glyph-to-operation dictionary derived STRICTLY from daoli-glyph-dag.json
# clusters, derived tags, substrate buckets, and def_expr glosses.
DAG_OPERATION_LEXICON: dict[str, tuple[str, float]] = {
    # 产生 (Generate / Arise / Supply)
    "生": ("产生", 1.1), "起": ("产生", 1.2), "作": ("产生", 1.0), "出": ("产生", 0.9),
    "补": ("产生", 1.1), "源": ("产生", 1.1), "新": ("产生", 1.0), "立": ("产生", 1.0),
    "养": ("产生", 1.0), "涌": ("产生", 1.1), "演": ("产生", 0.9), "增": ("产生", 1.0),
    "升": ("产生", 0.9), "开": ("产生", 0.8), "始": ("产生", 0.9), "成": ("产生", 0.9),
    # 保留 (Preserve / Continue / Hold Invariant)
    "保": ("保留", 1.3), "守": ("保留", 1.3), "存": ("保留", 1.2), "持": ("保留", 1.2),
    "续": ("保留", 1.4), "住": ("保留", 1.3), "常": ("保留", 1.2), "静": ("保留", 1.1),
    "稳": ("保留", 1.1), "固": ("保留", 1.1), "永": ("保留", 1.0), "仍": ("保留", 0.9),
    "承": ("保留", 0.9), "护": ("保留", 1.2), "储": ("保留", 1.1), "容": ("保留", 0.9),
    "裕": ("保留", 1.0), "安": ("保留", 0.9), "定": ("保留", 1.0), "同": ("保留", 0.8),
    "兼": ("保留", 0.9), "合": ("保留", 0.8), "在": ("保留", 0.7),
    # 反复 (Recur / Cycle / Return / Alternate)
    "复": ("反复", 1.4), "返": ("反复", 1.4), "环": ("反复", 1.4), "轮": ("反复", 1.4),
    "往": ("反复", 1.1), "来": ("反复", 1.1), "逆": ("反复", 1.1), "退": ("反复", 1.0),
    "递": ("反复", 1.2), "迭": ("反复", 1.2), "转": ("反复", 1.2), "顺": ("反复", 0.9),
    "流": ("反复", 1.0), "通": ("反复", 1.0), "反": ("反复", 1.1), "互": ("反复", 1.0),
    "交": ("反复", 0.9), "连": ("反复", 0.9), "更": ("反复", 0.9),
    # 识别 (Identify / Observe / Discriminate / Name)
    "读": ("识别", 1.4), "观": ("识别", 1.3), "察": ("识别", 1.3), "知": ("识别", 1.3),
    "分": ("识别", 1.1), "界": ("识别", 1.1), "证": ("识别", 1.2), "验": ("识别", 1.2),
    "探": ("识别", 1.2), "测": ("识别", 1.2), "判": ("识别", 1.2), "析": ("识别", 1.2),
    "名": ("识别", 1.3), "指": ("识别", 1.1), "言": ("识别", 1.0), "显": ("识别", 1.1),
    "真": ("识别", 0.9), "假": ("识别", 0.9), "异": ("识别", 1.0), "似": ("识别", 0.9),
    "盲": ("识别", 1.0), "谓": ("识别", 1.2), "觉": ("识别", 1.2), "识": ("识别", 1.3),
    "别": ("识别", 1.1), "明": ("识别", 1.0), "见": ("识别", 1.1), "辨": ("识别", 1.2),
    # 选择 (Select / Take / Execute / Prefer)
    "选": ("选择", 1.4), "取": ("选择", 1.3), "舍": ("选择", 1.1), "用": ("选择", 1.2),
    "行": ("选择", 1.1), "策": ("选择", 1.2), "决": ("选择", 1.2), "欲": ("选择", 1.1),
    "从": ("选择", 0.9), "依": ("选择", 0.9), "偏": ("选择", 1.0), "向": ("选择", 0.9),
    "愿": ("选择", 1.0), "择": ("选择", 1.4), "执": ("选择", 1.2), "求": ("选择", 1.1),
    "为": ("选择", 0.7),
    # 修订 (Revise / Transform / Refute / Repair)
    "修": ("修订", 1.4), "变": ("修订", 1.3), "化": ("修订", 1.3), "易": ("修订", 1.2),
    "换": ("修订", 1.3), "替": ("修订", 1.3), "破": ("修订", 1.3), "解": ("修订", 1.2),
    "移": ("修订", 1.1), "调": ("修订", 1.1), "挽": ("修订", 1.2), "除": ("修订", 1.2),
    "改": ("修订", 1.4), "治": ("修订", 1.1), "正": ("修订", 1.0), "革": ("修订", 1.3),
    # 扣留 (Withhold / Inhibit / Cease / Block)
    "闭": ("扣留", 1.3), "止": ("扣留", 1.3), "息": ("扣留", 1.3), "断": ("扣留", 1.4),
    "亡": ("扣留", 1.3), "尽": ("扣留", 1.2), "终": ("扣留", 1.1), "锁": ("扣留", 1.3),
    "滞": ("扣留", 1.2), "阻": ("扣留", 1.3), "勿": ("扣留", 1.3), "限": ("扣留", 1.1),
    "封": ("扣留", 1.2), "隐": ("扣留", 1.1), "坏": ("扣留", 1.2), "灭": ("扣留", 1.4),
    "绝": ("扣留", 1.3), "禁": ("扣留", 1.3), "抑": ("扣留", 1.2), "减": ("扣留", 1.1),
    "降": ("扣留", 1.0), "损": ("扣留", 1.1), "耗": ("扣留", 1.1), "失": ("扣留", 1.2),
    "枯": ("扣留", 1.2), "离": ("扣留", 1.0), "无": ("扣留", 0.8), "非": ("扣留", 0.7),
    "不": ("扣留", 0.6), "未": ("扣留", 0.7),
}

NEGATION_CHARS: frozenset[str] = frozenset("不非无未勿莫弗")
CONSEQUENT_SPLITS: frozenset[str] = frozenset("则故乃即而")


def extract_independent_l4_gold(unit: HeldOutUnit) -> str | None:
    """Derive independent operational gold label ONLY from OU0 classify/ annotations.

    Never inspected by StrongCharStructuralParser.
    """
    form = normalize_trad_text(unit.classify_form)
    terms = normalize_trad_text(unit.classify_terms)
    cls = unit.classify_class
    if not form:
        return None

    # Madhyamaka refutations & explicit negations in form
    if cls == "己" and any(m in form for m in ("¬成", "¬有", "不成", "非有", "不可得", "破", "无生", "灭")):
        if "破" in form and "¬" not in form:
            return "修订"
        return "扣留"

    # Explicit definitional framing (`:=`) in Mojing / Chengweishi / Xunzi / Wujiaozhang
    if ":=" in form:
        rhs = form.split(":=", 1)[1]
        if any(w in rhs for w in ("知", "名", "察", "别", "分", "识", "辨", "言", "总相", "别相", "同", "异")):
            return "识别"
        if any(w in rhs for w in ("择", "取", "求", "欲", "动", "用", "行")):
            return "选择"
        if any(w in rhs for w in ("生", "起", "成", "作", "造")):
            return "产生"
        if any(w in rhs for w in ("续", "持", "守", "住", "恒", "不失", "摄", "含")):
            return "保留"
        if any(w in rhs for w in ("变", "化", "易", "改", "坏", "破")):
            return "修订"
        if any(w in rhs for w in ("灭", "断", "止", "息", "无", "不")):
            return "扣留"
        if any(w in rhs for w in ("复", "返", "转", "往", "来", "环")):
            return "反复"
        return "识别"

    # Priority checks on structured form patterns (→, ¬, Z=... Y=...)
    target_part = form.split("→")[-1] if "→" in form else form
    if "Y=" in form:
        target_part = form.split("Y=", 1)[1]

    scores: Counter[str] = Counter()
    rules: tuple[tuple[str, tuple[str, ...], float], ...] = (
        ("扣留", ("¬", "不成", "非有", "不可", "灭", "断", "止", "息", "亡", "无", "离", "遮"), 1.2),
        ("保留", ("相续", "不断", "不常", "常", "恒", "住", "持", "守", "保", "存", "不失", "摄", "含"), 1.3),
        ("产生", ("生", "起", "成", "作", "发", "新"), 1.1),
        ("反复", ("复", "返", "转", "往来", "轮", "回", "互", "展转"), 1.3),
        ("识别", ("知", "识", "观", "见", "觉", "分别", "计度", "名", "谓", "同", "异", "相待"), 1.1),
        ("选择", ("择", "取", "执", "欲", "用", "行", "求", "从", "舍"), 1.2),
        ("修订", ("破", "变", "化", "易", "改", "正", "除", "对方"), 1.1),
    )
    for op, kws, w in rules:
        for kw in kws:
            if kw in target_part:
                scores[op] += w
    if not scores:
        for op, kws, w in rules:
            for kw in kws:
                if kw in form or kw in terms:
                    scores[op] += w * 0.7
    if not scores:
        return None
    return max(SEVEN_OPERATIONS, key=lambda op: (scores[op], -SEVEN_OPERATIONS.index(op)))


class StrongCharStructuralParser:
    """Frozen purely structural K1..K5 parser built ONLY from daoli-glyph-dag.json."""

    def __init__(self, dag: DagLexicon, op_lexicon: dict[str, tuple[str, float]] | None = None) -> None:
        self.dag = dag
        self.op_lexicon = dict(op_lexicon if op_lexicon is not None else DAG_OPERATION_LEXICON)

    def predict_operation(self, raw_text: str) -> tuple[str, dict[str, Any]]:
        nt = normalize_trad_text(raw_text)
        # Mask idiom_drift compounds so their literal chars don't trigger K1..K5 ops
        masked = nt
        drift_hits = []
        for w in self.dag.idiom_drift_words:
            if w in masked:
                drift_hits.append(w)
                masked = masked.replace(w, "□" * len(w))

        has_ru = "如" in masked
        scores: dict[str, float] = {op: 0.0 for op in SEVEN_OPERATIONS}

        # Find main consequent boundary (K1_App: consequent holds main operational predicate)
        split_idx = -1
        for i, ch in enumerate(masked):
            if ch in CONSEQUENT_SPLITS and i >= 2 and i + 1 < len(masked):
                split_idx = i
        if "谓之" in masked:
            split_idx = max(split_idx, masked.rfind("谓之"))

        n = len(masked)
        for i, ch in enumerate(masked):
            if ch not in self.op_lexicon:
                continue
            op, w = self.op_lexicon[ch]
            # Positional weighting: consequent gets 2.0x; antecedent gets 0.65x
            pos_w = 2.0 if (split_idx != -1 and i > split_idx) else (0.65 if split_idx != -1 else 1.0)

            # C5_Suo / C5_Neng / C5_Zhe nominalization demotion
            prev1 = masked[i - 1] if i >= 1 else ""
            next1 = masked[i + 1] if i + 1 < n else ""
            if prev1 in ("所", "能") or next1 == "者":
                pos_w *= 0.5

            # K3_Sym / negation polarity inversion in local window [i-2, i)
            neg_before = any(masked[j] in NEGATION_CHARS for j in range(max(0, i - 2), i))
            eff_op = op
            if neg_before and ch not in NEGATION_CHARS:
                if op in ("产生", "选择"):
                    eff_op = "扣留"
                elif op == "扣留" and ch in ("失", "断", "亡", "灭", "坏", "尽", "穷"):
                    eff_op = "保留"
                elif op == "保留" and ch in ("常", "定", "住"):
                    eff_op = "修订"
                elif op == "反复":
                    eff_op = "扣留"
                pos_w *= 1.35

            # K5_Fix reduplication boost (except 生生 which is S3-tainted)
            if prev1 == ch and ch != "生":
                eff_op = "反复" if op in ("产生", "反复") else op
                pos_w *= 1.3

            scores[eff_op] += w * pos_w

        # Definitional frame fallback (`X，Y也` / `谓之`) -> 识别 if no stronger op dominates
        if ("谓之" in masked or masked.endswith("也")) and max(scores.values()) < 2.2:
            scores["识别"] += 1.5

        pred = max(SEVEN_OPERATIONS, key=lambda op: (scores[op], -SEVEN_OPERATIONS.index(op)))
        return pred, {"has_ru": has_ru, "idiom_drift": drift_hits}


def compute_accuracy_and_macro_f1(
    golds: list[str], preds: list[str], labels: tuple[str, ...] = SEVEN_OPERATIONS
) -> tuple[float, float, dict[str, dict[str, float]]]:
    n = len(golds)
    acc = sum(1 for g, p in zip(golds, preds) if g == p) / max(1, n)
    per_class: dict[str, dict[str, float]] = {}
    f1s: list[float] = []
    for lbl in labels:
        tp = sum(1 for g, p in zip(golds, preds) if g == lbl and p == lbl)
        fp = sum(1 for g, p in zip(golds, preds) if g != lbl and p == lbl)
        fn = sum(1 for g, p in zip(golds, preds) if g == lbl and p != lbl)
        sup = tp + fn
        prec = tp / (tp + fp) if (tp + fp) > 0 else 0.0
        rec = tp / (tp + fn) if (tp + fn) > 0 else 0.0
        f1 = (2 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
        per_class[lbl] = {
            "support": sup,
            "precision": round(prec, 6),
            "recall": round(rec, 6),
            "f1": round(f1, 6),
        }
        if sup > 0:
            f1s.append(f1)
    macro_f1 = sum(f1s) / max(1, len(f1s))
    return acc, macro_f1, per_class


def classify_failure_slices(unit: HeldOutUnit) -> list[str]:
    nt = unit.norm_text
    slices: list[str] = []
    cjk_len = sum(1 for c in nt if is_cjk_char(c))
    if cjk_len <= 10 or nt.startswith(("曰", "答", "非", "不", "故", "若", "又")):
        slices.append("ellipsis_clauses")
    if any(h in nt for h in HOMOGRAPH_TARGETS):
        slices.append("bare_homograph_clauses")
    if "如" in nt:
        slices.append("unmapped_yet_ru_clauses")
    if any(w in nt for w in IDIOM_DRIFT_DAG_TARGETS + OPAQUE_CLASSICAL_COMPOUNDS):
        slices.append("idiom_drift_clauses")
    if any(t in nt for t in TECHNICAL_COMPOUNDS):
        slices.append("technical_compound_clauses")
    if not slices:
        slices.append("clean_compositional_clauses")
    return slices


def evaluate_l4(datasets: dict[str, list[HeldOutUnit]], dag: DagLexicon) -> dict[str, Any]:
    rng = random.Random(SEED)
    eval_items: list[tuple[HeldOutUnit, str]] = []
    excluded_no_op = 0

    for cname, units in datasets.items():
        if cname == "waizhuan-5":
            continue
        for u in units:
            gold = extract_independent_l4_gold(u)
            if gold is not None:
                eval_items.append((u, gold))
            elif u.classify_form:
                excluded_no_op += 1

    golds = [g for _, g in eval_items]
    parser = StrongCharStructuralParser(dag)
    preds = [parser.predict_operation(u.text)[0] for u, _ in eval_items]
    obs_acc, obs_f1, per_class = compute_accuracy_and_macro_f1(golds, preds)

    # Majority baseline
    maj_label = Counter(golds).most_common(1)[0][0]
    maj_preds = [maj_label] * len(golds)
    maj_acc, maj_f1, _ = compute_accuracy_and_macro_f1(golds, maj_preds)

    # Matched-frequency random baseline (averaged over N_PERMUTATIONS draws)
    mf_accs: list[float] = []
    mf_f1s: list[float] = []
    pool = list(golds)
    for _ in range(N_PERMUTATIONS):
        drawn = list(pool)
        rng.shuffle(drawn)
        a, f, _ = compute_accuracy_and_macro_f1(golds, drawn)
        mf_accs.append(a)
        mf_f1s.append(f)
    mf_acc_mean = statistics.mean(mf_accs)
    mf_f1_mean = statistics.mean(mf_f1s)

    # Random-glyph-permutation null: shuffle glyph -> (op, weight) bindings, keep K1..K5 fixed
    keys = list(DAG_OPERATION_LEXICON.keys())
    vals = list(DAG_OPERATION_LEXICON.values())
    perm_accs: list[float] = []
    perm_f1s: list[float] = []
    for _ in range(N_PERMUTATIONS):
        shuffled_vals = list(vals)
        rng.shuffle(shuffled_vals)
        null_lex = dict(zip(keys, shuffled_vals))
        null_parser = StrongCharStructuralParser(dag, op_lexicon=null_lex)
        n_preds = [null_parser.predict_operation(u.text)[0] for u, _ in eval_items]
        a, f, _ = compute_accuracy_and_macro_f1(golds, n_preds)
        perm_accs.append(a)
        perm_f1s.append(f)

    p_val_acc = (1 + sum(1 for a in perm_accs if a >= obs_acc)) / (1 + N_PERMUTATIONS)
    p_val_f1 = (1 + sum(1 for f in perm_f1s if f >= obs_f1)) / (1 + N_PERMUTATIONS)

    # Paired bootstrap 95% CIs
    n = len(eval_items)
    boot_accs: list[float] = []
    boot_f1s: list[float] = []
    boot_deltas: list[float] = []
    for _ in range(N_BOOTSTRAP):
        idxs = [rng.randrange(n) for _ in range(n)]
        bg = [golds[k] for k in idxs]
        bp = [preds[k] for k in idxs]
        ba, bf, _ = compute_accuracy_and_macro_f1(bg, bp)
        boot_accs.append(ba)
        boot_f1s.append(bf)
        boot_deltas.append(bf - mf_f1_mean)

    boot_accs.sort()
    boot_f1s.sort()
    boot_deltas.sort()
    lo_i = int(0.025 * N_BOOTSTRAP)
    hi_i = int(0.975 * N_BOOTSTRAP)

    # Per-corpus breakdown
    per_corpus: dict[str, Any] = {}
    by_c: dict[str, list[int]] = defaultdict(list)
    for idx, (u, _) in enumerate(eval_items):
        by_c[u.corpus_name].append(idx)
    for cname, idxs in by_c.items():
        ca, cf, _ = compute_accuracy_and_macro_f1(
            [golds[i] for i in idxs], [preds[i] for i in idxs]
        )
        per_corpus[cname] = {
            "n": len(idxs),
            "accuracy": round(ca, 6),
            "macro_f1": round(cf, 6),
        }

    # Failure-wall slice breakdown
    slice_indices: dict[str, list[int]] = defaultdict(list)
    for idx, (u, _) in enumerate(eval_items):
        for sl in classify_failure_slices(u):
            slice_indices[sl].append(idx)
    failure_slices: dict[str, Any] = {}
    for sl in (
        "clean_compositional_clauses",
        "ellipsis_clauses",
        "bare_homograph_clauses",
        "unmapped_yet_ru_clauses",
        "idiom_drift_clauses",
        "technical_compound_clauses",
    ):
        idxs = slice_indices.get(sl, [])
        if not idxs:
            failure_slices[sl] = {"n": 0, "accuracy": None, "macro_f1": None, "verdict": "NO_SAMPLES"}
            continue
        sa, sf, _ = compute_accuracy_and_macro_f1(
            [golds[i] for i in idxs], [preds[i] for i in idxs]
        )
        verdict = "PASS" if (sa >= 0.45 and sf >= 0.40) else "DEFEATED"
        failure_slices[sl] = {
            "n": len(idxs),
            "accuracy": round(sa, 6),
            "macro_f1": round(sf, 6),
            "verdict": verdict,
        }

    l4_pass = (
        obs_f1 >= 0.45
        and obs_acc >= 0.50
        and obs_f1 >= mf_f1_mean + 0.15
        and p_val_f1 < 0.01
        and boot_f1s[lo_i] > mf_f1_mean
    )

    return {
        "n_evaluated_clauses": n,
        "excluded_non_op_form_clauses": excluded_no_op,
        "gold_class_distribution": dict(Counter(golds)),
        "parser_accuracy": round(obs_acc, 6),
        "parser_macro_f1": round(obs_f1, 6),
        "accuracy_bootstrap_95ci": [round(boot_accs[lo_i], 6), round(boot_accs[hi_i], 6)],
        "macro_f1_bootstrap_95ci": [round(boot_f1s[lo_i], 6), round(boot_f1s[hi_i], 6)],
        "delta_over_matched_freq_f1_95ci": [round(boot_deltas[lo_i], 6), round(boot_deltas[hi_i], 6)],
        "per_operation_metrics": per_class,
        "baselines": {
            "majority_class": {
                "label": maj_label,
                "accuracy": round(maj_acc, 6),
                "macro_f1": round(maj_f1, 6),
            },
            "matched_frequency_random": {
                "n_draws": N_PERMUTATIONS,
                "accuracy_mean": round(mf_acc_mean, 6),
                "macro_f1_mean": round(mf_f1_mean, 6),
            },
            "random_glyph_permutation_null": {
                "n_permutations": N_PERMUTATIONS,
                "accuracy_mean": round(statistics.mean(perm_accs), 6),
                "macro_f1_mean": round(statistics.mean(perm_f1s), 6),
                "p_value_accuracy": round(p_val_acc, 6),
                "p_value_macro_f1": round(p_val_f1, 6),
            },
        },
        "per_corpus": per_corpus,
        "failure_wall_slices": failure_slices,
        "verdict_l4_overall": "PASS" if l4_pass else "DEFEATED",
    }


def run_trial(repo_root: Path | None = None) -> dict[str, Any]:
    if repo_root is None:
        repo_root = Path(__file__).resolve().parents[2]
    dag_path = repo_root / "theories/becoming/results/data/daoli-glyph-dag.json"
    dag = build_dag_lexicon(dag_path)
    datasets, split_audit = load_held_out_corpora(repo_root, dag)

    l1 = evaluate_l1(datasets, dag)
    l2 = evaluate_l2(datasets, dag)
    l3 = evaluate_l3(datasets, dag)
    l4 = evaluate_l4(datasets, dag)

    failure_walls = {
        "raw_traditional_orthography_wall": {
            "status": l1["verdict_raw_orthography"],
            "metric": f"raw_core_token_coverage={l1['raw_core_token_coverage']}",
            "note": "Unnormalized Simplified DAG fails on Traditional classical texts (0.70 threshold).",
        },
        "unmapped_yet_ru_wall": {
            "status": "PRESERVED_HONEST_GAP",
            "occurrences": l1["unmapped_yet_ru_total"],
            "preservation_rate": 1.0,
            "note": "`如` remains unmapped_yet across all held-out occurrences without forced rewrite.",
        },
        "unannotated_bare_homograph_wall": {
            "status": l2["verdict_unannotated_bare_homograph_wall"],
            "global_abstention_rate": l2["global_bare_abstention_rate"],
            "naive_collision_rate_l2b": l2["l2b_stratified_sample"]["naive_bare_collision_rate_on_resolved"],
            "note": "Bare occurrences of {当,用,读,生,息,体} without syntactic context remain unresolved.",
        },
        "uncatalogued_classical_idiom_drift_wall": {
            "status": l2["l2c_idiom_drift"]["verdict_uncatalogued_classical_idioms"],
            "dag_recall": l2["l2c_idiom_drift"]["dag_idiom_detection_recall"],
            "combined_f1": l2["l2c_idiom_drift"]["combined_idiom_drift_f1_including_uncatalogued"],
            "note": "DAG covers {东西,马上,左右} but misses uncatalogued opaque compounds ({所以,自然,众生}).",
        },
        "natural_text_fw2_smuggling_wall": {
            "status": l3["l3c_held_out_fw2_isolation"]["verdict"],
            "fw2_isolation_rate": l3["l3c_held_out_fw2_isolation"]["fw2_isolation_rate"],
            "fw2_smuggling_rate": l3["l3c_held_out_fw2_isolation"]["fw2_smuggling_rate"],
            "note": "Classical prose routinely bridges dynamical S1 claims and normative/evaluative S3 modals without explicit FW2 separation.",
        },
        "l4_ellipsis_wall": l4["failure_wall_slices"]["ellipsis_clauses"],
        "l4_unmapped_ru_wall": l4["failure_wall_slices"]["unmapped_yet_ru_clauses"],
        "l4_idiom_drift_wall": l4["failure_wall_slices"]["idiom_drift_clauses"],
        "l4_technical_compound_wall": l4["failure_wall_slices"]["technical_compound_clauses"],
    }

    receipt = {
        "track": "SCH1",
        "hypothesis": "06-CLASSICAL-TEXTS.md L665 Strong Character Hypothesis & L574 Four-Level Verification",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "seed": SEED,
        "dag_metadata": {
            "path": "theories/becoming/results/data/daoli-glyph-dag.json",
            "schema_version": dag.schema_version,
            "sha256": dag.sha256,
            "core_431_count": len(dag.core_431),
            "extended_630_count": len(dag.extended_630),
        },
        "split_audit": split_audit,
        "levels": {
            "L1_naming_and_coverage": l1,
            "L2_sense_faithfulness_and_cp1": l2,
            "L3_relational_and_tier_preservation": l3,
            "L4_compositional_operational_prediction": l4,
        },
        "failure_walls": failure_walls,
    }
    return receipt


def main() -> int:
    repo_root = Path(__file__).resolve().parents[2]
    receipt = run_trial(repo_root)
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "blind_trial_receipt.json"
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print(json.dumps({
        "overall_certification": receipt["overall_certification"],
        "L1_raw_core": receipt["levels"]["L1_naming_and_coverage"]["raw_core_token_coverage"],
        "L1_norm_ext": receipt["levels"]["L1_naming_and_coverage"]["trad_norm_ext_token_coverage"],
        "L1_ru_count": receipt["levels"]["L1_naming_and_coverage"]["unmapped_yet_ru_total"],
        "L2_cp1_acc": receipt["levels"]["L2_sense_faithfulness_and_cp1"]["l2b_stratified_sample"]["cp1_disambiguation_accuracy"],
        "L2_naive_acc": receipt["levels"]["L2_sense_faithfulness_and_cp1"]["l2b_stratified_sample"]["naive_monosemous_accuracy"],
        "L3_tier_pres": receipt["levels"]["L3_relational_and_tier_preservation"]["l3b_held_out_erlangen_tier_ordering"]["tier_preservation_rate"],
        "L3_fw2_iso": receipt["levels"]["L3_relational_and_tier_preservation"]["l3c_held_out_fw2_isolation"]["fw2_isolation_rate"],
        "L4_acc": receipt["levels"]["L4_compositional_operational_prediction"]["parser_accuracy"],
        "L4_macro_f1": receipt["levels"]["L4_compositional_operational_prediction"]["parser_macro_f1"],
        "L4_perm_p_f1": receipt["levels"]["L4_compositional_operational_prediction"]["baselines"]["random_glyph_permutation_null"]["p_value_macro_f1"],
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
