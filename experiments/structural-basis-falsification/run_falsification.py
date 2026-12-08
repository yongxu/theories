#!/usr/bin/env python3
"""Pre-registered 3-Experiment Falsification Suite for SB1 (Non-Domain Structural Basis).

Pure Python stdlib, `-B -O`-safe, ZERO `assert` statements, deterministic outputs.
Runs in two seamless modes:
  1. Standalone mode (against `daoli-glyph-dag.json` v2.5.0 without `structural-basis-verification.json`)
  2. Integrated mode (against merged v2.6.0 DAG + `structural-basis-verification.json`)

Experiments:
  1. Held-Out Classical Corpus Falsification (《墨经》 6 chapters + 《左传·宣公》 + `06-CLASSICAL-TEXTS.md`
     215 direct quotes): baseline DAG vs expanded structural basis + A-grade classical reductions,
     `unmapped_yet_frontier` (Rule 2: never "deadwood"), zero-morpheme probes (`使动/意动/名作状`),
     and mandatory `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
  2. Lean Independence & Reduction Cross-Check: validates `structural-basis-verification.json`
     when present (or logs `pending_integration` cleanly in standalone mode), checking `axioms == []`,
     Padoa independence theorems, `slotDisjoint_iff_lossless_polysemy`, and A-grade reductions.
  3. `treatise_40` & `native_kernel_bindings` Slot-Type, 16-item (17-char) FW2 Watchlist, and
     3-Tier Boundary Law Audit (including domain-hijack & upward-leakage checks).
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
DEFAULT_DAG_PATH = REPO_ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
DEFAULT_LEAN_RECEIPT_PATH = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "structural-basis"
    / "structural-basis-verification.json"
)
DEFAULT_OUTPUT_JSON = HERE / "falsification_report.json"
DEFAULT_OUTPUT_MD = HERE / "RESULTS.zh.md"

CJK_RE = re.compile(r"[\u4e00-\u9fff]")

# Curated pure-stdlib Traditional -> Simplified map covering held-out corpora and
# classical reductions, explicitly preserving distinct classical words (`俱` != `具`,
# `藉` != `借`, `蒍` != `𫇭`, and keeping `於` un-collapsed so `於:=于` is tracked
# explicitly by the A-grade classical reduction table).
TRAD_TO_SIMP: dict[str, str] = {
    "亂": "乱", "來": "来", "俔": "伣", "倫": "伦", "備": "备", "傳": "传", "傴": "伛",
    "傷": "伤", "傾": "倾", "僕": "仆", "儀": "仪", "儕": "侪", "優": "优", "兒": "儿",
    "內": "内", "兩": "两", "別": "别", "則": "则", "剎": "刹", "剛": "刚", "剝": "剥",
    "劉": "刘", "劍": "剑", "勁": "劲", "動": "动", "務": "务", "勝": "胜", "勞": "劳",
    "勢": "势", "勸": "劝", "匱": "匮", "區": "区", "協": "协", "厲": "厉", "參": "参",
    "吳": "吴", "呂": "吕", "員": "员", "問": "问", "啟": "启", "喪": "丧", "嗚": "呜",
    "嘗": "尝", "國": "国", "圍": "围", "園": "园", "圖": "图", "團": "团", "執": "执",
    "堅": "坚", "堯": "尧", "報": "报", "塵": "尘", "墮": "堕", "墻": "墙", "壇": "坛",
    "壘": "垒", "壞": "坏", "壯": "壮", "壽": "寿", "夢": "梦", "夾": "夹", "奪": "夺",
    "奮": "奋", "姊": "姐", "姦": "奸", "婁": "娄", "婦": "妇", "媯": "妫", "嬰": "婴",
    "孫": "孙", "學": "学", "宮": "宫", "寢": "寝", "實": "实", "寧": "宁", "審": "审",
    "寫": "写", "寵": "宠", "將": "将", "專": "专", "對": "对", "屢": "屡", "屨": "屦",
    "屬": "属", "帥": "帅", "師": "师", "帶": "带", "幾": "几", "庫": "库", "廄": "厩",
    "廚": "厨", "廟": "庙", "廢": "废", "廣": "广", "廬": "庐", "弒": "弑", "張": "张",
    "強": "强", "彈": "弹", "彌": "弥", "後": "后", "徑": "径", "從": "从", "復": "复",
    "徵": "征", "徹": "彻", "惡": "恶", "惱": "恼", "愛": "爱", "慮": "虑", "慶": "庆",
    "慼": "戚", "憂": "忧", "憚": "惮", "應": "应", "懲": "惩", "懷": "怀", "懼": "惧",
    "戰": "战", "戲": "戏", "戶": "户", "挾": "挟", "揚": "扬", "損": "损", "摶": "抟",
    "撓": "挠", "撫": "抚", "擇": "择", "擊": "击", "擔": "担", "據": "据", "擬": "拟",
    "攖": "撄", "攝": "摄", "敗": "败", "敵": "敌", "數": "数", "斂": "敛", "斃": "毙",
    "斷": "断", "時": "时", "晉": "晋", "書": "书", "會": "会", "東": "东", "棄": "弃",
    "楊": "杨", "業": "业", "極": "极", "榮": "荣", "構": "构", "樂": "乐", "樓": "楼",
    "標": "标", "樞": "枢", "橫": "横", "櫟": "栎", "權": "权", "欒": "栾", "歎": "叹",
    "歐": "欧", "歲": "岁", "歸": "归", "殘": "残", "殺": "杀", "氣": "气", "汙": "污",
    "決": "决", "況": "况", "洩": "泄", "淨": "净", "淵": "渊", "淺": "浅", "渾": "浑",
    "溫": "温", "滅": "灭", "滸": "浒", "滿": "满", "漁": "渔", "潁": "颍", "潰": "溃",
    "澤": "泽", "濕": "湿", "濟": "济", "濱": "滨", "灑": "洒", "災": "灾", "為": "为",
    "爲": "为", "無": "无", "煩": "烦", "熒": "荧", "熱": "热", "燭": "烛", "爭": "争",
    "爾": "尔", "牆": "墙", "牽": "牵", "狀": "状", "猶": "犹", "獨": "独", "獲": "获",
    "獵": "猎", "獸": "兽", "獻": "献", "畝": "亩", "畫": "画", "異": "异", "當": "当",
    "疇": "畴", "瘧": "疟", "發": "发", "盜": "盗", "盡": "尽", "眾": "众", "衆": "众",
    "矯": "矫", "祿": "禄", "禍": "祸", "禦": "御", "禮": "礼", "稅": "税", "稱": "称",
    "穀": "谷", "窮": "穷", "竊": "窃", "競": "竞", "節": "节", "築": "筑", "篳": "筚",
    "簞": "箪", "糧": "粮", "糴": "籴", "紀": "纪", "紂": "纣", "約": "约", "納": "纳",
    "終": "终", "結": "结", "絕": "绝", "給": "给", "絰": "绖", "絲": "丝", "絳": "绛",
    "綏": "绥", "經": "经", "綜": "综", "維": "维", "緣": "缘", "緩": "缓", "縊": "缢",
    "縣": "县", "縷": "缕", "績": "绩", "繒": "缯", "繩": "绳", "繪": "绘", "繹": "绎",
    "繼": "继", "纊": "纩", "續": "续", "罰": "罚", "罷": "罢", "羈": "羁", "羣": "群",
    "義": "义", "聖": "圣", "聞": "闻", "聰": "聪", "聲": "声", "職": "职", "聽": "听",
    "聾": "聋", "脫": "脱", "膠": "胶", "臨": "临", "臺": "台", "與": "与", "興": "兴",
    "舉": "举", "舊": "旧", "茲": "兹", "荊": "荆", "莊": "庄", "華": "华", "萊": "莱",
    "萬": "万", "葉": "叶", "著": "着", "蒐": "搜", "蕩": "荡", "蕭": "萧", "薦": "荐",
    "藍": "蓝", "藪": "薮", "蘇": "苏", "蘭": "兰", "處": "处", "虛": "虚", "號": "号",
    "蠱": "蛊", "衛": "卫", "袞": "衮", "補": "补", "見": "见", "規": "规", "視": "视",
    "親": "亲", "觀": "观", "觸": "触", "討": "讨", "訓": "训", "設": "设", "許": "许",
    "詐": "诈", "詒": "诒", "詛": "诅", "詩": "诗", "詰": "诘", "誅": "诛", "誘": "诱",
    "誚": "诮", "語": "语", "說": "说", "誰": "谁", "誹": "诽", "諂": "谄", "請": "请",
    "論": "论", "諜": "谍", "諡": "谥", "諫": "谏", "諱": "讳", "諸": "诸", "諺": "谚",
    "諾": "诺", "謀": "谋", "謂": "谓", "謗": "谤", "講": "讲", "謳": "讴", "譖": "谮",
    "識": "识", "議": "议", "譽": "誉", "讀": "读", "變": "变", "讓": "让", "豈": "岂",
    "豐": "丰", "貞": "贞", "負": "负", "財": "财", "貢": "贡", "貧": "贫", "貨": "货",
    "貪": "贪", "貫": "贯", "貳": "贰", "貴": "贵", "買": "买", "賁": "贲", "賂": "赂",
    "賄": "贿", "賈": "贾", "賊": "贼", "賜": "赐", "賞": "赏", "賢": "贤", "賤": "贱",
    "質": "质", "賴": "赖", "贖": "赎", "趙": "赵", "趨": "趋", "跡": "迹", "躓": "踬",
    "車": "车", "軍": "军", "軲": "轱", "較": "较", "輅": "辂", "輈": "辀", "載": "载",
    "輒": "辄", "輔": "辅", "輕": "轻", "輪": "轮", "輯": "辑", "輸": "输", "轂": "毂",
    "轅": "辕", "轉": "转", "轡": "辔", "辭": "辞", "辯": "辩", "農": "农", "連": "连",
    "進": "进", "運": "运", "過": "过", "達": "达", "違": "违", "遠": "远", "適": "适",
    "遷": "迁", "選": "选", "遺": "遗", "還": "还", "邇": "迩", "邊": "边", "郟": "郏",
    "鄉": "乡", "鄖": "郧", "鄭": "郑", "釁": "衅", "鋪": "铺", "錐": "锥", "錡": "锜",
    "錫": "锡", "錯": "错", "鐸": "铎", "鑄": "铸", "鑑": "鉴", "鑠": "铄", "長": "长",
    "門": "门", "閉": "闭", "開": "开", "閒": "间", "間": "间", "閔": "闵", "闔": "阖",
    "闕": "阙", "關": "关", "闢": "辟", "陰": "阴", "陳": "陈", "陸": "陆", "陽": "阳",
    "隊": "队", "際": "际", "隨": "随", "險": "险", "隱": "隐", "雋": "隽", "雖": "虽",
    "雜": "杂", "雞": "鸡", "離": "离", "難": "难", "靈": "灵", "鞏": "巩", "韓": "韩",
    "頃": "顷", "順": "顺", "須": "须", "頌": "颂", "頓": "顿", "顆": "颗", "顏": "颜",
    "願": "愿", "顛": "颠", "類": "类", "顧": "顾", "飲": "饮", "飽": "饱", "養": "养",
    "餒": "馁", "餓": "饿", "餘": "余", "館": "馆", "餱": "糇", "饑": "饥", "馬": "马",
    "馮": "冯", "馳": "驰", "駒": "驹", "駕": "驾", "駟": "驷", "騁": "骋", "騷": "骚",
    "驂": "骖", "驕": "骄", "驟": "骤", "驪": "骊", "體": "体", "髮": "发", "鬥": "斗",
    "鬭": "斗", "魚": "鱼", "魯": "鲁", "鮑": "鲍", "鮒": "鲋", "鮮": "鲜", "鯢": "鲵",
    "鯨": "鲸", "鳥": "鸟", "鳩": "鸠", "鳴": "鸣", "鶉": "鹑", "麗": "丽", "麥": "麦",
    "麴": "麹", "黃": "黄", "黨": "党", "黿": "鼋", "齊": "齐", "齒": "齿", "龜": "龟",
    "僅": "仅", "叁": "三", "伍": "五", "柒": "七", "捌": "八", "玖": "九", "拾": "十",
    "佰": "百", "仟": "千", "僉": "皆", "倆": "两", "裏": "里", "裡": "里", "歷": "历",
    "曆": "历", "鐘": "钟", "鬱": "郁",
}

# Spec §5 / Appendix A canonical expanded non-domain structural basis (S1 + NUM + FW2 + Tier B0/B1)
# Note: `莫` is intentionally excluded whenever it remains in `banned_nicknames` (see Spec §4.2).
SPEC_EXPANDED_S1_STRUCTURAL = (
    "乃之以为于从其亦在故既由然虽至如"
    "不与且互仅全凡则即可各唯得必或所无有每相者而能自若非皆"
    "上下大小一二三四六"
    "映属含等"
    "是抑苟倘悖设"
    "任某俱兼体半"
    "因依使许阻被辄"
    "始今曾将永暂遂待再渐顿愈"
    "须固堪盖殆疑"
    "此彼他己我汝旁向临隔跨沿归离近远"
    "也谓名矣焉耳曰"
    "何孰谁乌岂乎"
    "递迭略除滤反顺左右替换例域层倍级"
    "零五七八九十"
)
SPEC_FW2_MODALS = "勿应宜欲敢"
SPEC_TIER_B0 = "化反成坏体用立"
SPEC_TIER_B1 = (
    "动静存亡变定往来进退升降聚散离隔越跨起止续断"
    "顺逆返环流显隐虚实行作取舍观遇承通闭开"
)
SPEC_TIER_C_20 = "量限储耗补失率距熵正读选内指言代害验义生"

# 16-item FW2 Dual-Position Watchlist (17 chars when `诚/信` is expanded)
FW2_WATCHLIST_CHARS = tuple("当则为宜应勿故上而以可必宁微诚信常")
FW2_HARD_NORMATIVE_MODALS = frozenset("勿宜欲敢")
FW2_CONTEXT_SPLIT_CHARS = frozenset("当应")

# 8+1 Domain-Hijack Watchlist from Spec §4.2
DOMAIN_HIJACK_CHARS = frozenset("退聚破显隐实源开易")
DOMAIN_HIJACK_ALIASES = {
    "退": "退相",
    "聚": "鞅聚",
    "破": "扰破",
    "显": "共显",
    "隐": "界隐",
    "实": "有限实",
    "源": "外源",
    "开": "补开",
    "易": "对易",
}

# Canonical A-grade consensus classical reductions (multi-char compounds + >=35 single-char fusions)
A_GRADE_COMPOUND_REDUCTIONS: tuple[tuple[str, str, str], ...] = (
    ("而已矣", "耳矣", "A_consensus"),
    ("而已", "耳", "A_consensus"),
    ("焉耳", "焉耳", "A_consensus"),
    ("焉尔", "焉耳", "A_consensus"),
    ("云尔", "云耳", "A_consensus"),
    ("是以", "以是", "A_consensus"),
    ("所以", "所以", "A_consensus"),
    ("何以", "何以", "A_consensus"),
    ("于是", "于是", "A_consensus"),
    ("从而", "从而", "A_consensus"),
    ("因而", "因而", "A_consensus"),
    ("进而", "进而", "A_consensus"),
    ("虽然", "虽然", "A_consensus"),
    ("然而", "然而", "A_consensus"),
    ("否则", "否则", "A_consensus"),
    ("不然", "不然", "A_consensus"),
    ("庶几", "殆几", "A_consensus"),
    ("岂非", "岂非", "A_consensus"),
    ("假令", "假使", "A_consensus"),
    ("假使", "假使", "A_consensus"),
    ("除非", "除非", "A_consensus"),
)

A_GRADE_SINGLE_REDUCTIONS: tuple[tuple[str, str, str], ...] = (
    ("叵", "不可", "A_consensus"),
    ("盍", "何不", "A_consensus"),
    ("诸", "之于", "A_consensus"),
    ("旃", "之焉", "A_consensus"),
    ("靡", "无", "A_consensus"),
    ("罔", "无", "A_consensus"),
    ("蔑", "无", "A_consensus"),
    ("匪", "非", "A_consensus"),
    ("厥", "其", "A_consensus"),
    ("攸", "所", "A_consensus"),
    ("曷", "何", "A_consensus"),
    ("胡", "何", "A_consensus"),
    ("奚", "何", "A_consensus"),
    ("於", "于", "A_consensus"),
    ("毋", "勿", "A_consensus"),
    ("兹", "此", "A_consensus"),
    ("寔", "实", "A_consensus"),
    ("伊", "彼", "A_consensus"),
    ("予", "我", "A_consensus"),
    ("余", "我", "A_consensus"),
    ("尔", "汝", "A_consensus"),
    ("乌", "安", "A_consensus"),
    ("休", "勿", "A_consensus"),
    ("暨", "与", "A_consensus"),
    ("迨", "及", "A_consensus"),
    ("迄", "至", "A_consensus"),
    ("惟", "唯", "A_consensus"),
    ("维", "唯", "A_consensus"),
    ("佥", "皆", "A_consensus"),
    ("遍", "周", "A_consensus"),
    ("都", "皆", "A_consensus"),
    ("适", "仅", "A_consensus"),
    ("啻", "仅", "A_consensus"),
    ("甫", "方", "A_consensus"),
    ("曩", "昔", "A_consensus"),
    ("遽", "忽", "A_consensus"),
    ("讫", "终", "A_consensus"),
    ("逮", "及", "A_consensus"),
    ("耶", "乎", "A_consensus"),
    ("邪", "乎", "A_consensus"),
    ("肆", "故", "A_consensus"),
    ("诞", "乃", "A_consensus"),
    ("爰", "于", "A_consensus"),
    ("聿", "乃", "A_consensus"),
    ("粤", "于", "A_consensus"),
)

B_GRADE_DISPUTED_RULES: dict[str, dict[str, str]] = {
    "弗": {
        "proposed_target": "不之",
        "evidence_grade": "B_disputed",
        "counterexample_watch": "带显性宾语即反例候选 (e.g. 弗+V+O)",
    },
    "勿": {
        "proposed_target": "毋之",
        "evidence_grade": "B_disputed",
        "counterexample_watch": "带显性宾语或属 FW2 禁止模态边界",
    },
}

# Pre-registered Classical Structural Function-Word reference vocabulary (Spec Appendix B B1+B2
# functional axes, simplified) used to separate structural function-word coverage from open
# domain proper nouns (names of states/people/places in Zuozhuan & Mo Jing).
CLASSICAL_FW_REFERENCE: frozenset[str] = frozenset(
    "之其者所此彼是自相互谁何我吾汝他己孰奚安某斯"
    "有无不非未莫勿否然微亡绝真伪诚实虚信"
    "于以为由从至在与因及向离内外中间上下前依凭藉借代替就趋随循沿经历过逾越出入对反逆顺来去表里左右旁侧"
    "而则乃故且又亦虽但若即抑况遂便苟设假纵果顾独矧夫盖"
    "凡皆各每或唯仅全兼俱极愈足并共咸悉尽举毕具周特止只徒直第偏概略颇尤最甚弥益滋加减寡满亏偶奇双群众单"
    "可能得必当敢欲宁殆宜应须愿肯堪胜克容许准任恐固"
    "已既方将初终先后常复仍犹更暂渐忽辄尝尚恒始竟卒次继续旋寻俄骤浸稍久永屡数频再权聊姑曾昔往今早晚垂"
    "零一二三两半大小多少同异如倍差均四五六七八九十百千万高低似类譬比较等齐度"
    "也矣焉乎哉耳岂几欤兮庸讵"
    "曰谓使被名云言语称号令俾遣致教命受见蒙遭承值"
    # Plus A-grade fusion/variant characters in classical texts before normalization:
    "叵盍诸旃靡罔蔑匪厥攸曷胡奚於毋兹寔伊予余尔乌休暨迨迄惟维佥遍都适啻甫曩遽讫逮耶邪肆诞爰聿粤弗"
)

# Zero-morpheme construction heuristic probes (`使动 / 意动 / 名作状`)
CAUSATIVE_PROBE_RE = re.compile(
    r"(?:[生利成定正明止绝灭活存安立乱治损益平]之|[尊急厚薄亲疏]其|[生利成定正明][其])"
)
PUTATIVE_PROBE_RE = re.compile(
    r"(?:[是非大小贤愚重轻][之其]|[薄厚贤轻重][于於]|以[^，。；]{1,4}为[是非大小])"
)
NOUN_ADVERBIAL_PROBE_RE = re.compile(
    r"(?:(?:[夜朝夕][至入归出见闻])|(?:[月岁][变新行出归至计])|(?:日[新削进益变])|(?:[东西南北][向面征伐奔归]))"
)

REQUIRED_LEAN_PADOA_ANCHORS = (
    "core_not_independent",
    "core_ought_independent",
)
REQUIRED_PADOA_MIN_COUNT = 11


def to_simplified(text: str) -> str:
    return "".join(TRAD_TO_SIMP.get(ch, ch) for ch in text)


def extract_cjk(text: str) -> list[str]:
    return CJK_RE.findall(text)


def strip_wikisource_wikitext(raw: str) -> str:
    txt = re.sub(r"\{\{[\s\S]*?\}\}", "", raw)
    txt = re.sub(r"</?onlyinclude>", "", txt)
    txt = re.sub(r"==+[^=]+=+", "", txt)
    txt = re.sub(r"\[\[[^|\]]*\|([^\]]+)\]\]", r"\1", txt)
    txt = re.sub(r"\[\[([^\]]+)\]\]", r"\1", txt)
    return txt


def extract_substrate_chars(dag: dict[str, Any]) -> set[str]:
    sub = dag.get("lexical_substrate", {})
    chars: set[str] = set()
    if isinstance(sub, dict):
        for val in sub.values():
            if isinstance(val, str):
                chars.update(extract_cjk(val))
            elif isinstance(val, list):
                for item in val:
                    if isinstance(item, str):
                        chars.update(extract_cjk(item))
                    elif isinstance(item, dict) and "char" in item:
                        chars.update(extract_cjk(str(item["char"])))
            elif isinstance(val, dict):
                for sub_v in val.values():
                    if isinstance(sub_v, str):
                        chars.update(extract_cjk(sub_v))
    for extra_key in ("normative_modals_fw2",):
        extra = dag.get(extra_key)
        if isinstance(extra, str):
            chars.update(extract_cjk(extra))
    return chars


def extract_three_tier_chars(dag: dict[str, Any]) -> set[str]:
    ttl = dag.get("three_tier_boundary_law")
    chars: set[str] = set()
    if not isinstance(ttl, dict):
        return chars
    for key, val in ttl.items():
        if "tier_c" in key:
            continue
        if isinstance(val, str):
            chars.update(extract_cjk(val))
        elif isinstance(val, list):
            for item in val:
                chars.update(extract_cjk(str(item)))
        elif isinstance(val, dict):
            for sub_v in val.values():
                if isinstance(sub_v, str):
                    chars.update(extract_cjk(sub_v))
                elif isinstance(sub_v, list):
                    for x in sub_v:
                        chars.update(extract_cjk(str(x)))
    return chars


def load_reduction_rules(dag: dict[str, Any]) -> tuple[
    tuple[tuple[str, str, str], ...],
    tuple[tuple[str, str, str], ...],
    dict[str, dict[str, str]],
]:
    compounds = list(A_GRADE_COMPOUND_REDUCTIONS)
    singles = list(A_GRADE_SINGLE_REDUCTIONS)
    b_grade = dict(B_GRADE_DISPUTED_RULES)

    dag_reds = dag.get("classical_reductions")
    seen_comp = {src for src, _, _ in compounds}
    seen_sing = {src for src, _, _ in singles}
    if isinstance(dag_reds, dict):
        for grade_key in ("a_grade_consensus", "a_grade", "equations"):
            entries = dag_reds.get(grade_key)
            if isinstance(entries, list):
                for item in entries:
                    if isinstance(item, dict):
                        src = str(item.get("source", item.get("from", ""))).strip()
                        tgt = str(item.get("target", item.get("to", ""))).strip()
                        if not src or not tgt:
                            continue
                        if len(src) > 1 and src not in seen_comp:
                            compounds.append((src, tgt, "dag_a_grade"))
                            seen_comp.add(src)
                        elif len(src) == 1 and src not in seen_sing:
                            singles.append((src, tgt, "dag_a_grade"))
                            seen_sing.add(src)
            elif isinstance(entries, dict):
                for src, tgt in entries.items():
                    src_s = str(src).strip()
                    tgt_s = str(tgt).strip()
                    if len(src_s) > 1 and src_s not in seen_comp:
                        compounds.append((src_s, tgt_s, "dag_a_grade"))
                        seen_comp.add(src_s)
                    elif len(src_s) == 1 and src_s not in seen_sing:
                        singles.append((src_s, tgt_s, "dag_a_grade"))
                        seen_sing.add(src_s)
        b_entries = dag_reds.get("b_grade_disputed")
        if isinstance(b_entries, list):
            for item in b_entries:
                if isinstance(item, dict) and item.get("source"):
                    s = str(item["source"])
                    b_grade[s] = {
                        "proposed_target": str(item.get("target", "")),
                        "evidence_grade": "B_disputed",
                        "counterexample_watch": str(item.get("counterexample_watch", "")),
                    }
    elif isinstance(dag_reds, list):
        for item in dag_reds:
            if isinstance(item, dict):
                grade = str(item.get("evidence_grade", item.get("grade", "A")))
                src = str(item.get("source", item.get("from", ""))).strip()
                tgt = str(item.get("target", item.get("to", ""))).strip()
                if not src or not tgt:
                    continue
                if grade.startswith("B"):
                    b_grade[src] = {
                        "proposed_target": tgt,
                        "evidence_grade": "B_disputed",
                        "counterexample_watch": str(item.get("counterexample_watch", "")),
                    }
                else:
                    if len(src) > 1 and src not in seen_comp:
                        compounds.append((src, tgt, "dag_a_grade"))
                        seen_comp.add(src)
                    elif len(src) == 1 and src not in seen_sing:
                        singles.append((src, tgt, "dag_a_grade"))
                        seen_sing.add(src)

    # Sort compounds longest-first deterministically
    compounds.sort(key=lambda x: (-len(x[0]), x[0]))
    singles.sort(key=lambda x: x[0])
    return tuple(compounds), tuple(singles), b_grade


def apply_a_grade_reductions(
    simp_text: str,
    compounds: tuple[tuple[str, str, str], ...],
    singles: tuple[tuple[str, str, str], ...],
) -> tuple[str, Counter[str]]:
    """Apply A-grade classical reductions deterministically, returning reduced text and counts."""
    counts: Counter[str] = Counter()
    comp_map = {src: tgt for src, tgt, _ in compounds}
    comp_lens = sorted({len(src) for src, _, _ in compounds}, reverse=True)
    sing_map = {src: tgt for src, tgt, _ in singles}

    out: list[str] = []
    i = 0
    n = len(simp_text)
    while i < n:
        matched_comp = False
        for length in comp_lens:
            if i + length <= n:
                chunk = simp_text[i : i + length]
                if chunk in comp_map:
                    tgt = comp_map[chunk]
                    out.append(tgt)
                    counts[f"{chunk}:={tgt}"] += 1
                    i += length
                    matched_comp = True
                    break
        if matched_comp:
            continue
        ch = simp_text[i]
        if ch in sing_map:
            tgt = sing_map[ch]
            out.append(tgt)
            counts[f"{ch}:={tgt}"] += 1
        else:
            out.append(ch)
        i += 1
    return "".join(out), counts


def load_held_out_corpora(corpus_root: Path) -> list[dict[str, Any]]:
    corpora: list[dict[str, Any]] = []

    # 1. Held-out 《墨经》 6 chapters
    ming_dir = corpus_root / "sources" / "civilization-thought-v1.0" / "evidence" / "additions" / "ming"
    ming_names = ("MI1-S-JS.txt", "MI1-S-JX.txt", "MI1-S-SS.txt", "MI1-S-SX.txt", "MI1-S-DQ.txt", "MI1-S-XQ.txt")
    ming_parts: list[str] = []
    ming_sources: list[str] = []
    for fname in ming_names:
        fpath = ming_dir / fname
        if fpath.is_file():
            ming_parts.append(fpath.read_text(encoding="utf-8"))
            ming_sources.append(str(fpath.relative_to(corpus_root)))
    corpora.append({
        "id": "mojing_6",
        "title": "《墨经》六篇（经上/经下/经说上/经说下/大取/小取）",
        "source_files": ming_sources,
        "raw_text": "\n".join(ming_parts),
    })

    # 2. Held-out 《左传·宣公》
    zuo_path = corpus_root / "sources" / "chinese-classical-texts" / "wikisource" / "春秋左氏傳__宣公.json"
    zuo_raw = ""
    zuo_sources: list[str] = []
    if zuo_path.is_file():
        zuo_json = json.loads(zuo_path.read_text(encoding="utf-8"))
        pages = zuo_json.get("query", {}).get("pages", [])
        if pages:
            revs = pages[0].get("revisions", [])
            if revs:
                zuo_raw = strip_wikisource_wikitext(revs[0].get("slots", {}).get("main", {}).get("content", ""))
        zuo_sources.append(str(zuo_path.relative_to(corpus_root)))
    corpora.append({
        "id": "zuozhuan_xuangong",
        "title": "《春秋左氏传·宣公》（留出叙事语料）",
        "source_files": zuo_sources,
        "raw_text": zuo_raw,
    })

    # 3. `06-CLASSICAL-TEXTS.md` direct quotes (`「...」`)
    ch06_path = corpus_root / "theories" / "becoming" / "chapters" / "06-CLASSICAL-TEXTS.md"
    ch06_quotes: list[str] = []
    ch06_sources: list[str] = []
    if ch06_path.is_file():
        ch06_raw = ch06_path.read_text(encoding="utf-8")
        ch06_quotes = re.findall(r"「([^」]+)」", ch06_raw)
        ch06_sources.append(str(ch06_path.relative_to(corpus_root)))
    corpora.append({
        "id": "ch06_direct_quotes",
        "title": "`06-CLASSICAL-TEXTS.md` 直接引文",
        "source_files": ch06_sources,
        "quote_count": len(ch06_quotes),
        "raw_text": "\n".join(ch06_quotes),
    })

    return corpora


def coverage_metrics(tokens: list[str], vocab: set[str]) -> dict[str, Any]:
    total = len(tokens)
    covered = sum(1 for t in tokens if t in vocab)
    types = set(tokens)
    types_covered = sum(1 for t in types if t in vocab)
    fw_tokens = [t for t in tokens if t in CLASSICAL_FW_REFERENCE]
    fw_covered = sum(1 for t in fw_tokens if t in vocab)
    return {
        "total_tokens": total,
        "covered_tokens": covered,
        "token_coverage_pct": round((100.0 * covered / total) if total else 0.0, 2),
        "unique_types": len(types),
        "covered_types": types_covered,
        "type_coverage_pct": round((100.0 * types_covered / len(types)) if types else 0.0, 2),
        "fw_tokens": len(fw_tokens),
        "fw_covered": fw_covered,
        "fw_coverage_pct": round((100.0 * fw_covered / len(fw_tokens)) if fw_tokens else 0.0, 2),
    }


def probe_zero_morphemes(corpus_id: str, simp_text: str) -> dict[str, Any]:
    clauses = [c.strip() for c in re.split(r"[。！？；：\n]+", simp_text) if c.strip()]
    causative: list[str] = []
    putative: list[str] = []
    noun_adverbial: list[str] = []
    for clause in clauses:
        if CAUSATIVE_PROBE_RE.search(clause):
            causative.append(clause)
        if PUTATIVE_PROBE_RE.search(clause):
            putative.append(clause)
        if NOUN_ADVERBIAL_PROBE_RE.search(clause):
            noun_adverbial.append(clause)
    return {
        "corpus_id": corpus_id,
        "probe_kind": "heuristic_structural_candidate",
        "clauses_scanned": len(clauses),
        "causative_shidong": {
            "count": len(causative),
            "samples": causative[:5],
        },
        "putative_yidong": {
            "count": len(putative),
            "samples": putative[:5],
        },
        "noun_adverbial_mingzuozhuang": {
            "count": len(noun_adverbial),
            "samples": noun_adverbial[:5],
        },
    }


def run_experiment_1(dag: dict[str, Any], corpus_root: Path) -> dict[str, Any]:
    baseline_substrate = extract_substrate_chars(dag)
    roots_chars = {str(x["char"]) for x in dag.get("roots", []) if "char" in x}
    derived_chars = {str(x["char"]) for x in dag.get("derived", []) if "char" in x}
    banned_chars = set(extract_cjk(str(dag.get("banned_nicknames", ""))))
    baseline_closed_vocab = baseline_substrate | roots_chars | derived_chars

    three_tier_chars = extract_three_tier_chars(dag)
    spec_expanded_union = (
        baseline_substrate
        | set(extract_cjk(SPEC_EXPANDED_S1_STRUCTURAL))
        | set(extract_cjk(SPEC_FW2_MODALS))
        | set(extract_cjk(SPEC_TIER_B0))
        | set(extract_cjk(SPEC_TIER_B1))
        | three_tier_chars
    ) - banned_chars
    expanded_closed_vocab = spec_expanded_union | roots_chars | derived_chars

    compounds, singles, b_grade = load_reduction_rules(dag)
    corpora = load_held_out_corpora(corpus_root)

    per_corpus: list[dict[str, Any]] = []
    agg_raw_tokens: list[str] = []
    agg_reduced_tokens: list[str] = []
    agg_reduction_counts: Counter[str] = Counter()
    agg_b_disputed_counts: Counter[str] = Counter()
    oov_counts: Counter[str] = Counter()
    oov_corpora: dict[str, set[str]] = defaultdict(set)
    oov_contexts: dict[str, list[str]] = defaultdict(list)
    zero_morpheme_probes: list[dict[str, Any]] = []

    for corp in corpora:
        simp = to_simplified(corp["raw_text"])
        raw_tokens = extract_cjk(simp)
        reduced_text, red_counts = apply_a_grade_reductions(simp, compounds, singles)
        reduced_tokens = extract_cjk(reduced_text)

        agg_raw_tokens.extend(raw_tokens)
        agg_reduced_tokens.extend(reduced_tokens)
        agg_reduction_counts.update(red_counts)

        for b_char in b_grade:
            cnt = raw_tokens.count(b_char)
            if cnt:
                agg_b_disputed_counts[b_char] += cnt

        clauses = [c.strip() for c in re.split(r"[。！？；：\n]+", reduced_text) if c.strip()]
        clause_samples_by_char: dict[str, str] = {}
        for cl in clauses:
            for ch in extract_cjk(cl):
                if ch not in clause_samples_by_char:
                    clause_samples_by_char[ch] = cl[:48]

        for tok in reduced_tokens:
            if tok not in expanded_closed_vocab:
                oov_counts[tok] += 1
                oov_corpora[tok].add(corp["id"])
                if len(oov_contexts[tok]) < 3 and tok in clause_samples_by_char:
                    sample = f"{corp['id']}:{clause_samples_by_char[tok]}"
                    if sample not in oov_contexts[tok]:
                        oov_contexts[tok].append(sample)

        zero_morpheme_probes.append(probe_zero_morphemes(corp["id"], simp))

        corp_entry: dict[str, Any] = {
            "id": corp["id"],
            "title": corp["title"],
            "source_files": corp["source_files"],
            "baseline_substrate": coverage_metrics(raw_tokens, baseline_substrate),
            "baseline_closed_vocab": coverage_metrics(raw_tokens, baseline_closed_vocab),
            "expanded_structural_basis": coverage_metrics(raw_tokens, spec_expanded_union),
            "expanded_structural_basis_with_a_reductions": coverage_metrics(reduced_tokens, spec_expanded_union),
            "expanded_closed_vocab_with_a_reductions": coverage_metrics(reduced_tokens, expanded_closed_vocab),
            "a_grade_reductions_fired": sum(red_counts.values()),
        }
        if "quote_count" in corp:
            corp_entry["quote_count"] = corp["quote_count"]
        per_corpus.append(corp_entry)

    # Rule 2: Classify ALL OOV / 0-hit escapes strictly as `unmapped_yet` (NEVER `deadwood`)
    unmapped_structural_frontier: list[dict[str, Any]] = []
    unmapped_open_domain_top: list[dict[str, Any]] = []
    for ch, cnt in sorted(oov_counts.items(), key=lambda x: (-x[1], x[0])):
        item = {
            "char": ch,
            "count": cnt,
            "corpora_hit": sorted(oov_corpora[ch]),
            "corpora_count": len(oov_corpora[ch]),
            "status": "unmapped_yet",
            "banned_nickname_collision": ch in banned_chars,
            "sample_contexts": oov_contexts[ch],
        }
        if ch in CLASSICAL_FW_REFERENCE:
            unmapped_structural_frontier.append(item)
        elif len(unmapped_open_domain_top) < 25:
            unmapped_open_domain_top.append(item)

    agg_base_sub = coverage_metrics(agg_raw_tokens, baseline_substrate)
    agg_base_closed = coverage_metrics(agg_raw_tokens, baseline_closed_vocab)
    agg_exp_sub = coverage_metrics(agg_raw_tokens, spec_expanded_union)
    agg_exp_sub_red = coverage_metrics(agg_reduced_tokens, spec_expanded_union)
    agg_exp_closed_red = coverage_metrics(agg_reduced_tokens, expanded_closed_vocab)

    return {
        "experiment": "Experiment 1: Held-Out Classical Corpus Falsification",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "dag_schema_version": str(dag.get("schema_version", "unknown")),
        "vocab_sizes": {
            "baseline_substrate": len(baseline_substrate),
            "baseline_closed_vocab": len(baseline_closed_vocab),
            "expanded_structural_basis": len(spec_expanded_union),
            "expanded_closed_vocab": len(expanded_closed_vocab),
            "banned_nicknames_excluded": sorted(banned_chars),
            "a_grade_compound_rules": len(compounds),
            "a_grade_single_rules": len(singles),
        },
        "aggregate": {
            "baseline_substrate": agg_base_sub,
            "baseline_closed_vocab": agg_base_closed,
            "expanded_structural_basis": agg_exp_sub,
            "expanded_structural_basis_with_a_reductions": agg_exp_sub_red,
            "expanded_closed_vocab_with_a_reductions": agg_exp_closed_red,
            "delta_substrate_token_pp": round(
                agg_exp_sub_red["token_coverage_pct"] - agg_base_sub["token_coverage_pct"], 2
            ),
            "delta_substrate_fw_pp": round(
                agg_exp_sub_red["fw_coverage_pct"] - agg_base_sub["fw_coverage_pct"], 2
            ),
            "a_grade_reductions_total_fired": sum(agg_reduction_counts.values()),
            "a_grade_reductions_breakdown": dict(sorted(agg_reduction_counts.items())),
            "b_grade_disputed_hits": {
                k: {"count": agg_b_disputed_counts[k], **b_grade[k]}
                for k in sorted(agg_b_disputed_counts)
            },
        },
        "per_corpus": per_corpus,
        "unmapped_yet_frontier": {
            "rule2_compliance": "all_escaped_or_zero_hit_items_labeled_unmapped_yet",
            "deadwood_count": 0,
            "total_oov_types": len(oov_counts),
            "total_oov_tokens": sum(oov_counts.values()),
            "structural_candidates": unmapped_structural_frontier,
            "open_domain_top_25": unmapped_open_domain_top,
        },
        "zero_morpheme_probes": zero_morpheme_probes,
    }


def _collect_theorem_axioms(receipt: dict[str, Any]) -> dict[str, list[str]]:
    """Collect theorem -> axiom list mappings across common Lean receipt formats."""
    collected: dict[str, list[str]] = {}
    for key in ("authored_theorems", "flagship_theorems", "theorems"):
        block = receipt.get(key)
        if isinstance(block, dict):
            for thm_name, axs in block.items():
                if isinstance(axs, list):
                    collected[str(thm_name)] = [str(a) for a in axs]
                elif isinstance(axs, dict) and isinstance(axs.get("axioms"), list):
                    collected[str(thm_name)] = [str(a) for a in axs["axioms"]]
        elif isinstance(block, list):
            for item in block:
                if isinstance(item, dict) and "name" in item:
                    axs = item.get("axioms", [])
                    collected[str(item["name"])] = [str(a) for a in axs] if isinstance(axs, list) else [str(axs)]
    modules = receipt.get("modules")
    if isinstance(modules, dict):
        for mod_data in modules.values():
            if isinstance(mod_data, dict):
                sub = _collect_theorem_axioms(mod_data)
                collected.update(sub)
    return collected


def run_experiment_2(dag: dict[str, Any], lean_receipt_path: Path) -> dict[str, Any]:
    compounds, singles, b_grade = load_reduction_rules(dag)
    banned_chars = set(extract_cjk(str(dag.get("banned_nicknames", ""))))

    # Validate local reduction table hygiene regardless of Lean receipt presence
    reduction_table_issues: list[str] = []
    for src, tgt, _ in list(compounds) + list(singles):
        if src == tgt and len(src) == 1:
            reduction_table_issues.append(f"trivial_self_reduction:{src}")
        if any(ch in banned_chars for ch in tgt):
            reduction_table_issues.append(f"reduction_target_hits_banned:{src}->{tgt}")

    rel_receipt_path = (
        str(lean_receipt_path.relative_to(REPO_ROOT))
        if lean_receipt_path.is_relative_to(REPO_ROOT)
        else str(lean_receipt_path)
    )

    if not lean_receipt_path.is_file():
        return {
            "experiment": "Experiment 2: Lean Independence & Reduction Cross-Check",
            "mode": "standalone_pre_integration",
            "status": "pending_integration",
            "receipt_path": rel_receipt_path,
            "receipt_found": False,
            "reduction_table_check": {
                "a_grade_compound_count": len(compounds),
                "a_grade_single_count": len(singles),
                "b_grade_disputed_count": len(b_grade),
                "issues": reduction_table_issues,
                "valid": len(reduction_table_issues) == 0,
            },
            "required_at_integration": {
                "axioms_expected": [],
                "padoa_independence_anchors": list(REQUIRED_LEAN_PADOA_ANCHORS),
                "padoa_independence_min_count": REQUIRED_PADOA_MIN_COUNT,
                "diagonal_wall": "stratified_meta_diagonal_wall",
                "fiber_polysemy_theorems": [
                    "slotDisjoint_iff_lossless_polysemy",
                    "same_slot_clique_causes_fw2_leak",
                ],
                "boundary_theorems": [
                    "no_upward_leakage_acyclic",
                    "domain_hijack_breaks_polymorphism",
                ],
            },
            "failures": [],
        }

    try:
        receipt = json.loads(lean_receipt_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return {
            "experiment": "Experiment 2: Lean Independence & Reduction Cross-Check",
            "mode": "integrated_verification",
            "status": "FAILED",
            "receipt_path": rel_receipt_path,
            "receipt_found": True,
            "failures": [f"invalid_json:{exc}"],
        }

    failures: list[str] = list(reduction_table_issues)

    # 1. Status / build hygiene checks
    rec_status = receipt.get("status")
    if rec_status is not None and str(rec_status).lower() not in {"pass", "passed", "ok"}:
        failures.append(f"receipt_status_not_passed:{rec_status}")
    for count_key in ("sorry_count", "warning_count"):
        val = receipt.get(count_key)
        if isinstance(val, int) and val > 0:
            failures.append(f"{count_key}_nonzero:{val}")
    if receipt.get("tampers_checked") is False:
        failures.append("tampers_checked_false")
    mathlib_imports = receipt.get("mathlib_imports")
    if isinstance(mathlib_imports, list) and len(mathlib_imports) > 0:
        failures.append(f"forbidden_mathlib_imports:{mathlib_imports}")

    # 2. Strictly 0-axiom check
    for top_ax_key in ("axioms", "axiom_profile", "axiom_violations"):
        top_axs = receipt.get(top_ax_key)
        if isinstance(top_axs, list) and len(top_axs) > 0:
            failures.append(f"{top_ax_key}_nonempty:{top_axs}")

    thm_axioms = _collect_theorem_axioms(receipt)
    axiom_violating_theorems = {
        name: axs for name, axs in sorted(thm_axioms.items()) if len(axs) > 0
    }
    if axiom_violating_theorems:
        failures.append(f"theorem_axiom_violations:{sorted(axiom_violating_theorems.keys())}")
    if not thm_axioms:
        failures.append("no_theorems_found_in_receipt")

    # 3. Padoa independence theorems check (anchor endpoints + >= 11 independent theorems)
    thm_names = sorted(thm_axioms.keys())
    padoa_matched: list[str] = []
    padoa_missing: list[str] = []
    for req in REQUIRED_LEAN_PADOA_ANCHORS:
        found = [t for t in thm_names if t == req or t.endswith(f".{req}")]
        if found:
            padoa_matched.extend(found)
        else:
            padoa_missing.append(req)
    generic_indep = sorted({t for t in thm_names if "independent" in t.lower()})
    if len(padoa_missing) > 0:
        failures.append(f"missing_padoa_anchor_theorems:{padoa_missing}")
    if len(generic_indep) < REQUIRED_PADOA_MIN_COUNT:
        failures.append(
            f"insufficient_padoa_independence_count:{len(generic_indep)}<{REQUIRED_PADOA_MIN_COUNT}"
        )

    # 4. `slotDisjoint_iff_lossless_polysemy` check
    slot_disjoint_hits = [
        t for t in thm_names
        if t == "slotDisjoint_iff_lossless_polysemy" or t.endswith(".slotDisjoint_iff_lossless_polysemy")
    ]
    if not slot_disjoint_hits:
        failures.append("missing_theorem:slotDisjoint_iff_lossless_polysemy")

    fw2_leak_hits = [
        t for t in thm_names
        if t == "same_slot_clique_causes_fw2_leak" or t.endswith(".same_slot_clique_causes_fw2_leak")
    ]
    diagonal_hits = [
        t for t in thm_names
        if t == "stratified_meta_diagonal_wall" or t.endswith(".stratified_meta_diagonal_wall")
    ]
    reduction_iff_hits = [t for t in thm_names if "_iff_" in t]

    status = "PASS" if len(failures) == 0 else "FAILED"
    receipt_sha = hashlib.sha256(lean_receipt_path.read_bytes()).hexdigest()

    return {
        "experiment": "Experiment 2: Lean Independence & Reduction Cross-Check",
        "mode": "integrated_verification",
        "status": status,
        "receipt_path": rel_receipt_path,
        "receipt_sha256": receipt_sha,
        "receipt_found": True,
        "theorem_count_audited": len(thm_names),
        "axiom_violations": axiom_violating_theorems,
        "padoa_independence": {
            "required_anchors": list(REQUIRED_LEAN_PADOA_ANCHORS),
            "required_min_count": REQUIRED_PADOA_MIN_COUNT,
            "matched_anchors": sorted(padoa_matched),
            "missing_anchors": padoa_missing,
            "all_independent_theorems": generic_indep,
        },
        "fiber_polysemy": {
            "slotDisjoint_iff_lossless_polysemy_found": slot_disjoint_hits,
            "same_slot_clique_causes_fw2_leak_found": fw2_leak_hits,
        },
        "diagonal_wall_found": diagonal_hits,
        "reduction_iff_theorems_found": reduction_iff_hits,
        "reduction_table_check": {
            "a_grade_compound_count": len(compounds),
            "a_grade_single_count": len(singles),
            "b_grade_disputed_count": len(b_grade),
            "issues": reduction_table_issues,
            "valid": len(reduction_table_issues) == 0,
        },
        "failures": failures,
    }


def _classify_fw2_in_text(
    text: str,
    watchlist: tuple[str, ...],
    is_s3_explicit: bool,
) -> list[dict[str, str]]:
    """Classify FW2 watchlist glyph occurrences in a clause or signature."""
    findings: list[dict[str, str]] = []
    for ch in watchlist:
        if ch not in text:
            continue
        if is_s3_explicit:
            findings.append({"char": ch, "classification": "S3_EXPLICIT_BOUNDARY_GUARDED"})
            continue
        if ch in FW2_HARD_NORMATIVE_MODALS:
            findings.append({"char": ch, "classification": "FW2_UNGUARDED_NORMATIVE_MODAL"})
            continue
        if ch == "当":
            findings.append({"char": ch, "classification": "FW2_AMBIGUOUS_DANG_NEEDS_SPLIT"})
            continue
        if ch == "应":
            # Distinguish mathematical correspondence `相应` from deontic `应当/应`
            stripped = text.replace("相应", "")
            if "应" in stripped:
                findings.append({"char": ch, "classification": "FW2_UNGUARDED_NORMATIVE_MODAL"})
            else:
                findings.append({"char": ch, "classification": "SAFE_COMPOUND_CORRESPONDENCE"})
            continue
        if ch == "宁":
            findings.append({"char": ch, "classification": "FW2_PREFERENCE_WATCH"})
            continue
        if ch == "信":
            if "信核" in text or "守信" in text:
                findings.append({"char": ch, "classification": "SAFE_BELIEF_KERNEL_OR_TRUST_BOUNDARY"})
            else:
                findings.append({"char": ch, "classification": "FW2_DUAL_POSITION_WATCH"})
            continue
        if ch == "上":
            findings.append({"char": ch, "classification": "SAFE_ORDER_OR_SUPERMARTINGALE"})
            continue
        if ch == "微":
            findings.append({"char": ch, "classification": "SAFE_INFINITESIMAL_OR_SMALL_PARAM"})
            continue
        findings.append({"char": ch, "classification": "S1_STRUCTURAL_ROLE"})
    return findings


def _classify_hijack_in_text(text: str) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    for ch in sorted(DOMAIN_HIJACK_CHARS):
        if ch not in text:
            continue
        alias = DOMAIN_HIJACK_ALIASES[ch]
        if ch == "易" and ("易[" in text or "¬易[" in text) and "对易" not in text:
            findings.append({"char": ch, "alias": alias, "classification": "NAKED_DOMAIN_HIJACK_YII"})
        elif ch == "退" and "退[" in text and "退相" not in text and "退斜" not in text:
            findings.append({"char": ch, "alias": alias, "classification": "NAKED_DOMAIN_HIJACK"})
        elif ch == "聚" and "聚[" in text and "鞅聚" not in text:
            findings.append({"char": ch, "alias": alias, "classification": "NAKED_DOMAIN_HIJACK"})
        elif ch == "破" and "破[" in text and "扰破" not in text:
            findings.append({"char": ch, "alias": alias, "classification": "NAKED_DOMAIN_HIJACK"})
        elif alias in text:
            findings.append({"char": ch, "alias": alias, "classification": "ALIASED_SAFE"})
        else:
            findings.append({"char": ch, "alias": alias, "classification": "PROCESS_OR_COMPOUND_USE"})
    return findings


def _tier_profile(text: str, tier_a_set: set[str], tier_b_set: set[str], tier_c_set: set[str]) -> dict[str, list[str]]:
    chars = set(extract_cjk(text))
    return {
        "tier_a": sorted(chars & tier_a_set),
        "tier_b": sorted(chars & tier_b_set),
        "tier_c": sorted(chars & tier_c_set),
    }


def run_experiment_3(dag: dict[str, Any]) -> dict[str, Any]:
    watchlist_set = list(FW2_WATCHLIST_CHARS)
    fw2_guard_block = dag.get("fw2_dual_guard")
    if isinstance(fw2_guard_block, dict):
        for k in fw2_guard_block:
            for ch in extract_cjk(str(k)):
                if ch not in watchlist_set:
                    watchlist_set.append(ch)
    elif isinstance(fw2_guard_block, list):
        for item in fw2_guard_block:
            if isinstance(item, dict) and "char" in item:
                for ch in extract_cjk(str(item["char"])):
                    if ch not in watchlist_set:
                        watchlist_set.append(ch)
    watchlist = tuple(watchlist_set)

    tier_a_set = extract_substrate_chars(dag) | set(extract_cjk(SPEC_EXPANDED_S1_STRUCTURAL))
    tier_b_set = set(extract_cjk(SPEC_TIER_B0 + SPEC_TIER_B1))
    tier_c_set = set(extract_cjk(SPEC_TIER_C_20))

    # 1. Audit all `treatise_40` entries
    treatise_entries = dag.get("treatise_40", [])
    treatise_audits: list[dict[str, Any]] = []
    treatise_alerts: list[dict[str, Any]] = []
    fw2_char_hits_treatise: Counter[str] = Counter()

    for entry in treatise_entries:
        cid = str(entry.get("id", ""))
        section = str(entry.get("section", ""))
        l1 = str(entry.get("l1_zh", ""))
        l2 = str(entry.get("l2_lossless", ""))
        combined = f"{l1}\n{l2}"
        is_s3 = "下篇" in section or "道向" in section

        fw2_l1 = _classify_fw2_in_text(l1, watchlist, is_s3)
        fw2_l2 = _classify_fw2_in_text(l2, watchlist, is_s3)
        for f in fw2_l1 + fw2_l2:
            fw2_char_hits_treatise[f["char"]] += 1

        hijacks = _classify_hijack_in_text(l1) + _classify_hijack_in_text(l2)
        tiers = _tier_profile(combined, tier_a_set, tier_b_set, tier_c_set)

        unguarded = [
            f for f in fw2_l1 + fw2_l2
            if f["classification"].startswith("FW2_UNGUARDED") or f["classification"].startswith("FW2_AMBIGUOUS")
        ]
        naked_hijacks = [h for h in hijacks if h["classification"].startswith("NAKED_DOMAIN_HIJACK")]

        audit_status = "GUARDED_S3" if is_s3 else "CLEAN"
        if unguarded:
            audit_status = "FW2_ALERT"
        elif naked_hijacks:
            audit_status = "HIJACK_ALERT"

        rec = {
            "id": cid,
            "section": section,
            "is_s3_boundary_section": is_s3,
            "audit_status": audit_status,
            "fw2_l1_findings": fw2_l1,
            "fw2_l2_findings": fw2_l2,
            "domain_hijack_findings": hijacks,
            "tier_profile": tiers,
        }
        treatise_audits.append(rec)
        if audit_status in {"FW2_ALERT", "HIJACK_ALERT"}:
            treatise_alerts.append(rec)

    # 2. Audit all `native_kernel_bindings` entries
    native_entries = dag.get("native_kernel_bindings", [])
    native_audits: list[dict[str, Any]] = []
    native_alerts: list[dict[str, Any]] = []
    fw2_char_hits_native: Counter[str] = Counter()

    for entry in native_entries:
        thm = str(entry.get("theorem", ""))
        ascii_mirror = str(entry.get("ascii_mirror", ""))
        slot = str(entry.get("rosetta_slot", ""))
        kind = str(entry.get("kind", ""))
        sig = str(entry.get("signature_preview", ""))
        combined = f"{thm}\n{sig}"
        is_f2 = slot == "F2"

        fw2_thm = _classify_fw2_in_text(thm, watchlist, is_f2)
        fw2_sig = _classify_fw2_in_text(sig, watchlist, is_f2)
        for f in fw2_thm + fw2_sig:
            fw2_char_hits_native[f["char"]] += 1

        hijacks = _classify_hijack_in_text(thm) + _classify_hijack_in_text(sig)
        tiers = _tier_profile(combined, tier_a_set, tier_b_set, tier_c_set)

        unguarded = [
            f for f in fw2_thm + fw2_sig
            if f["classification"].startswith("FW2_UNGUARDED") or f["classification"].startswith("FW2_AMBIGUOUS")
        ]
        naked_hijacks = [h for h in hijacks if h["classification"].startswith("NAKED_DOMAIN_HIJACK")]

        audit_status = "GUARDED_S3" if is_f2 else "CLEAN"
        if unguarded:
            audit_status = "FW2_ALERT"
        elif naked_hijacks:
            audit_status = "HIJACK_ALERT"

        rec = {
            "theorem": thm,
            "ascii_mirror": ascii_mirror,
            "rosetta_slot": slot,
            "kind": kind,
            "audit_status": audit_status,
            "fw2_theorem_findings": fw2_thm,
            "fw2_signature_findings": fw2_sig,
            "domain_hijack_findings": hijacks,
            "tier_profile": tiers,
        }
        native_audits.append(rec)
        if audit_status in {"FW2_ALERT", "HIJACK_ALERT"}:
            native_alerts.append(rec)

    # 3. Audit DAG-level 3-tier upward leakage & substrate FW2 conflation
    derived_map = {str(x["char"]): x for x in dag.get("derived", []) if "char" in x}
    upward_leaks: list[dict[str, Any]] = []
    for ch in sorted(tier_b_set):
        if ch in derived_map:
            expr = str(derived_map[ch].get("def_expr", ""))
            leaked_c = sorted({c for c in extract_cjk(expr) if c in tier_c_set})
            if leaked_c:
                upward_leaks.append({
                    "tier_b_char": ch,
                    "def_expr": expr,
                    "tier_c_dependencies": leaked_c,
                })

    substrate_chars = extract_substrate_chars(dag)
    substrate_unguarded_dang = "当" in substrate_chars and not isinstance(fw2_guard_block, (dict, list))

    has_v26_fields = {
        "fw2_dual_guard": isinstance(dag.get("fw2_dual_guard"), (dict, list)),
        "normative_modals_fw2": isinstance(dag.get("normative_modals_fw2"), str)
        or (
            isinstance(dag.get("lexical_substrate"), dict)
            and isinstance(dag["lexical_substrate"].get("normative_modals_fw2"), str)
        ),
        "three_tier_boundary_law": isinstance(dag.get("three_tier_boundary_law"), dict),
        "domain_hijack_registry": isinstance(dag.get("domain_hijack_registry"), (dict, list)),
        "classical_reductions": isinstance(dag.get("classical_reductions"), (dict, list)),
    }

    return {
        "experiment": "Experiment 3: treatise_40 & native_kernel_bindings Slot-Type & FW2 Audit",
        "dag_schema_version": str(dag.get("schema_version", "unknown")),
        "fw2_watchlist_chars": list(watchlist),
        "fw2_watchlist_char_count": len(watchlist),
        "v2_6_schema_features_present": has_v26_fields,
        "substrate_unguarded_dang": substrate_unguarded_dang,
        "tier_b_to_tier_c_upward_leaks": upward_leaks,
        "treatise_40_summary": {
            "total_audited": len(treatise_audits),
            "clean_count": sum(1 for r in treatise_audits if r["audit_status"] == "CLEAN"),
            "guarded_s3_count": sum(1 for r in treatise_audits if r["audit_status"] == "GUARDED_S3"),
            "fw2_alert_count": sum(1 for r in treatise_audits if r["audit_status"] == "FW2_ALERT"),
            "hijack_alert_count": sum(1 for r in treatise_audits if r["audit_status"] == "HIJACK_ALERT"),
            "fw2_watchlist_char_hits": dict(sorted(fw2_char_hits_treatise.items())),
        },
        "native_kernel_bindings_summary": {
            "total_audited": len(native_audits),
            "clean_count": sum(1 for r in native_audits if r["audit_status"] == "CLEAN"),
            "guarded_s3_count": sum(1 for r in native_audits if r["audit_status"] == "GUARDED_S3"),
            "fw2_alert_count": sum(1 for r in native_audits if r["audit_status"] == "FW2_ALERT"),
            "hijack_alert_count": sum(1 for r in native_audits if r["audit_status"] == "HIJACK_ALERT"),
            "fw2_watchlist_char_hits": dict(sorted(fw2_char_hits_native.items())),
        },
        "treatise_40_alerts": treatise_alerts,
        "native_kernel_bindings_alerts": native_alerts,
        "treatise_40_entries": treatise_audits,
        "native_kernel_bindings_entries": native_audits,
    }


def render_markdown_report(report: dict[str, Any]) -> str:
    exp1 = report["experiment_1"]
    exp2 = report["experiment_2"]
    exp3 = report["experiment_3"]
    agg = exp1["aggregate"]

    lines: list[str] = [
        "# 非领域结构基底 P2-2 三项预注册可证伪击穿实验报告",
        "",
        f"> **总认证状态（Firewall 1 / Rule 2）：** `{report['overall_certification']}`",
        f"> **DAG 基线版本：** `schema_version = {report['dag_schema_version']}`",
        f"> **实验二集成状态：** `{exp2['status']}` (`{exp2['mode']}`)",
        "",
        "---",
        "",
        "## 实验一：留出古汉语语料双盲式结构覆盖与零形位击穿测试",
        "",
        "覆盖语料：`《墨经》六篇`（`MI1-S-{JS,JX,SS,SX,DQ,XQ}`）+ `《春秋左氏传·宣公》` + `06-CLASSICAL-TEXTS.md` 直接引文。",
        "",
        "### 1.1 汇总覆盖对比（总字频 & 域无关结构算子 (FW) 覆盖）",
        "",
        "| 词集层级 | 词数 | 总字频覆盖 | 域无关结构算子 (FW) 覆盖 | 独立字种覆盖 |",
        "|---|---:|---:|---:|---:|",
        f"| 现行 DAG 基底 (`baseline_substrate`) | {exp1['vocab_sizes']['baseline_substrate']} | {agg['baseline_substrate']['token_coverage_pct']}% | {agg['baseline_substrate']['fw_coverage_pct']}% | {agg['baseline_substrate']['type_coverage_pct']}% |",
        f"| 现行 DAG 闭集 (`baseline_closed_vocab`) | {exp1['vocab_sizes']['baseline_closed_vocab']} | {agg['baseline_closed_vocab']['token_coverage_pct']}% | {agg['baseline_closed_vocab']['fw_coverage_pct']}% | {agg['baseline_closed_vocab']['type_coverage_pct']}% |",
        f"| 扩展非领域结构基底（归约前） | {exp1['vocab_sizes']['expanded_structural_basis']} | {agg['expanded_structural_basis']['token_coverage_pct']}% | {agg['expanded_structural_basis']['fw_coverage_pct']}% | {agg['expanded_structural_basis']['type_coverage_pct']}% |",
        f"| **扩展结构基底 + A 级古籍归约** | **{exp1['vocab_sizes']['expanded_structural_basis']}** | **{agg['expanded_structural_basis_with_a_reductions']['token_coverage_pct']}%** (`+{agg['delta_substrate_token_pp']} pp`) | **{agg['expanded_structural_basis_with_a_reductions']['fw_coverage_pct']}%** (`+{agg['delta_substrate_fw_pp']} pp`) | **{agg['expanded_structural_basis_with_a_reductions']['type_coverage_pct']}%** |",
        f"| 扩展全闭集 + A 级古籍归约 | {exp1['vocab_sizes']['expanded_closed_vocab']} | {agg['expanded_closed_vocab_with_a_reductions']['token_coverage_pct']}% | {agg['expanded_closed_vocab_with_a_reductions']['fw_coverage_pct']}% | {agg['expanded_closed_vocab_with_a_reductions']['type_coverage_pct']}% |",
        "",
        f"- **A 级共识归约触发总次数：** `{agg['a_grade_reductions_total_fired']}` 次（规则数：复音 `{exp1['vocab_sizes']['a_grade_compound_rules']}` + 单字 `{exp1['vocab_sizes']['a_grade_single_rules']}`）",
        f"- **B 级争议归约观察哨：** `{json.dumps(agg['b_grade_disputed_hits'], ensure_ascii=False)}`",
        "",
        "### 1.2 分语料明细",
        "",
        "| 语料 | 总汉字词元 | 基线基底覆盖 (`FW`) | 扩展基底+A级归约 (`FW`) | 触发归约数 |",
        "|---|---:|---:|---:|---:|",
    ]
    for corp in exp1["per_corpus"]:
        b = corp["baseline_substrate"]
        e = corp["expanded_structural_basis_with_a_reductions"]
        lines.append(
            f"| {corp['title']} | {b['total_tokens']} | {b['token_coverage_pct']}% (`{b['fw_coverage_pct']}%`) | "
            f"{e['token_coverage_pct']}% (`{e['fw_coverage_pct']}%`) | {corp['a_grade_reductions_fired']} |"
        )

    lines.extend([
        "",
        "### 1.3 Rule 2 `unmapped_yet_frontier`（严禁标为「死字」）与零形位探测",
        "",
        f"- **`deadwood_count`：** `{exp1['unmapped_yet_frontier']['deadwood_count']}`（全部逃逸与零命中候选一律标注为 `unmapped_yet`）",
        f"- **残余 OOV 字种 / 词元：** `{exp1['unmapped_yet_frontier']['total_oov_types']}` 种 / `{exp1['unmapped_yet_frontier']['total_oov_tokens']}` 次",
        f"- **结构算子逃逸前沿（`structural_candidates`，前 15 项）：** "
        + ", ".join(
            f"`{x['char']}`({x['count']}{'·禁用表冲突' if x['banned_nickname_collision'] else ''})"
            for x in exp1["unmapped_yet_frontier"]["structural_candidates"][:15]
        ),
        "",
        "| 语料 | 使动候选 (`使动`) | 意动候选 (`意动`) | 名作状候选 (`名作状`) |",
        "|---|---:|---:|---:|",
    ])
    for zp in exp1["zero_morpheme_probes"]:
        lines.append(
            f"| `{zp['corpus_id']}` | {zp['causative_shidong']['count']} | "
            f"{zp['putative_yidong']['count']} | {zp['noun_adverbial_mingzuozhuang']['count']} |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 实验二：Lean Padoa 独立性、归约等价与多义无损编码交叉检验",
        "",
        f"- **模式：** `{exp2['mode']}` · **状态：** `{exp2['status']}`",
        f"- **收据路径：** `{exp2['receipt_path']}` (`receipt_found = {exp2['receipt_found']}`)",
        f"- **本地归约表校验：** A 级复音 `{exp2['reduction_table_check']['a_grade_compound_count']}` + 单字 `{exp2['reduction_table_check']['a_grade_single_count']}` · B 级 `{exp2['reduction_table_check']['b_grade_disputed_count']}` · 问题 `{len(exp2['reduction_table_check']['issues'])}`",
    ])
    if exp2["receipt_found"] and exp2["status"] in {"PASS", "FAILED"}:
        lines.append(
            f"- **已审计定理数：** `{exp2.get('theorem_count_audited', 0)}` · **公理违规：** `{len(exp2.get('axiom_violations', {}))}` · **Padoa 缺失：** `{exp2.get('padoa_independence', {}).get('missing', [])}`"
        )
    if exp2.get("failures"):
        lines.append(f"- **失败项：** `{exp2['failures']}`")

    t40 = exp3["treatise_40_summary"]
    nkb = exp3["native_kernel_bindings_summary"]
    lines.extend([
        "",
        "---",
        "",
        "## 实验三：`treatise_40`（40 条）与 `native_kernel_bindings`（61 条）位型与 Firewall-2 全审",
        "",
        f"- **FW2 双面字监控表（{exp3['fw2_watchlist_char_count']} 字）：** `{''.join(exp3['fw2_watchlist_chars'])}`",
        f"- **v2.6.0 Schema 特性在位情况：** `{json.dumps(exp3['v2_6_schema_features_present'], ensure_ascii=False)}`",
        f"- **基底未隔离 `当` 警报：** `{exp3['substrate_unguarded_dang']}`",
        f"- **Tier B → Tier C 向上泄漏（`derived` 定义式）：** `{len(exp3['tier_b_to_tier_c_upward_leaks'])}` 项 "
        + (
            "(" + ", ".join(f"`{x['tier_b_char']}→{''.join(x['tier_c_dependencies'])}`" for x in exp3["tier_b_to_tier_c_upward_leaks"]) + ")"
            if exp3["tier_b_to_tier_c_upward_leaks"]
            else ""
        ),
        "",
        "| 审计对象 | 总数 | CLEAN | GUARDED_S3 | FW2_ALERT | HIJACK_ALERT |",
        "|---|---:|---:|---:|---:|---:|",
        f"| `treatise_40` | {t40['total_audited']} | {t40['clean_count']} | {t40['guarded_s3_count']} | {t40['fw2_alert_count']} | {t40['hijack_alert_count']} |",
        f"| `native_kernel_bindings` | {nkb['total_audited']} | {nkb['clean_count']} | {nkb['guarded_s3_count']} | {nkb['fw2_alert_count']} | {nkb['hijack_alert_count']} |",
        "",
    ])
    if exp3["native_kernel_bindings_alerts"]:
        lines.append("### 3.1 `native_kernel_bindings` 领域劫持 / FW2 警报明细")
        lines.append("")
        for al in exp3["native_kernel_bindings_alerts"]:
            lines.append(
                f"- `{al['theorem']}` (`{al['rosetta_slot']}`, `{al['audit_status']}`): "
                f"hijacks={al['domain_hijack_findings']} fw2={al['fw2_theorem_findings'] + al['fw2_signature_findings']}"
            )
        lines.append("")

    return "\n".join(lines)


def run_suite(
    dag_path: Path,
    lean_receipt_path: Path,
    corpus_root: Path,
) -> dict[str, Any]:
    dag = json.loads(dag_path.read_text(encoding="utf-8"))
    exp1 = run_experiment_1(dag, corpus_root)
    exp2 = run_experiment_2(dag, lean_receipt_path)
    exp3 = run_experiment_3(dag)
    return {
        "suite_version": "1.0.0",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "dag_path": str(dag_path.relative_to(REPO_ROOT)) if dag_path.is_relative_to(REPO_ROOT) else str(dag_path),
        "dag_schema_version": str(dag.get("schema_version", "unknown")),
        "experiment_1": exp1,
        "experiment_2": exp2,
        "experiment_3": exp3,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run SB1 P2-2 3-Experiment Non-Domain Structural Basis Falsification Suite."
    )
    parser.add_argument("--dag", type=Path, default=DEFAULT_DAG_PATH, help="Path to daoli-glyph-dag.json")
    parser.add_argument(
        "--lean-receipt",
        type=Path,
        default=DEFAULT_LEAN_RECEIPT_PATH,
        help="Path to structural-basis-verification.json",
    )
    parser.add_argument("--corpus-root", type=Path, default=REPO_ROOT, help="Repository root containing sources/")
    parser.add_argument("--output-json", type=Path, default=DEFAULT_OUTPUT_JSON, help="Output JSON report path")
    parser.add_argument("--output-md", type=Path, default=DEFAULT_OUTPUT_MD, help="Output Markdown report path")
    parser.add_argument("--check-only", action="store_true", help="Do not write output files; validate only")
    args = parser.parse_args(argv)

    report = run_suite(
        dag_path=args.dag.resolve(),
        lean_receipt_path=args.lean_receipt.resolve(),
        corpus_root=args.corpus_root.resolve(),
    )

    if not args.check_only:
        args.output_json.parent.mkdir(parents=True, exist_ok=True)
        args.output_json.write_text(
            json.dumps(report, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        args.output_md.parent.mkdir(parents=True, exist_ok=True)
        args.output_md.write_text(render_markdown_report(report), encoding="utf-8")

    exp1 = report["experiment_1"]["aggregate"]
    exp2 = report["experiment_2"]
    exp3 = report["experiment_3"]
    print(
        f"SB1 Falsification ({report['overall_certification']}): "
        f"Exp1 token={exp1['baseline_substrate']['token_coverage_pct']}%->{exp1['expanded_structural_basis_with_a_reductions']['token_coverage_pct']}% "
        f"FW={exp1['baseline_substrate']['fw_coverage_pct']}%->{exp1['expanded_structural_basis_with_a_reductions']['fw_coverage_pct']}% | "
        f"Exp2={exp2['status']} | "
        f"Exp3 treatise={exp3['treatise_40_summary']['total_audited']} native={exp3['native_kernel_bindings_summary']['total_audited']} "
        f"native_alerts={len(exp3['native_kernel_bindings_alerts'])}"
    )

    if exp2["status"] == "FAILED":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
