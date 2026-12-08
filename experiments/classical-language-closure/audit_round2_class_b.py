#!/usr/bin/env python3
"""Deterministic 181-row Round-2 Class-乙 (乙类候选) closure audit (Track CLF1, `-B -O`-safe).

Inspects the three Round-2 corpus/classify TSV pairs in
`_process/research/2026-10-05-generative-foundation-review/root-foundation/development/one-unfolding-root/`:
  - `chengweishi.tsv` (36 Class-乙 candidates)
  - `wujiaozhang-liuxiang.tsv` (51 Class-乙 candidates)
  - `zhonglun-2.tsv` (94 Class-乙 candidates; 中论第10/17/19/24品)

Classifies all 181 candidates into the 6 Track CLF1 closure outcomes:
  - `unconditional_grammar_theorem`
  - `conditional_premise_Z`
  - `countermodel_refuted`
  - `evaluative_ding`
  - `inexpressible_needs_extension`
  - `misclassified_def`

Emits `ROUND2-CLASS-B-AUDIT.tsv` and `ROUND2-CLASS-B-CLOSURE.md`.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
ONE_UNFOLDING = (
    REPO_ROOT
    / "_process"
    / "research"
    / "2026-10-05-generative-foundation-review"
    / "root-foundation"
    / "development"
    / "one-unfolding-root"
)
CORPUS_DIR = ONE_UNFOLDING / "corpus"
CLASSIFY_DIR = ONE_UNFOLDING / "classify"

OUTCOME_SET = frozenset({
    "unconditional_grammar_theorem",
    "conditional_premise_Z",
    "countermodel_refuted",
    "evaluative_ding",
    "inexpressible_needs_extension",
    "misclassified_def",
})

ROUND2_TEXTS: tuple[tuple[str, str, str], ...] = (
    ("chengweishi", "《成唯識論》T1585", "卷第一至第四（相續、種子、瀑流、三法展轉）"),
    ("wujiaozhang-liuxiang", "《華嚴五教章》T1866", "卷第四・六相圓融義"),
    ("zhonglun-2", "《中論》T1564（第二輪）", "觀燃可燃品第十、觀業品第十七、觀時品第十九、觀四諦品第二十四"),
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# Tuple schema: (outcome, family, lean_anchor, premise_or_obstruction, rationale)
AuditSpec = tuple[str, str, str, str, str]


AUDIT_SPECS: dict[str, AuditSpec] = {
    # =========================================================================
    # 1. 《成唯識論》 (36 Class-乙 candidates)
    # =========================================================================
    "CWS-P1-008": (
        "conditional_premise_Z",
        "G16-无定性",
        "Becoming.«定性之判»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "從緣生故無自性（如幻有）在文法中讀作依緣而無自性定住；須不自緣之前提始成立，幻有之本體義記為失。",
    ),
    "CWS-P1-012": (
        "unconditional_grammar_theorem",
        "G17-显隐随类",
        "Becoming.«平等无异»",
        "無（以常無變讀作細類為一）",
        "若「常無變」即所分之細類為全類「一」，則前後無異（無從生異之空間），對一切載體成立。",
    ),
    "CWS-P1-013": (
        "unconditional_grammar_theorem",
        "G17-显隐随类",
        "Becoming.«平等无异»",
        "無（CWS-P1-012 對稱側）",
        "與 CWS-P1-012 同律，恆常無變下前亦如後，無從分異。",
    ),
    "CWS-P1-016": (
        "inexpressible_needs_extension",
        "Ext-体用依持",
        "—",
        "缺「體/用」本體不離關係之延伸",
        "「用不離體故常」依「體常則用常」之體用本體層；根文法只有關係與類，不立實體性之「體/用」。",
    ),
    "CWS-P1-017": (
        "inexpressible_needs_extension",
        "Ext-体用依持",
        "—",
        "缺「體/用」本體不離關係之延伸",
        "「體不離用故非常」為 CWS-P1-016 逆向，同依「體/用」實體層，須延伸方能表出。",
    ),
    "CWS-P1-022": (
        "countermodel_refuted",
        "CLF-Huayan/G16",
        "DaoliGrammar.ClassicalClosure.clf1_unchanging_self_loop_countermodel",
        "反例：Unit 上自緣 R () () 有能生步而無細類變易",
        "無條件讀「無變易 ⇒ 不能造業受果（無緣步）」不成立；自緣環 R () () 有動步而恆不變（須不自緣＋異步）。",
    ),
    "CWS-P1-023": (
        "unconditional_grammar_theorem",
        "G16-定性与常",
        "Becoming.«有亡之续则不有常»",
        "無（變易讀作有細類之異/亡）",
        "沿緣有細類變易（x ≠ y 或 ¬ E_fine x y）即與單一無變之「常」相斥，對一切載體成立。",
    ),
    "CWS-P1-027": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«有成坏当且仅当不自缘»",
        "Z: 不自缘 (∀ z, ¬ R z z) 且生死讀作同一類下之生滅",
        "在「不自緣」前提下，有緣方有同一類下之生滅流轉；無生滅則無沿緣之流轉。",
    ),
    "CWS-P1-028": (
        "evaluative_ding",
        "Ding-评价/厌求",
        "—",
        "丁：苦、厭捨、求趣涅槃屬價值與解脫取向",
        "以「非苦所惱」「何為厭捨求趣涅槃」為結，屬苦樂與厭求之評價（06-CLASSICAL-TEXTS.md §四歸丁例）。",
    ),
    "CWS-P1-037": (
        "inexpressible_needs_extension",
        "Ext-假实/现量",
        "—",
        "缺「假非實」與「現量得」之認識—本體謂詞",
        "「多事成故應假非實、如何現量得」結合多體聚散與現量認識判準，超出無名無實有謂詞之文法。",
    ),
    "CWS-P1-038": (
        "inexpressible_needs_extension",
        "Ext-实有/本事",
        "—",
        "缺數論「實有/本事」本體原子概念",
        "「若是實有應如本事非三合成」針對數論三德實有之本體設準，非關係文法能表。",
    ),
    "CWS-P2-032": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«非一非异»",
        "Z: 不自缘 (∀ z, ¬ R z z)；且「體用」改讀作粗細二類",
        "種子與本識/果「不一不異」在粗細二類與不自緣下與 «非一非异» 同構，原文本所依之「體用」非類之據。",
    ),
    "CWS-P3-015": (
        "countermodel_refuted",
        "CLF-Huayan/G16",
        "DaoliGrammar.ClassicalClosure.clf1_unchanging_self_loop_countermodel",
        "反例：自緣環下不轉變仍有能生步；加不自緣始成 clf1_yogacara_productive_requires_change_conditional",
        "無條件讀「常無轉變 ⇒ 無能生用」被自緣反模型駁倒；須補入不自緣前提方得能生必有異。",
    ),
    "CWS-P3-019": (
        "inexpressible_needs_extension",
        "CLF-CoPresent/现在实有",
        "DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent",
        "缺「現在有體 / 未生已滅無體」與 CoPresent 同在選擇",
        "「未生、已滅無自體故，現在時可有因用」立現在實有與因果俱有之同在关系，與基礎文法載體無時態特權相分。",
    ),
    "CWS-P3-023": (
        "misclassified_def",
        "Def-甲定义",
        "Becoming.«续»",
        "實屬甲類定義（06-CLASSICAL-TEXTS.md L216 已歸甲）",
        "「此顯種子自類相生」定義「等流 / 自類相生」為在自類下之續，應歸甲而非乙。",
    ),
    "CWS-P3-031": (
        "unconditional_grammar_theorem",
        "G09-依则离无",
        "Becoming.«所依无则依者无»",
        "無（所待緣讀作 R 之前項依待）",
        "若果依待於所待緣（依 R P Q），所待緣缺則果不頓生，屬 «所依无则依者无» 之無條件律。",
    ),
    "CWS-P3-076": (
        "conditional_premise_Z",
        "G10-相由俱有",
        "DaoliGrammar.ClassicalClosure.clf1_yogacara_mutual_ring_vs_acyclic",
        "Z: 容許有環之互緣模型（與無環前提 ZL-07-066 相斥）",
        "三法展轉因果同時（如炷生焰、如蘆束）依「緣可互為且同時」之模型條件，無環模型下反被排除。",
    ),
    "CWS-P4-014": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«四相俱时»",
        "Z: 不自缘 ∧ 粗類有前有後（恒轉讀作「住」於粗類而「生滅」於細類）",
        "「恒轉」之所以「非斷非常」，須具不自緣前提（否則自緣亦住而不異）及粗類有後。",
    ),
    "CWS-P4-018": (
        "evaluative_ding",
        "Ding-评价/漂溺",
        "—",
        "丁／庚：瀑流之喻兼「漂溺有情令不出離」之解脫評價",
        "句子結構以瀑流為喻（庚），末以「漂溺有情令不出離」作解脫價值判斷（原 TSV note 已標「喻；兼丁」）。",
    ),
    "CWS-P4-023": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«因灭而续»",
        "Z: 不自缘 (∀ z, ¬ R z z) 且 R x y ∧ E x y",
        "「果生故非斷，因滅故非常」正是 «因灭而续» 之原型，只在無自緣前提下因於細類亡而粗類續。",
    ),
    "CWS-P4-032": (
        "inexpressible_needs_extension",
        "CLF-CoPresent/灭生同时",
        "DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent",
        "缺「前因滅位後果即生」之同時對齊模型（如秤兩頭低昂時等）",
        "對中觀第二角採「滅生同時、不假去來」之回答，須外加 CoPresent / 時刻對齊結構，非基礎 (R, E) 可表。",
    ),
    "CWS-P4-042": (
        "inexpressible_needs_extension",
        "Ext-假施设/离言",
        "—",
        "缺「假施設 / 離言」之元語言命名謂詞",
        "「因果等言皆假施設」論及語詞施設之名相地位，同第一輪 ZL-01-104（文法有類而無名）。",
    ),
    "CWS-P4-050": (
        "conditional_premise_Z",
        "G10/F-Prec-一念二时",
        "Becoming.«缘先果后当且仅当无环»",
        "Z: 無環與「一念」讀作不可包含嚴格先後二時之單點",
        "若「一念」讀作俱有叢，無「無環＋單點」前提則仍可「有隔不同」（參 JSZ-P-07-029）；僅在單時約束下不納二時。",
    ),
    "CWS-P4-051": (
        "countermodel_refuted",
        "G13/G16-生灭并立",
        "Becoming.«生亡并之例»",
        "反例：孤立點同時滿足 «生» 與 «亡»；僅當生滅為補謂詞 P / ¬P 時不俱",
        "若將生、滅讀作文法之 «生» 與 «亡»，孤立之物既生且亡（«生亡并之例»）；故「生滅不同時」非無條件成立。",
    ),
    "CWS-P4-052": (
        "conditional_premise_Z",
        "G18-标与其补",
        "Becoming.«是不俱当»",
        "Z: 生滅讀作互斥二分謂詞且現在/未來互斥",
        "在「生、滅互斥」與「現在、未來互斥」之前提下，滅在現在即排斥生在現在（¬ (P ∧ ¬ P)）。",
    ),
    "CWS-P4-054": (
        "conditional_premise_Z",
        "G18-标与其补",
        "Becoming.«相待之还当且仅当双非可还»",
        "Z: 滅與生互為補謂詞且滿足雙非消去（或二值判定）",
        "從「滅若非無（¬¬ 滅）」推出「生應非有（¬ 生）」須互為補且雙非穩定（直覺主義下 ¬¬ ¬P → ¬P 雖成，生滅互補仍為前提）。",
    ),
    "CWS-P4-055": (
        "conditional_premise_Z",
        "G18-标与其补",
        "Becoming.«是不俱当»",
        "Z: 現有/現無讀作 P 與 ¬ P 且「體一」傳遞二相",
        "在生為現有、滅為現無之前提下，二相不可同屬於同一主詞而不致矛盾。",
    ),
    "CWS-P4-056": (
        "unconditional_grammar_theorem",
        "G17-显隐随类",
        "Becoming.«平等无异»",
        "無（載體相等 Eq 之不可分辨性：若 x = y 則不異時）",
        "「生、滅若一，時應無二」屬載體相等之代換性（congruence of Eq）：同一者不可分屬二異位。",
    ),
    "CWS-P4-057": (
        "inexpressible_needs_extension",
        "Ext-体用同一",
        "—",
        "缺「體同 / 相異」之實體本體模型",
        "「生、滅若異，寧說體同」辯難實體「體」與作用相「生滅」之同一性，超越關係與類文法。",
    ),
    "CWS-P4-058": (
        "inexpressible_needs_extension",
        "Ext-体与现在",
        "—",
        "缺單一實體「體」與時態「俱現在有」謂詞",
        "總結生滅不俱在現在同依一體（依於 P4-050..057 之時態與實體前提）。",
    ),
    "CWS-P5-007": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«非一非异»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "在「不自緣」下，凡有因果緣步 R x y 者必非同一（體非一），區別於勝性轉變說。",
    ),
    "CWS-P5-008": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«念念灭当且仅当无自缘»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "「能依、所依俱生滅」即一切成員皆於同一之類下生且滅，恰當且僅當無物自緣（不自緣前提）。",
    ),
    "CWS-P6+P7+P8-012": (
        "unconditional_grammar_theorem",
        "G10-相由俱有",
        "Becoming.«相由则俱有»",
        "無（於「一」類下三者成環即得 «住» 與 «不穷»）",
        "壽、煖、識三法更互依持（3-環），在粗類「一」下每個環員皆有前且有後，直接構成 «住»。",
    ),
    "CWS-P6+P7+P8-052": (
        "unconditional_grammar_theorem",
        "G10-相由俱有",
        "DaoliGrammar.ClassicalClosure.clf1_yogacara_mutual_ring_vs_acyclic",
        "無（二元互緣於「一」下即成環而住；「俱時」另屬模型選擇）",
        "識與名色展轉相依（R x y ∧ R y x），無條件成二元環與 «俱有»；所帶「俱時而轉」義則歸於 CoPresent 選擇。",
    ),
    "CWS-P6+P7+P8-054": (
        "unconditional_grammar_theorem",
        "G10-相由俱有",
        "DaoliGrammar.ClassicalClosure.clf1_yogacara_mutual_ring_vs_acyclic",
        "無（二元互緣之環結構與兩向有常則通）",
        "「更互為緣、不相捨離」即二元對稱互依環，於「一」下每員皆住且不窮（同 CWS-P6+P7+P8-052）。",
    ),
    "CWS-P6+P7+P8-083": (
        "inexpressible_needs_extension",
        "CLF-CoPresent/现在实有",
        "DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent",
        "缺「過去已滅非食（唯現在有體用）」之時態存在限定",
        "「過去非食（體用非現在攝）」要求過去者不具因果作用，與基礎文法無現在特權及可跨步成緣相分。",
    ),
    # =========================================================================
    # 2. 《華嚴五教章・六相圓融義》 (51 Class-乙 candidates)
    # =========================================================================
    "WJZ-P1-026": (
        "inexpressible_needs_extension",
        "CLF-Huayan/相即自在",
        "—",
        "缺「一成一切成」之全稱相即（互含無礙）算子",
        "「行德即一成一切成」要求單一德成即全體萬行並成，超出二粒度之類等同與依待律（TSV 原標置信低）。",
    ),
    "WJZ-P1-027": (
        "inexpressible_needs_extension",
        "CLF-Huayan/相即自在",
        "—",
        "缺「一顯一切顯」之全稱相即算子",
        "與 WJZ-P1-026 同為華嚴一即一切之全稱相即命題，文法僅能表二粒度共容而無一多互攝。",
    ),
    "WJZ-P1-029": (
        "inexpressible_needs_extension",
        "CLF-CoPresent/CLF-Huayan",
        "DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent",
        "缺「因果同時」與「相即自在」之擴展關係",
        "「六相鎔融，因果同時，相即自在」同時要求 CoPresent 同在關係與全稱相即，非純 (R, E) 可表。",
    ),
    "WJZ-P1-035": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: 「即」讀作粗類 E_coarse（此舍）下共類，非載體相等 Eq",
        "「椽即是舍」只在粗類（E_coarse）同位義下讀通，不可讀為部分等於整體之載體相等。",
    ),
    "WJZ-P1-037": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: 全力獨作前提（WholeFormed 依賴全體各分皆不缺）",
        "「椽全自獨能作舍」依於「少一分則整體不成」之全條件必要假設（由必要條件轉讀為全能作舍）。",
    ),
    "WJZ-P1-038": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed parts active（舍之形成以每一必要椽為前提）",
        "「若離於椽，舍即不成」由 clf1_huayan_remove_rafter_breaks_whole 證出：缺一椽則全舍不立。",
    ),
    "WJZ-P1-039": (
        "countermodel_refuted",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "反例：唯有單椽而缺他緣（瓦等未成）時「得椽」不能得「舍」",
        "「若得椽時即得舍矣」把必要條件反推為充分條件；在多緣共成結構中單有一分不足以成全體。",
    ),
    "WJZ-P1-048": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed 以諸緣各自全力（active p）為必要條件",
        "若各緣皆「少力」（不滿足成舍所需之全力條件），則全舍不成（即華嚴所謂「斷」）。",
    ),
    "WJZ-P1-049": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無因不有前提（∀ y, ¬¬ ∃ x, R x y）",
        "「無因有故，是其常也」以「全舍不能無因自有」為前提（即 G08 模型前提，非無條件文法定理）。",
    ),
    "WJZ-P1-050": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed 與去一椽即不滿足全成條件",
        "以歸謬法陳述 WJZ-P1-038 之逆否：若全成不依於每一分，則去一椽時舍應猶在。",
    ),
    "WJZ-P1-053": (
        "unconditional_grammar_theorem",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_broken_house_persists_coarse",
        "無（二粒度「好舍」細類亡而「破舍」粗類可續）",
        "「但是破舍，無好舍也」正是細類亡而粗類不必亡之二粒度實證（clf1_huayan_broken_house_persists_coarse）。",
    ),
    "WJZ-P1-054": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: 「即」讀作粗類 E_coarse 共位且 WholeFormed 歸功於每一必要緣",
        "承 P1-053 而復歸「椽即是舍」，需粗類共位之讀法前提。",
    ),
    "WJZ-P1-056": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: 總相與別相於粗類 E_coarse 下互攝",
        "「總並是椽」為「椽即是舍」之逆向讀法，只在粗類功能共位前提下成立。",
    ),
    "WJZ-P1-058": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed parts active（每分皆屬必要部分）",
        "「去却椽即無舍故」即 clf1_huayan_remove_rafter_breaks_whole 之核心命題。",
    ),
    "WJZ-P1-059": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeDependentNaming（瓦等緣名依於全舍成）＋ E_coarse 共位",
        "「舍壞故不名板瓦等，是故板瓦等即是椽」依雙重前提：部分之命名依於全體已成，且共居粗類。",
    ),
    "WJZ-P1-060": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed ＋ WholeDependentNaming",
        "「若不即椽者，舍即不成，椽瓦等並皆不成」依於全舍必要條件與緣名相待前提。",
    ),
    "WJZ-P1-061": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: 由粗類共成推出功能相即之讀法",
        "「今既並成，故知相即耳」從共成歸入粗類 E_coarse 之同位讀法。",
    ),
    "WJZ-P1-062": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: 凡緣起共成者皆入同一粗類 E_coarse（末句「難思出過情量」兼丁）",
        "「一切緣起法不成則已，成則相即」若將相即讀作共入粗類，須全稱共成前提；「難思」屬讚歎（丁）。",
    ),
    "WJZ-P1-065": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep ＋ WholeFormed",
        "「無別時即無總」依於「總必須由可分辨之諸別構成」之前提，無此前提則單一全類亦可無別而立。",
    ),
    "WJZ-P1-067": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: 總別相須（WholeFormed ＋ WholeDependentNaming）",
        "「本以別成總……別者即以總成別」構成總別雙向相須環，須同時立整體依部分、部分依整體兩前提。",
    ),
    "WJZ-P1-069": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: 總即別（粗細二類共立於同一成舍關係）",
        "「由總即別故，是故得成總」依於粗細雙粒度並存且共成之結構前提。",
    ),
    "WJZ-P1-070": (
        "misclassified_def",
        "Def-甲定义",
        "—",
        "實屬甲類定義（界說「總相」）",
        "「如椽即是舍，故名總相」以「故名總相」下定義（甲），非由定義推出之定理。",
    ),
    "WJZ-P1-071": (
        "misclassified_def",
        "Def-甲定义",
        "—",
        "實屬甲類定義（界說「別相」）",
        "「即是椽，故名別相」與 P1-070 成對下定義（甲）。",
    ),
    "WJZ-P1-072": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeDependentNaming（緣名依全體）",
        "「若不即舍，不是椽」依於「未成舍時不名椽」（WJZ-P1-041/044）之依待命名定義前提。",
    ),
    "WJZ-P1-073": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed（舍依於每一椽）",
        "「若不即椽，不是舍」依於舍必須由椽成之整體依部分前提。",
    ),
    "WJZ-P1-076": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: 總別相即（WholeDependentNaming）",
        "「秖由相即，是故成別」依於整體與部分互相界定之前提。",
    ),
    "WJZ-P1-077": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed（總不離別）",
        "「總在別外，故非總也」依於總不能離其所統諸別而獨存之前提。",
    ),
    "WJZ-P1-078": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeDependentNaming（別不離總）",
        "「別在總外，故非別也」依於部分名義離於整體則失其為緣之前提。",
    ),
    "WJZ-P1-082": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeFormed（無別椽瓦則不成總舍）",
        "缺別相諸緣則總相不立（斷），屬 WJZ-P1-065 之擴展形式。",
    ),
    "WJZ-P1-083": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無因不有前提",
        "「無別椽瓦而有總舍，無因有舍，是常過」與 P1-049 同依 G08「無緣不起」模型前提。",
    ),
    "WJZ-P1-089": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible",
        "Z: WholeNeedsCoarseUnity（共成舍要求於粗類 E_coarse 下同）",
        "若諸緣彼此違背不入同一粗類 E_coarse，則不成總舍。",
    ),
    "WJZ-P1-090": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無因不有前提",
        "「相違不作舍而執有舍，無因有舍」同依 G08 模型前提。",
    ),
    "WJZ-P1-093": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep（同依於異，比一般二粒度並存更強）",
        "「秖由異故，所以同耳」於 clf1_huayan_tong_of_yi_conditional 證出：需先設 CoarseDependsOnFineSep 前提，否則同可無異。",
    ),
    "WJZ-P1-094": (
        "countermodel_refuted",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_not_necessarily_yi",
        "反例：E_coarse = E_fine = 一 時「不異」仍保「同」；須 CoarseDependsOnFineSep ＋實物建舍條件",
        "無條件讀「不異 ⇒ 失齊同成舍義」被 clf1_huayan_tong_not_necessarily_yi 駁倒（須額外工程異材前提）。",
    ),
    "WJZ-P1-102": (
        "countermodel_refuted",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_not_necessarily_yi",
        "反例：缺乏 CoarseDependsOnFineSep 時「不異」不摧毀粗類同",
        "同 P1-094，無條件下細類不異仍容許粗類同；加 CoarseDependsOnFineSep 始成立。",
    ),
    "WJZ-P1-103": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無因不有前提",
        "「壞緣不成舍而執有舍，無因有舍」依 G08 模型前提。",
    ),
    "WJZ-P1-105": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep ＋ WholeFormed",
        "「成相互成」指成相（E_coarse）與壞相（¬ E_fine / 各住自法）互為條件，須顯式前提。",
    ),
    "WJZ-P1-107": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: 諸緣各住自法（細類不泯 ¬ E_fine / CoarseDependsOnFineSep）",
        "「秖由椽等諸緣不作故，舍義得成」為成依於壞之核心句：整體之成以部分保持各自自法為前提。",
    ),
    "WJZ-P1-109": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep（椽失自法則舍不成）",
        "P1-107 之逆否表述：若部分泯入整體而失細類自法，則全舍不成。",
    ),
    "WJZ-P1-110": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: 不作（各住自法）使諸緣現前而成舍",
        "由諸緣不作自守自法而得諸緣俱現成舍，同依 P1-107 前提。",
    ),
    "WJZ-P1-111": (
        "unconditional_grammar_theorem",
        "F-Corr-相待",
        "Becoming.«能所相待»",
        "無（得「作舍之緣」名者必處於「作舍」關係之能端）",
        "「既得緣名，明知定作舍」屬關係兩端相待（得為緣即於此關係中有其所成），對一切載體成立。",
    ),
    "WJZ-P1-114": (
        "unconditional_grammar_theorem",
        "G09-依则离无",
        "Becoming.«所依无则依者无»",
        "無（既先設「舍本依椽等諸緣成」）",
        "句中已明設「依」（舍依諸緣），故「並不作則無舍」為 «所依无则依者无» 之直接蘊含。",
    ),
    "WJZ-P1-115": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeDependentNaming（本以成舍名為椽）",
        "「不作舍故無椽」依於緣名須繫於所成之整體。",
    ),
    "WJZ-P1-116": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無因不有前提",
        "「若不成者，舍無因有，故是常也」依 G08 模型前提。",
    ),
    "WJZ-P1-117": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_remove_rafter_breaks_whole",
        "Z: WholeDependentNaming",
        "「椽不作舍得椽名亦是常」依於縁名不離所作之定義前提。",
    ),
    "WJZ-P1-120": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: 細類各住自法前提（同 P1-107）",
        "「秖由不作故，舍法得成」重申成依於壞（P1-107）。",
    ),
    "WJZ-P1-121": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep（同 P1-109）",
        "「不住自法則舍不成」重申部分失自法則整體不成。",
    ),
    "WJZ-P1-123": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep（同 P1-109）",
        "「作去失法，舍不成故」為 P1-121 之推論因。",
    ),
    "WJZ-P1-124": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep（P1-121 之逆否）",
        "「今既舍成，明知不作也」以舍成推回諸緣各住不作，依於 P1-121 前提。",
    ),
    "WJZ-P1-126": (
        "conditional_premise_Z",
        "CLF-Huayan-六相",
        "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
        "Z: CoarseDependsOnFineSep ＋ WholeFormed",
        "「失椽法故舍即無椽（斷）」結合細類自法保持與部分必要條件。",
    ),
    "WJZ-P1-127": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無因不有前提",
        "「失椽法而有舍者，無椽有舍，是常也」依 G08 模型前提。",
    ),
    # =========================================================================
    # 3. 《中論》第二輪（第10, 17, 19, 24品：94 Class-乙 candidates）
    # =========================================================================
    "ZL-10-052": (
        "unconditional_grammar_theorem",
        "G09/«续含于缘»",
        "Becoming.«续含于缘»",
        "無（無 R 則無續）",
        "「不待可燃則無相因法」即無緣 R 則無依緣之續（«续含于缘»），對一切載體成立。",
    ),
    "ZL-10-068": (
        "unconditional_grammar_theorem",
        "F-Corr-相待",
        "Becoming.«能所相待»",
        "無（能燒需有施燒之際 R）",
        "「無有不至而能燒」即無際 R x y 則無 «能» R x，屬定義與相待律。",
    ),
    "ZL-10-080": (
        "unconditional_grammar_theorem",
        "F-Corr-相待",
        "Becoming.«能所相待»",
        "無（燃與可燃為單一際 R 之兩端）",
        "「離燃無可燃、離可燃無燃」即 «能所相待»（與第一輪 ZL-07-165 完全同律）。",
    ),
    "ZL-17-041": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«因灭而续»",
        "Z: 不自缘 (∀ z, ¬ R z z)（對方說與文法答同形）",
        "「先種後有果，不斷亦不常」即粗類（谷）下續而細類（種/芽/果）下滅異，須不自緣前提（同 ZL-21-120）。",
    ),
    "ZL-17-043": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«因灭而续»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "「先業後有果，不斷亦不常」同 ZL-17-041，移於心與業果之二粒度續異。",
    ),
    "ZL-17-046": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«因灭而续»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "青目重述 ZL-17-041，同依不自緣。",
    ),
    "ZL-17-050": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«因灭而续»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "青目重述 ZL-17-043，同依不自緣。",
    ),
    "ZL-17-097": (
        "inexpressible_needs_extension",
        "CLF-CoPresent/空与不失",
        "DaoliGrammar.ClassicalClosure.clf1_bare_reappearance_cannot_separate_xu_from_xinsheng",
        "缺本體之「空」與跨空缺承載業果之「不失法」中介關係 M",
        "龍樹「雖空亦不斷……業果報不失」以空為不斷之據，並立不失法（跨時載體 M），超出無空無載體之根文法。",
    ),
    "ZL-17-103": (
        "inexpressible_needs_extension",
        "Ext-颠倒/虚妄",
        "—",
        "缺「顛倒」「虛妄無實」之認識—本體真偽謂詞",
        "「從顛倒起則虛妄無實故非常」結合認識錯覺（顛倒）與本體無實，非關係文法可表（如 ZL-07-166）。",
    ),
    "ZL-17-116": (
        "countermodel_refuted",
        "G15-前际后际",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_zl17_116_unborn_not_necessarily_endless",
        "反例：Bool 上 false→true 中 false 無前 («生») 而 true 終止 («亡»)",
        "無條件讀「不生 ⇒ 不滅」在文法中不成立（一條線可無始而有終，clf1_madhyamaka_zl17_116_unborn_not_necessarily_endless）。",
    ),
    "ZL-17-120": (
        "countermodel_refuted",
        "CLF-Huayan/G16",
        "DaoliGrammar.ClassicalClosure.clf1_unchanging_self_loop_countermodel",
        "反例：自緣環 R () () 下常法亦有能生作步",
        "「常法不可作」同 CWS-P1-022 / P3-015：無不自緣前提時，自緣常法可有動步。",
    ),
    "ZL-17-131": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 不自缘 ＋ 無性之沿緣傳遞前提",
        "「因無性故業亦無性」須不自緣前提及緣成不賦自性之結構假設。",
    ),
    "ZL-17-141": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«非一非异»",
        "Z: 不自缘 (∀ z, ¬ R z z) ＋ 粗類 E 連起受者與作者",
        "「於本作者不即亦不異」即粗類下同（不異）而同一類下異（不即），依不自緣前提。",
    ),
    "ZL-17-143": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«非一非异»",
        "Z: 不自缘 (∀ z, ¬ R z z) ＋ 粗類 E",
        "青目重述 ZL-17-141，同依不自緣與粗類 E。",
    ),
    "ZL-17-146": (
        "conditional_premise_Z",
        "G13-不断不常",
        "Becoming.«非一非异»",
        "Z: 不自缘 (∀ z, ¬ R z z) ＋ 粗類 E",
        "青目總結 ZL-17-141，同依不自緣與粗類 E。",
    ),
    "ZL-19-005": (
        "unconditional_grammar_theorem",
        "F-Corr-相待",
        "Becoming.«能所相待»",
        "無（上中下、一異讀作對偶關係之兩極）",
        "「上中下一異亦相因待故有」在關係之兩極相待讀法下與 «能所相待» 同構。",
    ),
    "ZL-19-010": (
        "countermodel_refuted",
        "CLF-CoPresent",
        "DaoliGrammar.ClassicalClosure.clf1_yin_mie_er_xu_without_copresent",
        "反例：不設 CoPresent 時可因滅而續（無須因與果同在）",
        "「隨所因處有法成，是處應有是法」正是中觀同在假設；在基礎文法中不成立（clf1_yin_mie_er_xu_without_copresent）。",
    ),
    "ZL-19-045": (
        "unconditional_grammar_theorem",
        "F-Corr-相待",
        "Becoming.«能所相待»",
        "無（上與中下為同一比較關係之兩端）",
        "「因上有中下，離上則無中下」直接對應 «能所相待»。",
    ),
    "ZL-19-053": (
        "unconditional_grammar_theorem",
        "G19-三时相待",
        "Becoming.«及之两端»",
        "無（時讀作及 R 之兩端間距）",
        "「因物故有時，離物何有時」即 «及之两端»：可及關係只在相關項之間成立。",
    ),
    "ZL-19-058": (
        "unconditional_grammar_theorem",
        "G19-三时相待",
        "Becoming.«及之两端»",
        "無（青目重述 ZL-19-053；「名時」之名相義記為失）",
        "「因物生故則名時，若離物則無時」以 «及之两端» 讀其無物無時之結構面。",
    ),
    "ZL-24-042": (
        "conditional_premise_Z",
        "G09-依则离无",
        "Becoming.«所依无则依者无»",
        "Z: 依 R 世俗言說 第一義（以依待讀「因言說」）",
        "若第一義之表述依於世俗言說，則離世俗即無第一義可說（«所依无则依者无»）。",
    ),
    "ZL-24-044": (
        "inexpressible_needs_extension",
        "Ext-二谛/无生",
        "—",
        "缺「二諦」之真理雙層框架與本體「無生」",
        "「諸法雖無生，而有二諦」並置二諦層次與諸法無生，屬框架陳述而非文法定理。",
    ),
    "ZL-24-057": (
        "inexpressible_needs_extension",
        "Ext-空亦复空",
        "—",
        "缺「性空／空亦復空」本體自空謂詞",
        "文法有類而無本體「自性」與「空」謂詞（同 ZL-07-166），「空亦復空」無法於無空算子中直接表出。",
    ),
    "ZL-24-059": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«有成坏当且仅当不自缘»",
        "Z: 「空」讀作 ¬ 自缘 ∧ 有緣；「成」讀作有成壞變化",
        "「以有空義故一切法得成」：不自緣（無自性固化）且有緣，方容生滅成壞之展開（«定性之判»）。",
    ),
    "ZL-24-060": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«有成坏当且仅当不自缘»",
        "Z: 同 ZL-24-059（世間出世間法之生滅成壞讀作有成壞）",
        "青目重述 ZL-24-059 前半，同依不自緣前提。",
    ),
    "ZL-24-061": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«自缘则常»",
        "Z: 「無空義」讀作自緣或無變固化",
        "青目重述 ZL-24-059 後半：自緣固定則在每一類下皆住而無成壞（«自缘则常»）。",
    ),
    "ZL-24-066": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 「決定有性」定義含「不待緣（¬ 有前）」或自緣獨住",
        "若「定性」意指不待他緣而自存，則與依他眾緣相斥；文法中須顯式標明定性之無他緣定義。",
    ),
    "ZL-24-068": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 同 ZL-24-066（青目散文釋）",
        "青目複述 ZL-24-066。",
    ),
    "ZL-24-070": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 有常 ∧ 有前（«有常则续不尽»）＋ 定性含無生",
        "「決定有性則不生不滅，不用因緣」在「定性 = 有常且自住」之前提下得不生不滅。",
    ),
    "ZL-24-071": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 不自缘 (∀ z, ¬ R z z)",
        "「若諸法從因緣生，則無有性」與 ZL-01-183 完全同構：必須不自緣前提方得無定性。",
    ),
    "ZL-24-072": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 定性定義為不待他緣",
        "青目總結 ZL-24-070/071，依定性與因緣互斥之模型定義。",
    ),
    "ZL-24-075": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 定性 = 類有常且自緣無變 ＋ 因果依變異成立",
        "定性固定則破因果、作者與萬物生滅，依於固定自性排除成壞變化之前提。",
    ),
    "ZL-24-076": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 同 ZL-24-075（青目散文釋）",
        "青目複述 ZL-24-075。",
    ),
    "ZL-24-079": (
        "conditional_premise_Z",
        "G08+G16-缘起与无定性",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 一切法皆從因緣生 ∧ 不自緣",
        "「未曾有一法不從因緣生，是故一切法無不是空」依於全域皆有緣（G08）與不自緣（G16）兩項模型前提。",
    ),
    "ZL-24-082": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 不自缘 (∀ z, ¬ R z z)（空亦復空部分為外延喪失）",
        "「物屬眾因緣故無自性」在文法中依不自緣成立（同 ZL-24-071）；末句「空亦復空」僅讀作類不自立。",
    ),
    "ZL-24-084": (
        "inexpressible_needs_extension",
        "Ext-四句/非有非无",
        "—",
        "缺四句遮詮「非有非無」之本體雙遣邏輯",
        "「無性故不得言有，無空故不得言無」屬四句雙遮（同 QXL-JS-331 未讀入之四句），非關係文法所能表。",
    ),
    "ZL-24-085": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無緣不起（皆非無緣）",
        "「不待眾緣則無法」正依 G08 前提（無此前提時文法容許無緣而生之物）。",
    ),
    "ZL-24-088": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 不空（定性）讀作全域有常或自緣常住",
        "「一切不空則無有生滅」在定性＝自緣/有常前提下無生滅變化（四聖諦義記為上下文）。",
    ),
    "ZL-24-089": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 同 ZL-24-088（青目散文釋）",
        "青目複述 ZL-24-088。",
    ),
    "ZL-24-092": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無緣不起（苦之實有須從緣生）",
        "「苦不從緣生云何當有苦」依 G08 前提（苦義之評價面另記）。",
    ),
    "ZL-24-093": (
        "evaluative_ding",
        "Ding-苦义评价",
        "—",
        "丁／甲：「無常是苦義」將無常繫於苦（解脫價值概念）",
        "以「無常是苦義」定義／判定苦之價值內涵（06-CLASSICAL-TEXTS.md §四歸「苦」入丁類）。",
    ),
    "ZL-24-094": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 無緣不起（青目複述 ZL-24-092）",
        "青目複述 ZL-24-092。",
    ),
    "ZL-24-097": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«有亡之续则不有常»",
        "Z: 定性讀作類有常且不異（無無常）",
        "「苦有定性云何有無常」為 CWS-P1-023 / ZL-24-181 之反問形式，依定性＝常住之前提。",
    ),
    "ZL-24-098": (
        "misclassified_def",
        "Def-甲定义",
        "—",
        "實屬甲類定義（界說「定性」為「不捨自性」）",
        "FORM 原記「定性 := 不捨自性」，為名詞界說而非定律。",
    ),
    "ZL-24-100": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 定性＝先已自有（¬ 生），與從集緣生相斥",
        "「苦有定性何故從集生」依定性為自住無生之前提。",
    ),
    "ZL-24-101": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 同 ZL-24-100（破空義則無集生）",
        "承 ZL-24-100 結成「無有集」。",
    ),
    "ZL-24-102": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«自缘则常»",
        "Z: 定性＝先已有故不更生",
        "青目明釋「先已有故不應更生」：自體已住者不復從緣「生」。",
    ),
    "ZL-24-105": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 有常 ∧ 有前（«有常则续不尽»）",
        "「苦有定性則不應有滅」依有常／自緣下無亡之前提。",
    ),
    "ZL-24-107": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 同 ZL-24-105（青目散文釋）",
        "青目複述 ZL-24-105。",
    ),
    "ZL-24-109": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 有常 ∧ 有前（«有常则续不尽»）",
        "「性則無滅故」與 ZL-24-181 同構：在有常之類與有前之下續無滅盡。",
    ),
    "ZL-24-111": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«有亡之续则不有常»",
        "Z: 修習讀作可變異之緣步",
        "「定性無修道、可修無定性」以可修（改變）反證無固定不變之常性。",
    ),
    "ZL-24-112": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«有亡之续则不有常»",
        "Z: 同 ZL-24-111（青目散文釋）",
        "青目複述 ZL-24-111。",
    ),
    "ZL-24-114": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«平等无异»",
        "Z: 實＝常且常者不容增減異相",
        "「若法實者則是常，常則不可增益」依實有即常且無變之模型前提。",
    ),
    "ZL-24-115": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«有亡之续则不有常»",
        "Z: 同 ZL-24-111 後半",
        "青目複述「可修則無定性」。",
    ),
    "ZL-24-118": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 定性排斥苦集滅之生滅變異",
        "總括定有性則無苦集滅諦（同 ZL-24-088/105/111）。",
    ),
    "ZL-24-121": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: Closed R 見（先後性質於性定下不變）",
        "「定有性而先不見，今云何見」依不變性質在沿展開閉合（Modal.Closed）之前提。",
    ),
    "ZL-24-122": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 其性不異＝類下諸狀態閉合不變",
        "ZL-24-121 所依之理由句（其性不異），同依 Modal.Closed。",
    ),
    "ZL-24-123": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-121（青目散文釋）",
        "青目複述 ZL-24-121。",
    ),
    "ZL-24-125": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-122",
        "青目複述 ZL-24-122。",
    ),
    "ZL-24-127": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-121 推至集滅道果",
        "類推見苦、斷集、證滅、修道、四果於性定不異下皆然，依 Closed 前提。",
    ),
    "ZL-24-128": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-121",
        "青目複述「先不見者後亦不應見」。",
    ),
    "ZL-24-129": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-127（青目散文釋）",
        "青目複述斷集、證滅、修道皆不然。",
    ),
    "ZL-24-131": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 性不可斷（閉合不變前提）",
        "「先來不斷今亦不應斷，性不可斷故」依閉合不變前提。",
    ),
    "ZL-24-132": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 先來不證則今不應證（閉合不變前提）",
        "同 ZL-24-131 施於證滅。",
    ),
    "ZL-24-133": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 先來不修則今不應修（閉合不變前提）",
        "同 ZL-24-131 施於修道。",
    ),
    "ZL-24-134": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 總結四行皆依閉合不變前提而不得有",
        "青目總結 128..133。",
    ),
    "ZL-24-135": (
        "conditional_premise_Z",
        "G09-依则离无",
        "Becoming.«所依无则依者无»",
        "Z: 道果依於四行（依 R 四行 四道果）",
        "「四種行無故，四道果亦無」在果依於行之前提下由 «所依无则依者无» 成立。",
    ),
    "ZL-24-137": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 性定＝先不可得者沿展開閉合仍不可得",
        "「先來不可得，性若定今云何可得」同依 Modal.Closed 不變性。",
    ),
    "ZL-24-138": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-137（青目散文釋）",
        "青目複述 ZL-24-137。",
    ),
    "ZL-24-139": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 同 ZL-24-137 之逆否",
        "「若可得者，性則無定」為 ZL-24-137 之逆否（反例見得推回不閉合）。",
    ),
    "ZL-24-151": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 定性＝各住不待緣",
        "「定性則不因菩提有佛、不因佛有菩提」依定性排斥互相依緣之前提。",
    ),
    "ZL-24-152": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 同 ZL-24-151（二性常定故不相因）",
        "青目複述 ZL-24-151。",
    ),
    "ZL-24-154": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 定性下佛性閉合不變（先非則終非）",
        "「先非佛性不應得成佛」同 ZL-24-137，依 Modal.Closed 不變前提。",
    ),
    "ZL-24-157": (
        "evaluative_ding",
        "Ding-罪福道德",
        "—",
        "丁：以道德／業報價值範疇「罪福」為主題",
        "06-CLASSICAL-TEXTS.md §四明列「福罪」入丁（雖帶性定無作之結構骨架，主題為善惡罪福）。",
    ),
    "ZL-24-158": (
        "evaluative_ding",
        "Ding-罪福道德",
        "—",
        "丁：承 ZL-24-157 罪福",
        "承 ZL-24-157 結句（「以其性定故」）。",
    ),
    "ZL-24-159": (
        "evaluative_ding",
        "Ding-罪福道德",
        "—",
        "丁：青目釋 ZL-24-157 罪福",
        "青目複述 ZL-24-157 罪福。",
    ),
    "ZL-24-161": (
        "evaluative_ding",
        "Ding-罪福道德",
        "—",
        "丁：罪福性先已定故",
        "承 ZL-24-159 罪福價值範疇（結構面向同 ZL-24-151）。",
    ),
    "ZL-24-163": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 果報不離因緣",
        "「於罪福中不生果報者，是則離罪福而有果報」陳述「離因有果」之歸謬（罪福之評價面另記）。",
    ),
    "ZL-24-164": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: 同 ZL-24-163（青目散文釋）",
        "青目複述 ZL-24-163。",
    ),
    "ZL-24-166": (
        "conditional_premise_Z",
        "G08-缘起之设",
        "Becoming.«从缘生非文法之律»",
        "Z: G08 果報待因出",
        "「果報不待因出故」闡明離因有果之模型前提違反（G08）。",
    ),
    "ZL-24-169": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 不自缘（從罪福生則無自性定性）",
        "「果從罪福生，云何言不空」即從緣生故無定性（同 ZL-24-071）。",
    ),
    "ZL-24-170": (
        "conditional_premise_Z",
        "G16-定性与常",
        "Becoming.«定性之判»",
        "Z: 同 ZL-24-169（青目散文釋）",
        "青目複述 ZL-24-169。",
    ),
    "ZL-24-171": (
        "unconditional_grammar_theorem",
        "F-Corr-相待",
        "Becoming.«能所相待»",
        "無（作者與所作罪福為同一行為關係之兩端）",
        "「離作者則無罪福」即無能作之緣極則無所作之果極（«能所相待»）。",
    ),
    "ZL-24-174": (
        "inexpressible_needs_extension",
        "Ext-空与世俗",
        "—",
        "缺「第一空義」與「世俗諸法」之二諦蘊含算子",
        "「破因緣空義則破世俗法」涉二諦間之層次關係，非純單層關係文法所能表。",
    ),
    "ZL-24-175": (
        "inexpressible_needs_extension",
        "Ext-空与世俗",
        "—",
        "同 ZL-24-174（青目散文釋）",
        "青目複述 ZL-24-174。",
    ),
    "ZL-24-177": (
        "conditional_premise_Z",
        "G16/F-Corr",
        "Becoming.«能所相待»",
        "Z: 空義讀作不自緣且作依於緣起",
        "「破空義則應無所作，不作名作者」：若定性自住則無作（G16），作與作者兩端拆裂（F-Corr）。",
    ),
    "ZL-24-178": (
        "conditional_premise_Z",
        "G16/F-Corr",
        "Becoming.«能所相待»",
        "Z: 同 ZL-24-177（青目散文釋）",
        "青目展開 ZL-24-177。",
    ),
    "ZL-24-181": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 有常 ∧ 有前（«有常则续不尽»）",
        "「若有決定性……則不生不滅，常住而不壞」與 clf1_madhyamaka_constancy_no_cessation 同構；需有常前提。",
    ),
    "ZL-24-182": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 同 ZL-24-181（青目散文釋）",
        "青目複述 ZL-24-181。",
    ),
    "ZL-24-184": (
        "conditional_premise_Z",
        "G16-定性与常",
        "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_constancy_no_cessation",
        "Z: 實性＝不變異（類下無異）",
        "「有實性不可變異故」為 ZL-24-181 之理由句。",
    ),
    "ZL-24-187": (
        "evaluative_ding",
        "Ding-功德苦尽",
        "—",
        "丁：功德、斷煩惱、苦盡屬修行解脫價值標的",
        "以「斷煩惱」「苦盡」「出世間功德」為論點歸結，屬丁類（參 06-CLASSICAL-TEXTS.md L214 行者修證與苦盡）。",
    ),
    "ZL-24-188": (
        "evaluative_ding",
        "Ding-功德苦尽",
        "—",
        "丁：青目釋 ZL-24-187",
        "青目複述 ZL-24-187。",
    ),
    "ZL-24-190": (
        "conditional_premise_Z",
        "G17/Modal.Closed",
        "Becoming.Kernel.Modal.Closed",
        "Z: 以性定故（不變前提）",
        "「以性定故」單獨陳述 187/188 所依之定性不變前提。",
    ),
    "ZL-24-193": (
        "evaluative_ding",
        "Ding-三宝自破",
        "—",
        "丁：原 TSV note 明記「次属丁」（三寶價值歸趣）",
        "「破三寶則為自破」以護持三寶為規範归結，屬丁類。",
    ),
}


def load_round2_candidates() -> list[dict[str, str]]:
    rows: list[dict[str, str]] = []
    for fname, label, scope in ROUND2_TEXTS:
        with (CORPUS_DIR / f"{fname}.tsv").open(encoding="utf-8") as f:
            corpus = {r["id"]: r for r in csv.DictReader(f, delimiter="\t")}
        with (CLASSIFY_DIR / f"{fname}.tsv").open(encoding="utf-8") as f:
            cls_rows = [r for r in csv.DictReader(f, delimiter="\t") if r["class"] == "乙"]
        for r in cls_rows:
            rid = r["id"]
            _require(rid in corpus, f"Missing corpus entry for {rid}")
            _require(rid in AUDIT_SPECS, f"Missing audit spec for {rid}")
            c = corpus[rid]
            outcome, family, anchor, premise, rationale = AUDIT_SPECS[rid]
            _require(outcome in OUTCOME_SET, f"Invalid outcome {outcome} for {rid}")
            rows.append({
                "id": rid,
                "text_source": label,
                "section": c["section"],
                "unit_type": c["unit_type"],
                "original_text": c["text"],
                "classify_form": r["form"],
                "outcome": outcome,
                "family": family,
                "lean_anchor": anchor,
                "premise_or_obstruction": premise,
                "citation": f"{fname}.tsv#{rid} ({c['source']} {c['offsets']})",
                "rationale": rationale,
            })
    _require(len(rows) == 181, f"Expected exactly 181 Round-2 Class-乙 rows, found {len(rows)}")
    _require(len(AUDIT_SPECS) == 181, f"Expected exactly 181 AUDIT_SPECS entries, found {len(AUDIT_SPECS)}")
    return rows


def write_tsv(rows: list[dict[str, str]], out_path: Path) -> None:
    fieldnames = [
        "id",
        "text_source",
        "section",
        "unit_type",
        "original_text",
        "classify_form",
        "outcome",
        "family",
        "lean_anchor",
        "premise_or_obstruction",
        "citation",
        "rationale",
    ]
    with out_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def render_markdown(rows: list[dict[str, str]]) -> str:
    by_outcome = Counter(r["outcome"] for r in rows)
    by_text_outcome: dict[str, Counter[str]] = {}
    for _, label, _ in ROUND2_TEXTS:
        by_text_outcome[label] = Counter(r["outcome"] for r in rows if r["text_source"] == label)

    by_family = Counter(r["family"] for r in rows)
    outcome_order = [
        ("unconditional_grammar_theorem", "無條件文法定理（歸乙成立）"),
        ("conditional_premise_Z", "須外顯前提 Z（實際轉入丙一）"),
        ("countermodel_refuted", "反模型駁倒（無條件不成立）"),
        ("evaluative_ding", "實屬丁類評價（苦樂、罪福、三寶、厭求）"),
        ("inexpressible_needs_extension", "基礎文法不表（須 CoPresent / 體用 / 相即 / 空等延伸）"),
        ("misclassified_def", "實屬甲類定義（誤歸乙）"),
    ]

    lines = [
        "# 第二輪語料 181 條乙類候選逐條核審總結（Track CLF1）",
        "",
        "對應 `theories/becoming/chapters/06-CLASSICAL-TEXTS.md` §四與「未决」（L658）：補齊《成唯識論》（36 條）、《華嚴五教章・六相圓融義》（51 條）、《中論》第十／十七／十九／二十四品（94 條）合計 **181 條** 乙類候選之形式核審，並將可形式化結構收斂至 `Init`-only、零公理（`[]`）模組 [`DaoliGrammar.ClassicalClosure`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/ClassicalClosure.lean)。",
        "",
        "## 一、總計數（按文本 × 去處）",
        "",
        "| 文本 | 候選總數 | 無條件定理 | 須前提 Z (丙一) | 反模型駁倒 | 歸丁評價 | 須延伸/不表 | 誤歸定義 (甲) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for _, label, _ in ROUND2_TEXTS:
        c = by_text_outcome[label]
        tot = sum(c.values())
        lines.append(
            f"| {label} | {tot} | {c['unconditional_grammar_theorem']} | {c['conditional_premise_Z']} | "
            f"{c['countermodel_refuted']} | {c['evaluative_ding']} | {c['inexpressible_needs_extension']} | {c['misclassified_def']} |"
        )
    lines.append(
        f"| **合計** | **{len(rows)}** | **{by_outcome['unconditional_grammar_theorem']}** | "
        f"**{by_outcome['conditional_premise_Z']}** | **{by_outcome['countermodel_refuted']}** | "
        f"**{by_outcome['evaluative_ding']}** | **{by_outcome['inexpressible_needs_extension']}** | "
        f"**{by_outcome['misclassified_def']}** |"
    )

    lines.extend([
        "",
        "## 二、六類去處與主要結論",
        "",
    ])
    for key, desc in outcome_order:
        lines.append(f"- **`{key}`（{by_outcome[key]} 條）**：{desc}。")

    lines.extend([
        "",
        "## 三、按結構家族分布",
        "",
        "| 結構家族 | 條數 | 代表出處 |",
        "|---|---:|---|",
    ])
    for fam, cnt in by_family.most_common():
        sample_ids = ", ".join(r["id"] for r in rows if r["family"] == fam)[:90]
        lines.append(f"| `{fam}` | {cnt} | `{sample_ids}` |")

    lines.extend([
        "",
        "## 四、關鍵反模型與新收束定理（錨定 `DaoliGrammar.ClassicalClosure`）",
        "",
        "1. **華嚴六相之強依待剝離（`CLF-Huayan`）**：二粒度模型 `(R, E_coarse, E_fine)` 自身證出總/同/成與別/異/壞並存無矛盾（`clf1_huayan_six_aspects_compatible`），但法藏「秖由異故，所以同耳」（`WJZ-P1-093`）及「秖由不作故，舍得成」（`WJZ-P1-107`）須顯式前提 `CoarseDependsOnFineSep`（`clf1_huayan_tong_of_yi_conditional`）；去該前提則 `E_coarse = E_fine = 一` 給出反模型（`clf1_huayan_tong_not_necessarily_yi`，駁 `WJZ-P1-094`/`102` 之無條件讀法）。去一椽無好舍而粗類破舍仍存（`WJZ-P1-053`、`WJZ-P1-058`）由 `clf1_huayan_remove_rafter_breaks_whole` 與 `clf1_huayan_broken_house_persists_coarse` 證出。",
        "2. **唯識與中觀之無條件反讀（`CWS-P1-022`/`P3-015`、`ZL-17-116`/`120`、`ZL-19-010`）**：「常法無能生用」（`CWS-P3-015`/`ZL-17-120`）被自緣環反模型駁倒（`clf1_unchanging_self_loop_countermodel`），須補入 `不自緣` 前提始成立（`clf1_yogacara_productive_requires_change_conditional`）；「以不生因緣故則不滅」（`ZL-17-116`）被 `Bool` 兩點線反模型駁倒（`clf1_madhyamaka_zl17_116_unborn_not_necessarily_endless`）；青目「隨所因處有法成，是處應有是法」（`ZL-19-010`）正觸中觀第二角，無 `CoPresent` 則不成立（`clf1_yin_mie_er_xu_without_copresent`）。",
        "3. **同在（`CoPresent`）獨立性與唯識空缺再現（L659）**：`CoPresent` 對 `(R, E)` 具 Padoa 獨立性（`clf1_copresent_padoa_independent`）；同在且因滅則緣網為空（`clf1_madhyamaka_second_horn_empty`）；無中介載體 `M` 時，僅憑粗類 `E` 之空缺後再現無法區分相續與新生（`clf1_bare_reappearance_cannot_separate_xu_from_xinsheng`）。",
        "",
        "逐條完整核審表見 [`ROUND2-CLASS-B-AUDIT.tsv`](ROUND2-CLASS-B-AUDIT.tsv)，可由 `python3 -B -O audit_round2_class_b.py` 確定性重現與校驗。",
        "",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify TSV & MD match deterministic output without modifying files.")
    args = parser.parse_args(argv)

    rows = load_round2_candidates()
    tsv_path = HERE / "ROUND2-CLASS-B-AUDIT.tsv"
    md_path = HERE / "ROUND2-CLASS-B-CLOSURE.md"

    if args.check:
        _require(tsv_path.is_file(), f"Missing {tsv_path}")
        _require(md_path.is_file(), f"Missing {md_path}")
        with tsv_path.open(encoding="utf-8") as f:
            existing = list(csv.DictReader(f, delimiter="\t"))
        _require(existing == rows, "ROUND2-CLASS-B-AUDIT.tsv differs from audit_round2_class_b.py output")
        _require(md_path.read_text(encoding="utf-8") == render_markdown(rows), "ROUND2-CLASS-B-CLOSURE.md differs")
        print(f"OK: verified {len(rows)} Round-2 Class-乙 rows cleanly.")
        return 0

    write_tsv(rows, tsv_path)
    md_path.write_text(render_markdown(rows), encoding="utf-8")
    counts = Counter(r["outcome"] for r in rows)
    print(f"Wrote {len(rows)} rows to {tsv_path.name} and {md_path.name}: {dict(counts)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
