"""Compositional Classical & Modern Chinese Lexicon for Seeing the Way (见道).

Pure Python 3.11+ stdlib (`-B -O`-safe: zero `assert`, zero `float`).
Provides stratified, Erlangen-tagged, multi-school polysemous lexical entries
for the compositional Chinese semantic compiler:
  - Structural & classical grammar particles (`之`, `以`, `于`, `自`, `至`, ...)
  - Classical & Daoli carriers, domains, properties, and actions
  - Multi-school polysemous entries (`止`, `若`, `者`, `能`, `循`)
  - Dual-face Firewall 2 guarded glyph `当` (`当@即` / `当@今` / `当@应`)
  - Rule 2 `unmapped_yet` preservation for `如` and any unseen Hanzi
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any

from .algebra import Stratum


@dataclass(frozen=True, slots=True)
class LexEntry:
    """A compositional lexical entry stratified across S1/S2/S3/U."""

    glyph: str
    category: str
    fiber: str
    erlangen: str
    stratum: Stratum
    senses: tuple[dict[str, Any], ...]


def _e(
    glyph: str,
    category: str,
    fiber: str,
    erlangen: str,
    stratum: Stratum,
    *senses: dict[str, Any],
) -> LexEntry:
    return LexEntry(
        glyph=glyph,
        category=category,
        fiber=fiber,
        erlangen=erlangen,
        stratum=stratum,
        senses=senses,
    )


def _s(sense: str, gloss: str, **extra: Any) -> dict[str, Any]:
    out: dict[str, Any] = {"sense": sense, "gloss": gloss}
    out.update(extra)
    return out


# ---------------------------------------------------------------------------
# Explicit `@tag` aliases for `当` and multi-school polysemes
# ---------------------------------------------------------------------------

DANG_SPLIT_TAGS: dict[str, dict[str, Any]] = {
    "即": {
        "school": "iff",
        "replacement": "即",
        "category": "PARTICLE_COND",
        "fiber": "LogicCombinator",
        "erlangen": "G0_LOGIC",
        "stratum": Stratum.S1,
        "gloss": "当且仅当 (↔)",
    },
    "iff": {
        "school": "iff",
        "replacement": "即",
        "category": "PARTICLE_COND",
        "fiber": "LogicCombinator",
        "erlangen": "G0_LOGIC",
        "stratum": Stratum.S1,
        "gloss": "当且仅当 (↔)",
    },
    "今": {
        "school": "now",
        "replacement": "今",
        "category": "ASPECT_TIME",
        "fiber": "TemporalAnchor",
        "erlangen": "G0_LOGIC",
        "stratum": Stratum.S1,
        "gloss": "当际 (t = now)",
    },
    "now": {
        "school": "now",
        "replacement": "今",
        "category": "ASPECT_TIME",
        "fiber": "TemporalAnchor",
        "erlangen": "G0_LOGIC",
        "stratum": Stratum.S1,
        "gloss": "当际 (t = now)",
    },
    "应": {
        "school": "deontic",
        "replacement": "应",
        "category": "MODAL_DEONTIC",
        "fiber": "NormativeFW2",
        "erlangen": "G5_FW2",
        "stratum": Stratum.S3,
        "gloss": "当为/应当 (FW2 deontic O)",
    },
    "deontic": {
        "school": "deontic",
        "replacement": "应",
        "category": "MODAL_DEONTIC",
        "fiber": "NormativeFW2",
        "erlangen": "G5_FW2",
        "stratum": Stratum.S3,
        "gloss": "当为/应当 (FW2 deontic O)",
    },
}


# ---------------------------------------------------------------------------
# Core Compositional Lexicon
# ---------------------------------------------------------------------------

_RAW_ENTRIES: tuple[LexEntry, ...] = (
    # --- 1. Structural & Classical Grammar Particles ---
    _e("之", "PARTICLE_GEN", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("genitive", "领属/关系修饰 (A of B)"),
       _s("object_pronoun", "宾格代词 (him/her/it)")),
    _e("以", "PARTICLE_MEANS", "GrammarParticle", "G1_PROJ", Stratum.S1,
       _s("means", "工具/凭据/途径 (by means of)"),
       _s("reason", "原因/依据 (because of)")),
    _e("于", "PARTICLE_LOC", "GrammarParticle", "G1_PROJ", Stratum.S1,
       _s("domain", "域/处所/比较基准 (in/at/within/than)")),
    _e("自", "PARTICLE_SRC", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("reflexive", "反身施受合一 (self)"),
       _s("source", "起点/来源 (from)")),
    _e("从", "PARTICLE_SRC", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("source", "来源/依从 (from/follow)")),
    _e("由", "PARTICLE_SRC", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("origin", "由来/经由 (from/via)")),
    _e("至", "PARTICLE_DST", "GrammarParticle", "G1_PROJ", Stratum.S1,
       _s("destination", "终点/到达 (to/reach)")),
    _e("而", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("seq_conj", "顺承/转折连接 (and/yet)")),
    _e("且", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("conj", "并列合取 (and/moreover)")),
    _e("与", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("with_and", "并立/协同 (and/with)")),
    _e("及", "PARTICLE_CONJ", "LogicCombinator", "G1_PROJ", Stratum.S1,
       _s("reach_and", "及于/并及 (reach/and)")),
    _e("以及", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("extend_and", "推及/以及 (and extending to)")),
    _e("或", "PARTICLE_DISJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("disj", "析取 (or)")),
    _e("则", "PARTICLE_COND", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("then", "条件推出 (then / →)")),
    _e("即", "PARTICLE_COND", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("iff_then", "当即蕴涵/充要 (then / ↔)")),
    _e("当且仅当", "PARTICLE_IFF", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("iff", "双向充要等价 (↔)")),
    _e("凡", "QUANT_ALL", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("forall", "全称量化 (for all)")),
    _e("皆", "QUANT_ALL", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("all", "全称总括 (all)")),
    _e("每", "QUANT_ALL", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("each", "逐一全称 (every/each)")),
    _e("所", "PARTICLE_NOM", "GrammarParticle", "G1_PROJ", Stratum.S1,
       _s("cod_proj", "受事/客体名词化 (what is V-ed)")),
    _e("可", "MODAL_POSS", "ModalOp", "G1_PROJ", Stratum.S1,
       _s("possible_expressible", "可及/可言/可能 (◇ / expressible)")),
    _e("必", "MODAL_NEC", "ModalOp", "G1_PROJ", Stratum.S1,
       _s("necessary", "必然/必致 (□ / must-follow)")),
    _e("无", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("no_exists", "不存在/匮缺 (¬∃)")),
    _e("非", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("not_eq", "判断/命题否定 (is not / ¬)")),
    _e("不", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("not", "谓词否定 (not / ¬)")),
    _e("未", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("not_yet", "尚未 (not yet)")),
    _e("莫", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("none", "无有/莫能 (none)")),
    _e("靡", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("no_exists", "无/靡不 (¬∃)")),
    _e("罔", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("no_exists", "无 (¬∃)")),
    _e("蔑", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("no_exists", "无 (¬∃)")),
    _e("匪", "NEG", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("not_eq", "非 (¬)")),
    _e("厥", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1,
       _s("poss_pronoun", "其 (its/their)")),
    _e("攸", "PARTICLE_NOM", "GrammarParticle", "G1_PROJ", Stratum.S1,
       _s("cod_proj", "所 (what is V-ed)")),
    _e("叵", "MODAL_NEG", "ModalOp", "G1_PROJ", Stratum.S1,
       _s("impossible", "不可 (¬◇)")),
    _e("也", "PARTICLE_END", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("equational_end", "判断煞尾 (is/definition marker)")),
    _e("矣", "PARTICLE_END", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("perfective_end", "已然/断定煞尾 (already/certainly)")),
    _e("焉", "PARTICLE_END", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("loc_pronoun_end", "于是/于此 (therein/end)")),
    _e("仅", "ADV_RESTRICT", "LogicCombinator", "G1_PROJ", Stratum.S1,
       _s("only", "唯限/局限于 (only/restricted to)")),
    _e("唯", "ADV_RESTRICT", "LogicCombinator", "G1_PROJ", Stratum.S1,
       _s("only", "唯独 (only)")),
    _e("独", "ADV_RESTRICT", "LogicCombinator", "G1_PROJ", Stratum.S1,
       _s("alone", "单独/独立 (alone/independent)")),
    _e("强", "ADV_DEGREE", "PropertyAdj", "G3_DYN", Stratum.S1,
       _s("force_degree", "强力/强制/高强度 (forceful/strong)")),
    _e("使", "VERB_CAUS", "EmbodiedVerb", "G3_DYN", Stratum.S1,
       _s("causative", "使动导致 (cause X to V)")),
    _e("令", "VERB_CAUS", "EmbodiedVerb", "G3_DYN", Stratum.S1,
       _s("causative", "令/使 (cause)")),
    _e("愈", "ADV_DEGREE", "LogicCombinator", "G2_INV", Stratum.S1,
       _s("escalate", "愈发/递进 (the more ... the more ...)")),
    _e("越", "ADV_DEGREE", "LogicCombinator", "G2_INV", Stratum.S1,
       _s("escalate", "越发 (the more ...)")),
    _e("诚", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("truly", "诚然/确属 (truly/indeed)")),
    _e("乃", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("then_copula", "乃/于是 (then/is)")),
    _e("既", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("since_already", "既然/已经 (since/already)")),
    _e("故", "PARTICLE_ASSESS", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("therefore", "因此/推论 (therefore)")),
    _e("因", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("because", "因由 (because/follow)")),
    _e("虽", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("although", "虽然 (although)")),
    _e("然", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", Stratum.S1,
       _s("however", "然而/如此 (yet/so)")),
    _e("亦", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("also", "亦/也 (also)")),
    _e("互", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("mutual", "相互 (mutually)")),
    _e("相", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", Stratum.S1,
       _s("mutual", "互相 (reciprocally)")),
    _e("为", "VERB_COPULA", "EmbodiedVerb", "G0_LOGIC", Stratum.S1,
       _s("copula_act", "为/作/成为 (be/act-as/deem)")),
    _e("不如", "PARTICLE_COMP", "LogicCombinator", "G2_INV", Stratum.S1,
       _s("less_than", "不及/不如 (is surpassed by)")),
    _e("非常", "PRED_COMP", "LogicCombinator", "G2_INV", Stratum.S1,
       _s("not_eternal", "非常住/非恒常 (not invariant across all steps)")),
    _e("以为", "VERB_PUTATIVE", "EmbodiedVerb", "G4_PERSP", Stratum.S1,
       _s("putative", "认为/视作 (regard as)")),
    _e("推", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1,
       _s("push", "施力推移 (push along direction)"),
       _s("entails", "推出/蕴涵推演 (entails / derives)", school="entails", category="VERB_SMUGGLE", erlangen="G5_FW2")),

    # --- 2. Multi-School Polysemous Entries ---
    _e("止", "VERB_ACTION", "PolysemousRoot", "G2_INV", Stratum.S1,
       _s("duration", "历久不移 (durational persistence)",
          school="mozi", sense_tag="止@Mozi", category="VERB_ACTION", erlangen="G2_INV",
          hint_glyphs=("久", "墨", "不移", "体", "常")),
       _s("disarm", "止戈息争 (cease/disarm conflict)",
          school="zuozhuan", sense_tag="止@ZuoZhuan", category="DO_INTERVENE", erlangen="G3_DYN",
          hint_glyphs=("戈", "武", "兵", "左传", "战")),
       _s("foot", "足趾本字 (marching foot)",
          school="paleography", sense_tag="止@Paleo", category="CARRIER", erlangen="G0_LOGIC",
          hint_glyphs=("趾", "足"))),
    _e("若", "PARTICLE_COND", "PolysemousRoot", "G0_LOGIC", Stratum.S1,
       _s("conditional", "条件蕴涵 若…则… (if ... then ...)",
          school="cond", sense_tag="若@Cond", category="PARTICLE_COND", erlangen="G0_LOGIC",
          hint_glyphs=("则", "即", "必", "推")),
       _s("simile", "譬喻类比 (like / resembles)",
          school="simile", sense_tag="若@Simile", category="PARTICLE_SIMILE", erlangen="G4_PERSP",
          hint_glyphs=("蛙", "鹑", "似", "犹"))),
    _e("者", "PARTICLE_TOPIC", "PolysemousRoot", "G0_LOGIC", Stratum.S1,
       _s("equational", "话题判断标记 X者Y也 (topic marker)",
          school="equational", sense_tag="者@Equational", category="PARTICLE_TOPIC", erlangen="G0_LOGIC",
          hint_glyphs=("也", "矣", "非")),
       _s("agent", "施事者名词化 V者 (agent/bearer nominalizer)",
          school="agent", sense_tag="者@Agent", category="PARTICLE_AGENT", erlangen="G1_PROJ",
          hint_glyphs=("守", "能", "行", "知", "学", "凡"))),
    _e("能", "MODAL_CAP", "PolysemousRoot", "G1_PROJ", Stratum.S1,
       _s("capacity", "主体能为力 vs 不为 (agentive capacity)",
          school="capacity", sense_tag="能@Agent", category="MODAL_CAP", erlangen="G1_PROJ",
          hint_glyphs=("不为", "孟子", "守", "行", "为")),
       _s("domain", "关系定义域投影 Dom(R) (domain projection)",
          school="domain", sense_tag="能@Rel", category="PARTICLE_DOM", erlangen="G1_PROJ",
          hint_glyphs=("久", "及", "道", "通", "域"))),
    _e("循", "VERB_ACTION", "PolysemousRoot", "G2_INV", Stratum.S1,
       _s("loop_invariance", "循环流不变 (loop invariance)",
          school="cgg", sense_tag="循@CGG", category="VERB_ACTION", erlangen="G2_INV",
          hint_glyphs=("环", "流", "常", "久")),
       _s("office_audit", "循名责实 (office audit match)",
          school="legalist", sense_tag="循@Legalist", category="OBSERVE", erlangen="G2_INV",
          hint_glyphs=("名", "实", "法", "责"))),

    # --- 3. Firewall 2 Dual-Guard & Normative Isolation ---
    _e("当", "FW2_DUAL_GUARD", "FW2_DualGuard", "G5_FW2", Stratum.S3,
       _s("iff", "当且仅当 (↔)", school="iff", replacement="即", stratum=Stratum.S1),
       _s("now", "当际 (t = now)", school="now", replacement="今", stratum=Stratum.S1),
       _s("deontic", "当为/应当 (FW2 deontic O)", school="deontic", replacement="应", stratum=Stratum.S3)),
    _e("应", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("ought", "规范义务应当 (FW2 deontic O)")),
    _e("宜", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("fitting", "规范合宜 (FW2 deontic)")),
    _e("勿", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("forbid", "规范禁止 (FW2 deontic F)")),
    _e("欲", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("desire", "规范欲求 (FW2 volition)")),
    _e("敢", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("dare", "规范敢行 (FW2 volition)")),
    _e("义", "VALUATION", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("normative_ought", "规范立义参量 (evaluative orientation / ought)")),
    _e("愿", "ORIENTATION", "NormativeFW2", "G5_FW2", Stratum.S3,
       _s("normative_offer", "规范愿向 (normative offer)")),

    # --- 4. Rule 2 `unmapped_yet` ---
    _e("如", "UNMAPPED_YET", "UnmappedYet", "UNMAPPED", Stratum.S1,
       _s("unmapped_yet", "依然未知 (Rule 2: zero-hit item preserved, never deadwood)", status="依然未知")),

    # --- 5. Classical & Modern Carriers / Nouns / Domains / Properties / Verbs ---
    _e("道", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1,
       _s("way_unfolding", "大化流行之关系展开 (the Way / unfolding)"),
       _s("speak_express", "言说/名状 (articulate/express in finite tokens)")),
    _e("名", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1,
       _s("name_token", "名言/符号称谓 (name/label)"),
       _s("name_act", "命名/指称 (to name)")),
    _e("物", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1,
       _s("external_thing", "外物/客体对象 (thing/object)")),
    _e("体", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1,
       _s("carrier_body", "载体/系统本体 (carrier/system body)")),
    _e("兼", "DOMAIN", "DomainCarrier", "G0_LOGIC", Stratum.S1,
       _s("whole_aggregate", "兼体/整体合集 (totality/aggregate)")),
    _e("戈", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1,
       _s("conflict_arms", "干戈/冲突消耗 (conflict/arms)")),
    _e("久", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1,
       _s("duration", "历久不变 (duration/persistence)")),
    _e("表", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1,
       _s("surface", "表面读数/外显界面 (surface projection)", scope="surface")),
    _e("底", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1,
       _s("deep_reserve", "底层真实状态/储底 (deep/foundation)", scope="deep")),
    _e("源", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1,
       _s("source_inflow", "外源/生发源头 (source/inflow)")),
    _e("外源", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1,
       _s("external_source", "外部供给源 (external inflow)", scope="external")),
    _e("果", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1,
       _s("consequence", "结果/果效 (effect/outcome)")),
    _e("退路", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1,
       _s("retreat_path", "可撤出退路/余地 (revocable retreat path)")),
    _e("旧绩", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1,
       _s("past_score", "既往旧绩摘要 (stale past metrics)", scope="self")),
    _e("外察", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1,
       _s("external_probe", "外部独立察验 (external witness/observation)", scope="external")),
    _e("自盲", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1,
       _s("self_blindness", "自盲吸锁 (self-sealing blindness)", scope="self")),
    _e("君", "NOUN", "DomainCarrier", "G4_PERSP", Stratum.S1, _s("ruler", "君位角色 (ruler)")),
    _e("臣", "NOUN", "DomainCarrier", "G4_PERSP", Stratum.S1, _s("minister", "臣位角色 (minister)")),
    _e("父", "NOUN", "DomainCarrier", "G4_PERSP", Stratum.S1, _s("father", "父位角色 (father)")),
    _e("子", "NOUN", "DomainCarrier", "G4_PERSP", Stratum.S1, _s("child", "子位角色 (child/son)")),
    _e("老", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("elder", "年老/尊老 (elder/aged)")),
    _e("幼", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("young", "年幼/慈幼 (young)")),
    _e("人", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("human", "他人/人类 (person/human)")),
    _e("民", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("people", "民众/群体 (people)")),
    _e("心", "CARRIER", "DomainCarrier", "G4_PERSP", Stratum.S1, _s("mind", "心识/主体内省 (mind/heart)")),
    _e("己", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("self", "己身 (oneself)", scope="self")),
    _e("我", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("ego", "我 (I/me)", scope="self")),
    _e("吾", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("my_i", "吾/我之 (I/my)", scope="self")),
    _e("他", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("other", "他人/他者 (other)")),
    _e("此", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("this", "此 (this)")),
    _e("彼", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("that", "彼 (that)")),
    _e("其", "PRONOUN", "DeixisPronoun", "G0_LOGIC", Stratum.S1, _s("its", "其 (its/his/their)")),
    _e("律", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("law_dynamics", "动力学规律 (dynamical law)")),
    _e("理", "CARRIER", "RegisterTag", "G2_INV", Stratum.S1, _s("formal_theory", "形式理域 (formal invariant)")),
    _e("用", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1,
       _s("use_channel", "施用/运用 (use / apply)"),
       _s("empirical_contact", "经验接触/施用 (empirical contact / use)", school="register", category="CARRIER", erlangen="G1_PROJ", stratum=Stratum.S2)),
    _e("向", "CARRIER", "RegisterTag", "G5_FW2", Stratum.S3, _s("orientation", "生生立向 (normative orientation)")),
    _e("公", "CARRIER", "RegisterTag", "G0_LOGIC", Stratum.S1, _s("commons", "无主公域 (arbiter-free common ground)")),
    _e("实", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("real_state", "实存状态 (actual/real)")),
    _e("虚", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("open_empty", "虚空/开放余地 (open/unclosed)")),
    _e("小", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("small", "小/局部 (small/narrow)")),
    _e("大", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("large", "大/广博 (large/great)")),
    _e("全", "PROPERTY", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("whole", "全/全局 (whole/all)")),
    _e("据", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("evidence", "依据/凭据 (evidence/basis)")),
    _e("病", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1, _s("pathology", "病态/失调 (pathology/failure)")),
    _e("尚", "ADV_DEGREE", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("still_yet", "尚且 (still/yet)")),
    _e("历", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("undergo", "历经/跨步 (undergo across steps)")),
    _e("时", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("time_horizon", "时程/视界 (time/horizon)")),
    _e("弱", "PROPERTY", "PropertyAdj", "G3_DYN", Stratum.S1, _s("weak", "虚弱/衰弱 (weak/weaken)")),
    _e("动", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("move_change", "变动/演化步 (move/change)")),
    _e("静", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("still", "静止不动 (still/invariant)")),
    _e("天下", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("world", "天下全域 (the whole world)")),
    _e("验", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S2, _s("monitor", "有限实证检验 (Rule 2 finite monitor)")),
    _e("生", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1,
       _s("arise_generate", "生发/产生 (arise/generate)"),
       _s("shengsheng", "向〔生〕生生 (open future for life)", school="shengsheng", stratum=Stratum.S3)),

    # --- 6. Core Embodied Verbs, Observers, Interventions, Properties ---
    _e("观", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("observe_flow", "随流静观 (observe)")),
    _e("照", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("mirror_observe", "如镜映照 (mirror/reflect)")),
    _e("识", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("discern", "辨识分类 (discern)")),
    _e("拿", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("acquire_handle", "取用边界柄 (acquire handle)")),
    _e("取", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("take_interface", "择取接口柄 (take interface)")),
    _e("持", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("hold_pivot", "稳持边界之枢 (hold revocably)")),
    _e("放", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("release_handle", "松释所持柄把 (release)")),
    _e("舍", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("relinquish", "主动舍去 (relinquish)")),
    _e("交", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("handoff", "可撤回移交 (revocable handoff)")),
    _e("留", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("keep_margin", "留有退路与裕度 (keep margin)")),
    _e("撤", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("withdraw_revoke", "可逆回撤 (revoke/withdraw)")),
    _e("抓", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("grasp_collapse", "强攥缩减自由度 (grasp/collapse)", effect_kind="lock")),
    _e("束", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("bind_constrict", "捆束令路径坍缩 (constrict)", effect_kind="lock")),
    _e("控", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("control", "单向操控 (control)", effect_kind="lock")),
    _e("耗", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("consume_draw", "消耗存量 (draw/consume)")),
    _e("竭", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("exhaust", "涸竭耗尽 (exhaust)")),
    _e("扶", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("support_pool", "合流扶持 (support/pool)")),
    _e("移", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("transfer", "跨层迁移 (transfer)")),
    _e("盈", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("overshoot_fill", "过盈饱和 (overshoot/fill)")),
    _e("已", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("cease_on_guard", "知止而止 (stop at guard)")),
    _e("分", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("partition", "切分/分解 (partition/split)")),
    _e("合", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", Stratum.S1, _s("compose", "交会/组合 (compose/merge)")),
    _e("入", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", Stratum.S1, _s("enter", "落入/进入 (enter)")),
    _e("出", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", Stratum.S1, _s("exit", "越出/离开 (exit)")),
    _e("守", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("guard_keep", "持守/保闭 (guard/preserve)")),
    _e("保", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("preserve", "保持不失 (preserve)")),
    _e("闭", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("close_seal", "封闭/闭锁 (close/seal)", effect_kind="lock")),
    _e("开", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("open", "开放/开启 (open)", effect_kind="open_interface")),
    _e("断", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("sever", "切断/断绝 (sever)", effect_kind="sever_inflow")),
    _e("绝", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("cut_off", "绝断/阻绝 (cut off)", effect_kind="sever_inflow")),
    _e("盲", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("blind", "致盲/遮蔽 (blind)", effect_kind="blind_external")),
    _e("锁", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("lock", "吸锁/锁死 (lock)", effect_kind="lock")),
    _e("校", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("calibrate", "校验/校对 (calibrate/check)")),
    _e("察", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("probe_observe", "察验/探察 (probe/observe)")),
    _e("读", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("readout", "读取坐标 (readout)")),
    _e("重读", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("reread", "新鲜重读 (fresh post-commit reread)")),
    _e("选", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("select", "择取/选择 (select)")),
    _e("指", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("point_refer", "指涉/指向 (point/refer)")),
    _e("概", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("generalize", "概括/以偏概全 (generalize)")),
    _e("代", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("substitute", "替代/代换 (substitute)")),
    _e("喜", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", Stratum.S1, _s("rejoice", "喜悦/因物而喜 (rejoice)")),
    _e("悲", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", Stratum.S1, _s("grieve", "悲伤/因己而悲 (grieve)")),
    _e("知", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("know", "知晓/辨知 (know/discern)")),
    _e("行", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("act_run", "践行/运行 (act/execute)")),
    _e("言", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", Stratum.S1, _s("speak", "言说/表达 (speak/articulate)")),
    _e("思", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", Stratum.S1, _s("think", "思索 (think)")),
    _e("学", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("learn", "学习/共学 (learn)")),
    _e("立", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("establish", "确立/建构 (establish)")),
    _e("成", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("form", "生成/成就 (become/form)")),
    _e("坏", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("decay", "崩坏/失稳 (decay/break)")),
    _e("化", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("transform", "跨载体转化 (transform)")),
    _e("反", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", Stratum.S1, _s("invert_counter", "反演/负反馈/反例 (invert/counter)")),
    _e("续", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("continue", "延续/接续 (continue)")),
    _e("返", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("return", "返回/可逆折返 (return)")),
    _e("展", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("unfold", "展开 (unfold)")),
    _e("退", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("retreat", "撤退/保留退路 (retreat/withdraw)")),
    _e("进", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("advance", "推进/前进 (advance)")),
    _e("护", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("guard", "护持/防偏 (guard)")),
    _e("防", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("prevent", "防范 (prevent)")),
    _e("探", "OBSERVE", "ObserverAction", "G1_PROJ", Stratum.S1, _s("probe", "探查/探测 (probe)")),
    _e("转", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("switch_turn", "转向/切换 (switch/turn)")),
    _e("通", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("pass_through", "贯通/通达 (pass through)")),
    _e("贯", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("thread_through", "贯通/因果穿透 (causal pass-through)")),
    _e("兴", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("flourish", "兴起 (flourish)")),
    _e("衰", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("decline", "衰落 (decline)")),
    _e("盛", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("abundant", "丰盛 (abundant)")),
    _e("灭", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("extinguish", "灭绝 (extinguish)")),
    _e("息", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("rest_cease", "止息/休复 (cease/recover)")),
    _e("枯", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("deplete", "枯竭 (deplete)")),
    _e("失", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("lose", "失去/损失 (lose)")),
    _e("得", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("obtain", "获得 (obtain)")),
    _e("有", "VERB_ACTION", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("exists_have", "存在/拥有 (exists/have)")),
    _e("是", "VERB_COPULA", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("is", "系词是 (is)")),
    _e("在", "VERB_LOC", "GrammarParticle", "G0_LOGIC", Stratum.S1, _s("located_at", "在于 (located at)")),
    _e("同", "PRED", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("same", "同一/对易一致 (same/commute)")),
    _e("异", "PRED", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("distinct", "相异/可分 (distinct)")),
    _e("等", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1,
       _s("wait", "等待/待机 (wait/await)"),
       _s("equal", "相等 (equal)", school="logic", category="PRED", erlangen="G0_LOGIC")),
    _e("拉", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("pull", "牵拉位移 (pull along direction)")),
    _e("切", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("cut_split", "切分整体 (cut/split)")),
    _e("拼", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("assemble_merge", "拼接合拢 (assemble/merge)")),
    _e("借", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("borrow", "借取并立约偿还 (borrow)")),
    _e("还", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("return_repay", "归还清偿 (return/repay)")),
    _e("给", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("give", "给予移交 (give/transfer)")),
    _e("夺", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("seize_deprive", "强夺并阻返还 (seize/deprive)", effect_kind="lock")),
    _e("说", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", Stratum.S1, _s("say_state", "陈述言说 (say/state)")),
    _e("问", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("ask_inquire", "询问探求 (ask/inquire)")),
    _e("答", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", Stratum.S1, _s("answer_reply", "应答回应 (answer/reply)")),
    _e("藏", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("hide_conceal", "藏匿遮蔽 (hide/conceal)")),
    _e("隐", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", Stratum.S1, _s("conceal_withhold", "隐匿/有所隐 (conceal/withhold)")),
    _e("骗", "DO_INTERVENE", "InterventionAction", "G4_PERSP", Stratum.S1, _s("deceive", "欺骗误导 (deceive/mislead)", effect_kind="blind_external")),
    _e("停", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("stop_halt", "停止运动 (stop/halt)")),
    _e("溢", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("overflow", "盈满外溢 (overflow)")),
    _e("毁", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("destroy", "毁坏移除 (destroy)", effect_kind="sever_inflow")),
    _e("破", "DO_INTERVENE", "InterventionAction", "G3_DYN", Stratum.S1, _s("break_breach", "破损突破 (break/breach)", effect_kind="sever_inflow")),
    _e("存", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("persist", "存续 (persist)")),
    _e("亡", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("perish", "消亡 (perish)")),
    _e("流", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1, _s("flow", "因果流/流动 (flow)")),
    _e("核", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("kernel", "不变核 (kernel)")),
    _e("界", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("boundary", "接口划分境 (boundary/partition)")),
    _e("态", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("state", "系统状态 (state)")),
    _e("步", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("step", "演化步 (step)")),
    _e("层", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("layer", "层级/尺度 (layer/scale)")),
    _e("际", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("transition_edge", "耦合关系步 (transition relation)")),
    _e("量", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("amount", "量度 (amount)")),
    _e("序", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("order", "序结构 (order)")),
    _e("储", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("reserve", "储量/安全垫 (reserve/storage)")),
    _e("补", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1, _s("supply", "外源补给 (supply)")),
    _e("限", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("horizon", "有界视界/上限 (horizon/limit)")),
    _e("正", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("positive", "正锥/非负 (positive)")),
    _e("距", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("distance", "分辨距 (distance)")),
    _e("率", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("rate", "概率/比率 (rate/probability)")),
    _e("熵", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("entropy", "相对熵 (relative entropy)")),
    _e("害", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1, _s("harm", "单向不可逆损害 (irreversible harm)")),
    _e("常", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("eternal_invariant", "恒常/跨全步不变 (eternal/invariant)")),
    _e("新", "PROPERTY", "PropertyAdj", "G3_DYN", Stratum.S1, _s("fresh_new", "新近/新鲜 (fresh/new)")),
    _e("旧", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("stale_old", "既往/陈旧 (stale/old)")),
    _e("绩", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("score_record", "绩效摘要 (score/metric)")),
    _e("内", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("internal", "内部/界内 (internal)", scope="self")),
    _e("外", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("external", "外部/界外 (external)", scope="external")),
    _e("上", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("upper", "上界/上方 (upper)")),
    _e("下", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("lower", "下界/下方 (lower)")),
    _e("多", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("many", "多/高量 (many)")),
    _e("少", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("few", "少/低量 (few)")),
    _e("长", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("long", "长久 (long)")),
    _e("短", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("short", "短暂 (short)")),
    _e("今", "CARRIER", "TemporalAnchor", "G0_LOGIC", Stratum.S1, _s("now", "当际/此刻 (now)")),
    _e("昔", "CARRIER", "TemporalAnchor", "G0_LOGIC", Stratum.S1, _s("past", "昔日 (past)")),
    _e("先", "PROPERTY", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("prior", "先序 (prior)")),
    _e("后", "PROPERTY", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("later", "后续 (later)")),
    _e("本", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("root_basis", "根本/不变量本位 (basis/invariant)")),
    _e("末", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("derivative_end", "枝末 (secondary/surface)")),
    _e("真", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("true_actual", "真实 (true/actual)")),
    _e("假", "PROPERTY", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("suppose_false", "假如/虚假 (suppose/false)")),
    _e("伪", "PROPERTY", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("falsehood", "伪妄 (falsehood)")),
    _e("善", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("good_adept", "善/良 (good/adept)")),
    _e("恶", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("bad_averse", "恶/劣 (bad/averse)")),
    _e("贤", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("worthy", "贤能 (worthy)")),
    _e("亲", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("close_kin", "亲近 (close/kin)")),
    _e("重", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("heavy_weight", "厚重/看重 (heavy/value)")),
    _e("轻", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("light_slight", "轻薄/轻视 (light/slight)")),
    _e("高", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("high", "高 (high)")),
    _e("卑", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("low", "卑下 (low)")),
    _e("远", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("far", "远 (far)")),
    _e("近", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("near", "近 (near)")),
    _e("美", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("beauty", "美 (fair/admirable)")),
    _e("丑", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("ugly", "丑 (ill/ugly)")),
    _e("尊", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("honor", "尊崇 (honor)")),
    _e("贵", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("precious", "贵重 (precious)")),
    _e("贱", "PROPERTY", "PropertyAdj", "G4_PERSP", Stratum.S1, _s("lowly", "轻贱 (lowly)")),
    _e("蛙", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("frog", "井蛙 (frog)")),
    _e("鹑", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("quail", "鹌鹑 (quail)")),
    _e("趾", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("foot_toe", "足趾 (foot)")),
    _e("武", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("martial_virtue", "止戈之武 (true martial restraint)")),
    _e("天", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("heaven_nature", "天道/自然全域 (nature/sky)")),
    _e("地", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("earth_ground", "大地/基底 (ground)")),
    _e("水", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("water", "水 (water)")),
    _e("火", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("fire", "火 (fire)")),
    _e("山", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("mountain", "山 (mountain)")),
    _e("门", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("gate", "门限/接口关口 (gate)")),
    _e("路", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("path", "路径 (path)")),
    _e("环", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("cycle", "闭环/循环 (cycle/loop)")),
    _e("余", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("headroom", "余量 (headroom/margin)")),
    _e("裕", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("slack", "裕度 (slack/reserve)")),
    _e("稳", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("stable", "稳健 (stable)")),
    _e("危", "PROPERTY", "PropertyAdj", "G3_DYN", Stratum.S1, _s("peril", "危殆 (perilous)")),
    _e("安", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("safe", "安稳 (safe)")),
    _e("治", "VERB_ACTION", "EmbodiedVerb", "G2_INV", Stratum.S1, _s("order_govern", "治序 (bring to order)")),
    _e("乱", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("disorder", "失序/混乱 (disorder)")),
    _e("明", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("clear", "明晰/可见 (clear/discerning)")),
    _e("暗", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("opaque", "昏暗/不可分 (dark/opaque)")),
    _e("广", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("broad", "宽广 (broad)")),
    _e("窄", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("narrow", "狭窄 (narrow)")),
    _e("缓", "ADV_DEGREE", "PropertyAdj", "G2_INV", Stratum.S1, _s("gradual", "缓慢 (gradual)")),
    _e("渐", "ADV_DEGREE", "PropertyAdj", "G2_INV", Stratum.S1, _s("incrementally", "渐进 (incrementally)")),
    _e("永", "ADV_DEGREE", "PropertyAdj", "G2_INV", Stratum.S1, _s("perpetual", "永续 (perpetual)")),
    _e("复", "ADV_DEGREE", "LogicCombinator", "G2_INV", Stratum.S1, _s("again_restore", "复又/再次 (again/restore)")),
    _e("仍", "ADV_DEGREE", "LogicCombinator", "G2_INV", Stratum.S1, _s("still_persist", "仍然/依旧 (still)")),
    _e("一", "NUMERAL", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("one", "一 (one)")),
    _e("二", "NUMERAL", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("two", "二 (two)")),
    _e("两", "NUMERAL", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("both", "两 (both/two)")),
    _e("三", "NUMERAL", "LogicCombinator", "G0_LOGIC", Stratum.S1, _s("three", "三 (three)")),
    _e("白", "PROPERTY", "PropertyAdj", "G0_LOGIC", Stratum.S1, _s("white", "白 (white)")),
    _e("马", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("horse", "马 (horse)")),
    _e("秦", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("qin", "秦 (Qin)")),
    _e("汉", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("han", "汉 (Han)")),
    _e("关", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("pass_gate", "关隘 (border gate)")),
    _e("独立", "PRED", "LogicCombinator", "G2_INV", Stratum.S1, _s("independent", "独立正交 (independent)")),
    _e("盲区", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("blind_spot", "对角盲区 (blind spot)", scope="self")),
    _e("余量", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("headroom", "转向余量 (headroom)")),
    _e("内储", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("internal_reserve", "内部储量 (internal reserve)", scope="self")),
    _e("外补", "CARRIER", "DomainCarrier", "G3_DYN", Stratum.S1, _s("external_supply", "外部补给 (external supply)", scope="external")),
    _e("闭环", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("closed_loop", "自锁闭环 (closed loop)")),
    _e("系统", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("system", "系统 (system)")),
    _e("接口", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("interface", "观测接口 (interface)")),
    _e("边界", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("boundary", "边界 (boundary)")),
    _e("规则", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("rule", "动力学规则 (rule)")),
    _e("信号", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("signal", "信号 (signal)")),
    _e("证据", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("evidence", "有限证据 (evidence)")),
    _e("局部", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("local", "局部 (local)")),
    _e("全局", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("global", "全局 (global)")),
    _e("表面", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("surface", "表面 (surface)", scope="surface")),
    _e("底层", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("underlying", "底层 (deep)", scope="deep")),
    _e("足", "PROPERTY", "PropertyAdj", "G2_INV", Stratum.S1, _s("sufficient", "足够/足以 (sufficient)")),
    _e("杯", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("cup", "杯子/容器载体 (cup)")),
    _e("桌", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("table", "桌面/支承面 (table)")),
    _e("边", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("edge", "边缘边界 (edge/boundary)")),
    _e("桌边", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("table_edge", "桌边边界 (table edge)")),
    _e("扶手", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("handrail", "扶手支撑柄 (handrail/support)")),
    _e("栏杆", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("railing", "栏杆支撑物 (handrail/railing)")),
    _e("急", "ADV_DEGREE", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("urgent_rapid", "急迫/迅速 (urgently/rapidly)")),
    _e("鸟", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("bird", "活体飞鸟 (bird)")),
    _e("雏鸟", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("fledgling_bird", "脆弱雏鸟 (fragile fledgling)")),
    _e("羽", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("feather_wing", "羽翼 (feather/wing)")),
    _e("伤", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", Stratum.S1, _s("injured", "损伤/伤害 (injure/harm)")),
    _e("坠", "PROPERTY", "PropertyAdj", "G3_DYN", Stratum.S1, _s("fall_drop", "坠落跌落 (fall/drop)")),
    _e("信", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("trust_credit", "信用/信约 (trust/credit)")),
    _e("原体", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("original_body", "完整原体 (original intact body)")),
    _e("无知", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("ignorant", "不知/无知 (uninformed/ignorant)")),
    _e("有所隐", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("withholding", "有所隐匿 (withholding/concealing)")),
    _e("向外", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("outward", "向外方向 (outward)", direction="outward", scope="external")),
    _e("向内", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("inward", "向内方向 (inward)", direction="inward", scope="self")),
    _e("误", "PROPERTY", "PropertyAdj", "G1_PROJ", Stratum.S1, _s("mistaken", "谬误/错误 (mistaken/false)")),
    _e("甲", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("party_a", "主体甲 (party A)")),
    _e("乙", "NOUN", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("party_b", "主体乙 (party B)")),
    _e("真底", "CARRIER", "DomainCarrier", "G2_INV", Stratum.S1, _s("true_bottom", "真实底层 (true bottom)", scope="deep")),
    _e("伪名", "CARRIER", "DomainCarrier", "G1_PROJ", Stratum.S1, _s("false_name", "虚假名号 (false label)", scope="surface")),
    _e("新系统", "CARRIER", "DomainCarrier", "G0_LOGIC", Stratum.S1, _s("new_system", "新系统 (new system)")),
    _e("不足为据", "PRED", "LogicCombinator", "G2_INV", Stratum.S1, _s("insufficient_evidence", "不足以为据 (insufficient evidence)")),
)

LEXICON: dict[str, LexEntry] = {entry.glyph: entry for entry in _RAW_ENTRIES}

# Multi-character lexemes sorted longest-first for greedy forward segmentation.
# Intentionally excludes `XX` reduplications (`君君`, `生生`) and reflexive
# combinations (`自校`, `自守`) so compositional transformations see their parts.
MULTI_WORD_LEXEMES: tuple[str, ...] = tuple(
    sorted(
        (k for k in LEXICON if len(k) > 1),
        key=len,
        reverse=True,
    )
)

POLYSEMOUS_GLYPHS: frozenset[str] = frozenset({"止", "若", "者", "能", "循"})

GRADABLE_PUTATIVE_ADJS: frozenset[str] = frozenset({
    "老", "幼", "小", "大", "贤", "亲", "重", "轻", "高", "卑",
    "远", "近", "美", "丑", "善", "恶", "尊", "贵", "贱", "少",
    "多", "弱", "强", "实", "虚", "新", "旧", "明", "广", "窄",
})

CAUSATIVE_CHANGE_VERBS: frozenset[str] = frozenset({
    "断", "绝", "盲", "锁", "闭", "开", "动", "静", "弱", "强",
    "兴", "灭", "安", "乱", "止", "退", "生", "立", "坏", "成",
    "通", "枯", "失", "得", "存", "亡", "治",
})

ROLE_NOUNS: frozenset[str] = frozenset({
    "君", "臣", "父", "子", "人", "民", "名", "物", "体", "道",
})

PAIRED_POLES: tuple[tuple[str, str], ...] = (
    ("物", "己"),
    ("内", "外"),
    ("彼", "此"),
    ("上", "下"),
    ("先", "后"),
    ("名", "实"),
    ("表", "底"),
    ("言", "行"),
    ("生", "灭"),
    ("兴", "衰"),
    ("秦", "汉"),
    ("天", "地"),
    ("君", "臣"),
    ("父", "子"),
)


def _select_sense_entry(
    entry: LexEntry,
    school_key: str,
) -> LexEntry | None:
    norm = school_key.strip().lower()
    if entry.glyph == "当" and norm in DANG_SPLIT_TAGS:
        spec = DANG_SPLIT_TAGS[norm]
        return LexEntry(
            glyph=f"当@{spec['school']}",
            category=spec["category"],
            fiber=spec["fiber"],
            erlangen=spec["erlangen"],
            stratum=spec["stratum"],
            senses=({"sense": spec["school"], "gloss": spec["gloss"], "replacement": spec["replacement"]},),
        )
    for s in entry.senses:
        s_school = str(s.get("school", "")).lower()
        s_name = str(s.get("sense", "")).lower()
        s_tag = str(s.get("sense_tag", "")).lower()
        if norm in (s_school, s_name) or (s_tag and norm in s_tag):
            new_cat = str(s.get("category", entry.category))
            new_erl = str(s.get("erlangen", entry.erlangen))
            new_stratum = s.get("stratum", entry.stratum)
            reordered = (s,) + tuple(other for other in entry.senses if other is not s)
            return replace(
                entry,
                category=new_cat,
                erlangen=new_erl,
                stratum=new_stratum,
                senses=reordered,
            )
    return None


def lookup_lex(
    token: str,
    *,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> LexEntry:
    """Look up `token` with optional `@sense`, `context_school`, and `custom_lexicon`.

    Per AGENTS.md Rule 2 (`依然未知`): unknown tokens and `如` are never discarded
    as deadwood; they resolve to an explicit `UNMAPPED_YET` entry.
    """
    if custom_lexicon and token in custom_lexicon:
        return custom_lexicon[token]

    # Explicit `@tag` annotation (e.g. `当@即`, `当@今`, `当@应`, `止@mozi`, `止@zuozhuan`)
    if "@" in token:
        base, _, tag = token.partition("@")
        base_entry: LexEntry | None = None
        if custom_lexicon and base in custom_lexicon:
            base_entry = custom_lexicon[base]
        elif base in LEXICON:
            base_entry = LEXICON[base]
        if base_entry is not None:
            selected = _select_sense_entry(base_entry, tag)
            if selected is not None:
                return selected

    entry = LEXICON.get(token)
    if entry is not None:
        if context_school:
            selected = _select_sense_entry(entry, context_school)
            if selected is not None:
                return selected
        return entry

    return LexEntry(
        glyph=token,
        category="UNMAPPED_YET",
        fiber="UnmappedYet",
        erlangen="UNMAPPED",
        stratum=Stratum.S1,
        senses=(_s("unmapped_yet", f"{token} 依然未知 (Rule 2)", status="依然未知"),),
    )


def disambiguate_with_context(
    entry: LexEntry,
    *,
    context_text: str = "",
    context_school: str | None = None,
) -> tuple[LexEntry, dict[str, Any] | None]:
    """Disambiguate polysemous entry using `context_school` or hint glyphs in `context_text`.

    Returns `(resolved_entry, ambiguity_record_or_None)`.
    """
    if len(entry.senses) <= 1 or entry.glyph in ("当", "生") and entry.glyph != "生":
        # Note: `当` is handled by FW2 dual-guard in parser; `生` disambiguates via `生生`
        pass

    if entry.glyph == "生":
        if "生生" in context_text or "向生" in context_text or context_school == "shengsheng":
            selected = _select_sense_entry(entry, "shengsheng")
            if selected is not None:
                return selected, None
        return entry, None

    if entry.glyph not in POLYSEMOUS_GLYPHS:
        return entry, None

    if context_school:
        selected = _select_sense_entry(entry, context_school)
        if selected is not None:
            return selected, None

    if context_text:
        for s in entry.senses:
            hints = s.get("hint_glyphs", ())
            if any(h in context_text for h in hints):
                school = str(s.get("school", ""))
                selected = _select_sense_entry(entry, school) if school else None
                if selected is not None:
                    return selected, None

    # Ambiguity remains unresolved by context
    amb = {
        "glyph": entry.glyph,
        "selected": entry.senses[0].get("sense_tag", entry.senses[0].get("sense")),
        "candidates": [s.get("sense_tag", s.get("sense")) for s in entry.senses],
        "resolved_by": "default",
    }
    return entry, amb


__all__ = [
    "CAUSATIVE_CHANGE_VERBS",
    "DANG_SPLIT_TAGS",
    "GRADABLE_PUTATIVE_ADJS",
    "LEXICON",
    "LexEntry",
    "MULTI_WORD_LEXEMES",
    "PAIRED_POLES",
    "POLYSEMOUS_GLYPHS",
    "ROLE_NOUNS",
    "disambiguate_with_context",
    "lookup_lex",
]
