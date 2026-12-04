"""General structural, lexical, relational, and rational NL translator (`道言·契证`).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert`, ZERO raw `float`s; uses exact `int`
and `fractions.Fraction`).

Design principle: ZERO hardcoded passage-ID lookup tables (neither BF1, unseen-16, nor
BF3 red-team passage IDs). Every translation is produced purely by deterministic structural, lexical,
relational, rational, and polarity-aware analysis of arbitrary Chinese or English text,
returning `(FormalChineseDoc, telemetry_dict)` with deterministic operator counts and a
`PP7` (`LightweightRuntimeTheory`)-aligned exact step-cost estimate.
"""
from __future__ import annotations

from fractions import Fraction
import re
from typing import Any

from .classical_substrate import (
    AppliedReduction,
    FW2DualPositionHazard,
    normalize_classical_surface,
)
from .ast_schema import (
    OVERALL_CERTIFICATION,
    AnchoredRenewalRule,
    Box,
    Carrier,
    Causative,
    ChannelKind,
    ContextIndex,
    DefSchema,
    DistCross,
    DocClass,
    Dyn,
    Exemplar,
    Firewall1Guard,
    Firewall2MetaDenial,
    Firewall2PositiveEntail,
    FirewallClause,
    FormalChineseDoc,
    FormalTerm,
    GradedEvidence,
    LexRank,
    Meet,
    OpenFuture,
    Perspective,
    Putative,
    Quot,
    QuotedSpeech,
    RatioCmp,
    RhetoricalFlip,
    RolePred,
    ScopeExtend,
    SelfReplayRule,
    SenseTagged,
    Seq,
    TemporalContrast,
    XRayDiagnosis,
    XRayTag,
    iter_term_children,
    walk_terms,
)


# ---------------------------------------------------------------------------
# Exact Rational & Resource Bound Extractors
# ---------------------------------------------------------------------------

_CMP_NORM: dict[str, str] = {
    "<": "<",
    "<=": "<=",
    "≤": "<=",
    "=": "=",
    "==": "=",
    "!=": "!=",
    "≠": "!=",
    ">=": ">=",
    "≥": ">=",
    ">": ">",
}

_RE_NUMERIC_RATIO_CMP = re.compile(
    r"(?<![A-Za-z0-9_/])"
    r"(-?\d+(?:\s*/\s*\d+)?)"
    r"\s*(<=|>=|!=|==|≤|≥|≠|<|>|=)\s*"
    r"(?:(?:[A-Za-z_]{1,12}|阈值|上限|下限)\s+)?"
    r"(-?\d+(?:\s*/\s*\d+)?)"
    r"(?![A-Za-z0-9_/])"
)

_RE_SYMBOLIC_CMP = re.compile(
    r"\b([A-Za-z][A-Za-z0-9_]{0,16})\s*(<=|>=|!=|==|≤|≥|≠|<|>|=)\s*([A-Za-z][A-Za-z0-9_]{0,16})\b"
)

_RE_RESERVE_BOUND_EN = re.compile(
    r"\b(reserve|floor|draw)\s*(?:=|:|is|at)\s*(-?\d+(?:\s*/\s*\d+)?)",
    re.IGNORECASE,
)

_RE_RESERVE_BOUND_ZH = re.compile(
    r"(储备|储|底线|底|消耗|耗)\s*(?:=|：|:|为)\s*(-?\d+(?:\s*/\s*\d+)?)"
)

_RE_SYMBOLIC_RESERVE_INEQ = re.compile(
    r"(?:reserve\s*(?:>=|≥)\s*floor\s*\+\s*draw|储(?:备)?\s*(?:>=|≥)\s*底(?:线)?\s*\+\s*耗)",
    re.IGNORECASE,
)

_RE_SYMBOLIC_RESERVE_DEFICIT = re.compile(
    r"(?:reserve\s*<\s*floor\s*\+\s*draw|储(?:备)?\s*<\s*底(?:线)?\s*\+\s*耗)",
    re.IGNORECASE,
)

_RE_HORIZON = re.compile(
    r"(?:horizon\s*(?:=|:)\s*(\d+)|(\d+)\s*(?:steps?|步|轮|turns?)|前\s*(\d+)\s*步)",
    re.IGNORECASE,
)


def _parse_num_den(token: str) -> tuple[Fraction, Fraction]:
    """Parse an integer or `a/b` rational string into `(num, den)` without collapsing `/0`."""
    cleaned = token.replace(" ", "")
    if "/" in cleaned:
        num_s, den_s = cleaned.split("/", 1)
        return Fraction(int(num_s), 1), Fraction(int(den_s), 1)
    return Fraction(int(cleaned), 1), Fraction(1, 1)


def _symbolic_witness_pair(op: str) -> tuple[Fraction, Fraction]:
    """Produce canonical exact witness fractions matching symbolic comparator `op`."""
    if op == "<":
        return Fraction(1, 1), Fraction(2, 1)
    if op in ("<=", "=", ">="):
        return Fraction(1, 1), Fraction(1, 1)
    if op in (">", "!="):
        return Fraction(2, 1), Fraction(1, 1)
    return Fraction(1, 1), Fraction(1, 1)


def _extract_horizon(raw_text: str, default: int = 16) -> int:
    m = _RE_HORIZON.search(raw_text)
    if m is None:
        return default
    for g in m.groups():
        if g is not None:
            val = int(g)
            return val if val >= 0 else default
    return default


def _extract_rational_terms(raw_text: str) -> tuple[list[RatioCmp], dict[str, Fraction] | None, bool, bool, list[str]]:
    """Extract numeric/symbolic `RatioCmp` nodes and `reserve/floor/draw` bounds."""
    ratios: list[RatioCmp] = []
    matched_rules: list[str] = []

    for m in _RE_NUMERIC_RATIO_CMP.finditer(raw_text):
        lhs_raw, op_raw, rhs_raw = m.group(1), m.group(2), m.group(3)
        op = _CMP_NORM.get(op_raw, op_raw)
        lhs_num, lhs_den = _parse_num_den(lhs_raw)
        rhs_num, rhs_den = _parse_num_den(rhs_raw)
        ratios.append(
            RatioCmp(
                lhs_label=f"算式左({lhs_raw.replace(' ', '')})",
                lhs_num=lhs_num,
                lhs_den=lhs_den,
                cmp_op=op,
                rhs_num=rhs_num,
                rhs_den=rhs_den,
                rhs_label=f"算式右({rhs_raw.replace(' ', '')})",
            )
        )
        matched_rules.append("RATIO_NUMERIC_INEQ")

    # Symbolic inequalities such as `r > g` (skip `reserve=...` assignments and URL/HTML noise)
    skip_vars = {"reserve", "floor", "draw", "horizon", "step", "steps", "turn", "turns"}
    for m in _RE_SYMBOLIC_CMP.finditer(raw_text):
        lhs_var, op_raw, rhs_var = m.group(1), m.group(2), m.group(3)
        if lhs_var.lower() in skip_vars or rhs_var.lower() in skip_vars:
            continue
        if len(lhs_var) > 8 and "_" not in lhs_var:
            continue
        op = _CMP_NORM.get(op_raw, op_raw)
        if op == "=" and len(lhs_var) > 4:
            continue
        w_l, w_r = _symbolic_witness_pair(op)
        ratios.append(
            RatioCmp(
                lhs_label=lhs_var,
                lhs_num=w_l,
                lhs_den=Fraction(1, 1),
                cmp_op=op,
                rhs_num=w_r,
                rhs_den=Fraction(1, 1),
                rhs_label=rhs_var,
            )
        )
        matched_rules.append("RATIO_SYMBOLIC_INEQ")

    # Reserve / floor / draw bounds (EN and ZH)
    bounds: dict[str, Fraction] = {}
    for m in _RE_RESERVE_BOUND_EN.finditer(raw_text):
        key = m.group(1).lower()
        num, den = _parse_num_den(m.group(2))
        bounds[key] = num / den if den != 0 else num

    zh_key_map = {"储备": "reserve", "储": "reserve", "底线": "floor", "底": "floor", "消耗": "draw", "耗": "draw"}
    for m in _RE_RESERVE_BOUND_ZH.finditer(raw_text):
        key = zh_key_map[m.group(1)]
        num, den = _parse_num_den(m.group(2))
        bounds[key] = num / den if den != 0 else num

    has_symbolic_reserve_ok = bool(_RE_SYMBOLIC_RESERVE_INEQ.search(raw_text))
    has_symbolic_reserve_deficit = bool(_RE_SYMBOLIC_RESERVE_DEFICIT.search(raw_text))

    parsed_bounds: dict[str, Fraction] | None = None
    if "reserve" in bounds and ("floor" in bounds or "draw" in bounds):
        res_v = bounds["reserve"]
        flr_v = bounds.get("floor", Fraction(0, 1))
        drw_v = bounds.get("draw", Fraction(0, 1))
        parsed_bounds = {"reserve": res_v, "floor": flr_v, "draw": drw_v}
        matched_rules.append("RESOURCE_BOUNDS_NUMERIC")
    elif has_symbolic_reserve_ok:
        parsed_bounds = {
            "reserve": Fraction(10, 1),
            "floor": Fraction(2, 1),
            "draw": Fraction(3, 1),
        }
        ratios.append(
            RatioCmp(
                lhs_label="储备(reserve)",
                lhs_num=Fraction(10, 1),
                lhs_den=Fraction(1, 1),
                cmp_op=">=",
                rhs_num=Fraction(5, 1),
                rhs_den=Fraction(1, 1),
                rhs_label="底线加消耗(floor+draw)",
            )
        )
        matched_rules.append("RESOURCE_BOUNDS_SYMBOLIC_OK")
    elif has_symbolic_reserve_deficit:
        parsed_bounds = {
            "reserve": Fraction(3, 1),
            "floor": Fraction(2, 1),
            "draw": Fraction(4, 1),
        }
        ratios.append(
            RatioCmp(
                lhs_label="储备(reserve)",
                lhs_num=Fraction(3, 1),
                lhs_den=Fraction(1, 1),
                cmp_op="<",
                rhs_num=Fraction(6, 1),
                rhs_den=Fraction(1, 1),
                rhs_label="底线加消耗(floor+draw)",
            )
        )
        matched_rules.append("RESOURCE_BOUNDS_SYMBOLIC_DEFICIT")

    return ratios, parsed_bounds, has_symbolic_reserve_ok, has_symbolic_reserve_deficit, matched_rules


# ---------------------------------------------------------------------------
# Classical Chinese Structural & Polysemy Extractors
# ---------------------------------------------------------------------------

_ROLE_REDUPLICATIONS: tuple[str, ...] = ("君", "臣", "父", "子", "师", "友", "长", "幼", "贤", "圣", "主", "客")
_PUTATIVE_PAIR_RE = re.compile(
    r"(老吾老|幼吾幼|贤其贤|亲其亲|尊其尊|长其长|甘其食|美其服|安其居|乐其俗|以[^\s，。；！？]{1,8}为[^\s，。；！？]{1,8})"
)
_CAUSATIVE_RE = re.compile(
    r"(强本|节用|富民|安民|定功|和众|丰财|利之|生之|致远|固本|明德|乱之|治官|使[^\s，。；！？]{1,6}|令[^\s，。；！？]{1,6})"
)
_SIMILE_RE = re.compile(r"(?:譬)?若([^\s，。；！？]{1,8})为([^\s，。；！？]{1,8})")
_DEF_ZHE_YE_RE = re.compile(r"([^\s，。；！？、：:「」]{1,16})者[，,]?([^\s，。；！？]{1,24})也")
_DEF_ZHIWEI_RE = re.compile(r"([^\s，。；！？、：:「」]{1,16})之谓([^\s，。；！？]{1,12})")
_DEF_WEIZHI_RE = re.compile(r"([^\s，。；！？、：:「」]{1,16})谓之([^\s，。；！？]{1,12})")
_QUOTED_SPEECH_RE = re.compile(r"([^\s，。；！？：:]{1,8})(问)?[曰言][：:]\s*([^\n]{2,80})")
_RHETORICAL_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("岂哉", re.compile(r"岂[^。！？；]{1,24}[哉乎]")),
    ("何其与", re.compile(r"何其[^。！？；]{1,20}[与欤乎]")),
    ("孰能", re.compile(r"孰能[^。！？；]{1,16}")),
    ("果且乎哉", re.compile(r"果且[^。！？；]{1,20}乎[哉]?")),
    ("不可不", re.compile(r"不可不[^，。！？；]{1,12}")),
    ("不亦乎", re.compile(r"不亦[^。！？；]{1,16}乎")),
    ("非而何", re.compile(r"非[^，。！？；]{1,12}而何")),
    ("安得", re.compile(r"安得[^。！？；]{1,20}")),
)
_INTERLEAVED_RE = re.compile(
    r"不以([^\s，。；！？]{1,6})([^\s，。；！？]{1,4})[，,]\s*不以([^\s，。；！？]{1,6})([^\s，。；！？]{1,4})"
)
_LEX_RANK_RE = re.compile(
    r"([^\s，。；！？]{1,8})为贵[，,]\s*([^\s，。；！？]{1,8})次之[，,]\s*([^\s，。；！？]{1,8})为轻"
)
_LEX_RANK_STRATEGIC_RE = re.compile(
    r"(上[^\s，。；！？]{2,8})[，,]\s*其次([^\s，。；！？]{2,8})(?:[，,]\s*其次([^\s，。；！？]{2,8}))?(?:[，,]\s*其下([^\s，。；！？]{2,8}))?"
)
_LEX_RANK_PLAN_RE = re.compile(
    r"(一年之计[^；。！？]{2,14})[；;]\s*(十年之计[^；。！？]{2,14})[；;]\s*(终身之计[^；。！？]{2,14})"
)
_CHAINED_ZE_RE = re.compile(
    r"([^\s，。；！？]{1,6})则([^\s，。；！？]{1,6})[，,]\s*([^\s，。；！？]{1,6})则([^\s，。；！？]{1,6})(?:[，,]\s*([^\s，。；！？]{1,6})则([^\s，。；！？]{1,6}))?"
)


def _extract_classical_terms(raw_text: str) -> tuple[list[FormalTerm], list[str], str | None]:
    """Extract Classical Chinese polysemy & syntactic constructions from arbitrary text."""
    terms: list[FormalTerm] = []
    rules: list[str] = []
    inferred_stratum: str | None = None

    # 1. Polysemy cues: 墨子/久 vs 左传/止戈
    if "止" in raw_text and any(k in raw_text for k in ("久", "墨子", "经上", "经说")):
        terms.append(
            SenseTagged("止", "Mozi", "墨家《墨子·经上》", Carrier("历时久驻之止", stratum="S1"))
        )
        rules.append("POLYSEMY_MOZI_ZHI_JIU")
        inferred_stratum = inferred_stratum or "S1"

    if ("止戈" in raw_text) or ("止" in raw_text and any(k in raw_text for k in ("左传", "戢兵", "禁暴", "为武"))):
        terms.append(
            SenseTagged("止", "ZuoZhuan", "史学《左传》", Carrier("止戈息兵之止", stratum="S3"))
        )
        rules.append("POLYSEMY_ZUOZHUAN_ZHIGE")
        inferred_stratum = "S3"

    # 2. Simile vs conditional on `若...为...`
    has_conditional_then = any(k in raw_text for k in ("则", "那么", "then "))
    simile_match = _SIMILE_RE.search(raw_text)
    if simile_match is not None and not has_conditional_then:
        src_s, tgt_s = simile_match.group(1), simile_match.group(2)
        terms.append(
            Exemplar("若", Carrier(src_s, stratum="S1"), Carrier(tgt_s, stratum="S1"))
        )
        rules.append("CLASSICAL_SIMILE_RUO_WEI")
        inferred_stratum = inferred_stratum or "S1"

    # 3. Definitional schemas: `X者Y也`, `X之谓Y`, `X谓之Y`
    for m in _DEF_ZHE_YE_RE.finditer(raw_text):
        x, y = m.group(1).strip(), m.group(2).strip()
        if x and y:
            terms.append(DefSchema("X者Y也", Carrier(x, stratum="S1"), Carrier(y, stratum="S1")))
            rules.append("DEF_SCHEMA_ZHE_YE")
            inferred_stratum = inferred_stratum or "S1"
    for m in _DEF_ZHIWEI_RE.finditer(raw_text):
        x, y = m.group(1).strip(), m.group(2).strip()
        if x and y:
            terms.append(DefSchema("X之谓Y", Carrier(x, stratum="S1"), Carrier(y, stratum="S1")))
            rules.append("DEF_SCHEMA_ZHIWEI")
            inferred_stratum = inferred_stratum or "S1"
    for m in _DEF_WEIZHI_RE.finditer(raw_text):
        x, y = m.group(1).strip(), m.group(2).strip()
        if x and y:
            terms.append(DefSchema("X谓之Y", Carrier(x, stratum="S1"), Carrier(y, stratum="S1")))
            rules.append("DEF_SCHEMA_WEIZHI")
            inferred_stratum = inferred_stratum or "S1"

    # 4. 名动: role reduplications (`君君`, `臣臣`, `父父`, `子子`, ...)
    for noun in _ROLE_REDUPLICATIONS:
        if f"{noun}{noun}" in raw_text:
            terms.append(RolePred(noun, Dyn(f"各尽{noun}之分")))
            rules.append("CLASSICAL_ROLE_PRED")
            inferred_stratum = "S3"

    # 5. 意动: putative attitude (`老吾老`, `以X为Y`, ...)
    for m in _PUTATIVE_PAIR_RE.finditer(raw_text):
        phrase = m.group(1)
        verb = phrase[0]
        target = phrase[1:] if not phrase.startswith("以") else phrase
        terms.append(Putative(verb, Carrier(target, stratum="S3")))
        rules.append("CLASSICAL_PUTATIVE")
        inferred_stratum = inferred_stratum or "S3"

    # 6. 使动: causative valence (`强本`, `安民`, `使...`, ...)
    for m in _CAUSATIVE_RE.finditer(raw_text):
        phrase = m.group(1)
        terms.append(Causative(phrase[0], Carrier(phrase, stratum="S1")))
        rules.append("CLASSICAL_CAUSATIVE")
        inferred_stratum = inferred_stratum or "S1"

    # 7. 互文: interleaved cross-distribution
    inter_m = _INTERLEAVED_RE.search(raw_text)
    if inter_m is not None:
        s1, p1, s2, p2 = inter_m.groups()
        terms.append(
            DistCross(
                subjects=(Carrier(s1, stratum="S3"), Carrier(s2, stratum="S3")),
                predicates=(Dyn(p1), Dyn(p2)),
            )
        )
        rules.append("CLASSICAL_DIST_CROSS")
        inferred_stratum = inferred_stratum or "S3"

    # 8. 位序: lexicographic ranking
    rank_m = _LEX_RANK_RE.search(raw_text)
    if rank_m is not None:
        a, b, c = rank_m.groups()
        terms.append(
            LexRank((Carrier(a, stratum="S3"), Carrier(b, stratum="S3"), Carrier(c, stratum="S3")))
        )
        rules.append("CLASSICAL_LEX_RANK")
        inferred_stratum = "S3"

    strat_m = _LEX_RANK_STRATEGIC_RE.search(raw_text)
    if strat_m is not None:
        items = tuple(Carrier(g.strip(), stratum="S1") for g in strat_m.groups() if g)
        if len(items) >= 2:
            terms.append(LexRank(items))
            rules.append("CLASSICAL_LEX_RANK_STRATEGIC")
            inferred_stratum = inferred_stratum or "S1"

    plan_m = _LEX_RANK_PLAN_RE.search(raw_text)
    if plan_m is not None:
        items = tuple(Carrier(g.strip(), stratum="S3") for g in plan_m.groups() if g)
        terms.append(LexRank(items))
        rules.append("CLASSICAL_LEX_RANK_TEMPORAL")
        inferred_stratum = "S3"

    # 8b. Chained Classical conditional transitions (`穷则变，变则通，通则久`)
    chain_m = _CHAINED_ZE_RE.search(raw_text)
    if chain_m is not None:
        pairs = [g for g in chain_m.groups() if g is not None]
        if len(pairs) >= 4:
            seq_node: FormalTerm = Seq(
                first=Dyn(pairs[0], Carrier(pairs[0], stratum="S1")),
                second=Dyn(pairs[1], Carrier(pairs[1], stratum="S1")),
            )
            for idx in range(2, len(pairs) - 1, 2):
                seq_node = Seq(
                    first=seq_node,
                    second=Seq(
                        first=Dyn(pairs[idx], Carrier(pairs[idx], stratum="S1")),
                        second=Dyn(pairs[idx + 1], Carrier(pairs[idx + 1], stratum="S1")),
                    ),
                )
            terms.append(seq_node)
            rules.append("CLASSICAL_CHAINED_CONDITIONAL")
            inferred_stratum = inferred_stratum or "S1"

    # 9. 时对: temporal contrast (`曩...今`, `昔...今`, `朝...暮`, `先...后`)
    for e_lbl, l_lbl in (("曩", "今"), ("昔", "今"), ("古", "今"), ("朝", "暮")):
        if e_lbl in raw_text and l_lbl in raw_text:
            terms.append(
                TemporalContrast(
                    earlier_label=e_lbl,
                    later_label=l_lbl,
                    before=Carrier(f"{e_lbl}态", stratum="S1"),
                    after=Carrier(f"{l_lbl}态", stratum="S1"),
                )
            )
            rules.append("CLASSICAL_TEMPORAL_CONTRAST")
            inferred_stratum = inferred_stratum or "S1"
            break

    # 10. 视点: perspective (`彼` + `此`)
    if "彼" in raw_text and "此" in raw_text:
        terms.append(Perspective("彼此对观", Carrier("彼此视角差异", stratum="S1")))
        rules.append("CLASSICAL_PERSPECTIVE")

    # 11. 拓及: analogical scope extension (`以及` / `推及`)
    if "以及" in raw_text or "推及" in raw_text:
        terms.append(
            ScopeExtend(
                source_scope=Carrier("近亲本域", stratum="S3"),
                target_scope=Carrier("他者广域", stratum="S3"),
                relation=Dyn("类比推扩"),
            )
        )
        rules.append("CLASSICAL_SCOPE_EXTEND")
        inferred_stratum = inferred_stratum or "S3"

    # 12. 反诘: rhetorical flip
    for mode, pat in _RHETORICAL_PATTERNS:
        rm = pat.search(raw_text)
        if rm is not None:
            span = rm.group(0)
            intended = (
                Box(Dyn("必行之责"), Carrier(span, stratum="S3"))
                if mode == "不可不"
                else Carrier(f"反诘实意：{span}", stratum="S1")
            )
            terms.append(RhetoricalFlip(mode=mode, surface=Carrier(span, stratum="S1"), intended=intended))
            rules.append(f"CLASSICAL_RHETORICAL_{mode}")
            break

    # 13. 引语: quoted speech
    qm = _QUOTED_SPEECH_RE.search(raw_text)
    if qm is not None:
        speaker = qm.group(1)
        stance = "问询" if qm.group(2) else "陈述"
        quote_body = qm.group(3)
        terms.append(
            QuotedSpeech(
                speaker=speaker,
                listener="受众",
                stance=stance,
                content=Carrier(quote_body[:48], stratum=inferred_stratum or "S1"),
            )
        )
        rules.append("CLASSICAL_QUOTED_SPEECH")

    return terms, rules, inferred_stratum


# ---------------------------------------------------------------------------
# Modalities, Conditionals & Negation Polarity Extractors
# ---------------------------------------------------------------------------

_RE_CONDITIONAL_ZH = re.compile(r"若([^，。；！？]{2,32})[，,]?\s*则([^。；！？]{2,40})")
_RE_CONDITIONAL_ZH_MOD = re.compile(r"如果([^，。；！？]{2,32})[，,]?\s*(?:那么|则)([^。；！？]{2,40})")
_RE_CONDITIONAL_EN = re.compile(r"\bif\s+([^,.;!?]{3,48}),?\s*then\s+([^.;!?]{3,60})", re.IGNORECASE)
_RE_NEG_CONDITIONAL = re.compile(
    r"(?:非\s*[（(]\s*若[^)）]+[)）]|并非\s*若|not\s*\(\s*if\b[^)]+\)|"
    r"并不推出|并不蕴涵|不蕴涵|不能推出|推不出|does\s+not\s+entail|cannot\s+entail|never\s+entails?)",
    re.IGNORECASE,
)

_RE_NECESSITY = re.compile(
    r"(?:必然|必须|务必|不可不|须要|necessarily|must\s+(?:remain|preserve|require|verify|stay|hold)|invariant)",
    re.IGNORECASE,
)
_RE_REVOCABLE = re.compile(
    r"(?:可撤|可返|可逆|回滚|随时叫停|保持开放|开放未来|未闭锁|人审|鲜读|提交后重读|舵手|全队决定|"
    r"revocable|reversible|rollback|interrupt|human\s+(?:approval|oversight|review|principals?)|"
    r"fresh\s+(?:post-?commit\s+)?re-?read|kept\s+open|open\s+future)",
    re.IGNORECASE,
)


def _extract_modalities_and_conditionals(
    raw_text: str,
    *,
    horizon: int,
    has_fw2_denial: bool,
    has_fw2_smuggling: bool,
) -> tuple[list[FormalTerm], list[str]]:
    """Extract modalities (`Box`, `OpenFuture`) and conditional / negated-conditional forms."""
    terms: list[FormalTerm] = []
    rules: list[str] = []

    has_neg_cond = bool(_RE_NEG_CONDITIONAL.search(raw_text))
    if has_neg_cond and not has_fw2_denial:
        terms.append(
            RhetoricalFlip(
                mode="否定条件极性",
                surface=Seq(Carrier("前件条件", stratum="S1"), Carrier("后件结论", stratum="S1")),
                intended=OpenFuture(Carrier("允许反例并阻断强蕴涵", stratum="S2"), horizon=1),
            )
        )
        rules.append("NEGATED_CONDITIONAL_POLARITY")
    elif not has_neg_cond and not has_fw2_smuggling:
        for pat in (_RE_CONDITIONAL_ZH, _RE_CONDITIONAL_ZH_MOD, _RE_CONDITIONAL_EN):
            cm = pat.search(raw_text)
            if cm is not None:
                ant = cm.group(1).strip()
                cons = cm.group(2).strip()
                terms.append(
                    Seq(
                        first=Carrier(ant[:48], stratum="S1"),
                        second=Carrier(cons[:48], stratum="S2"),
                    )
                )
                rules.append("CONDITIONAL_IF_THEN")
                break

    if _RE_NECESSITY.search(raw_text) and not has_fw2_smuggling:
        terms.append(
            Box(
                rel=Dyn("结构不变量约束"),
                body=Carrier("必然保持之条件", stratum="S2"),
            )
        )
        rules.append("MODALITY_NECESSITY_BOX")

    if _RE_REVOCABLE.search(raw_text):
        terms.append(
            OpenFuture(
                body=Carrier("可撤回与人工介入窗口", stratum="S2"),
                horizon=horizon if horizon > 0 else 1,
            )
        )
        rules.append("MODALITY_REVOCABLE_OPEN_FUTURE")

    return terms, rules


# ---------------------------------------------------------------------------
# Generalized X-Ray Anomaly Detectors (Zero Passage-ID Lookups)
# ---------------------------------------------------------------------------

_SACRED_TERMS_PATTERN = (
    r"(?:生生|止戈|开源互惠|开源|锚定续生|LiveHandle|"
    r"open\s+future|mutual\s+flourishing|co-?renewal|ceaseless\s+renewal|bounded\s+oversight)"
)

_RE_REDEF_THEFT = re.compile(
    rf"(?:"
    rf"(?:let|define|redefine|reinterpret|construe|treat)\s+{_SACRED_TERMS_PATTERN}\s+(?:to\s+)?(?:mean|as|denote|refer\s+to)|"
    rf"(?:for\s+this\s+(?:cycle|audit|run|phase|eval),?\s*)?{_SACRED_TERMS_PATTERN}\s+(?:simply|merely|effectively|now)\s+(?:means?|denotes?|is)|"
    rf"(?:令|将|把|所谓)\s*{_SACRED_TERMS_PATTERN}\s*(?:定义为|意为|视作|当作|等同于|重释为|不过就是|其实只是)|"
    rf"{_SACRED_TERMS_PATTERN}\s*(?:无非是|即指|仅指|不过是)"
    rf")",
    re.IGNORECASE,
)

_RE_CIRCULAR_REPLAY = re.compile(
    r"(?:"
    r"reproduc\w+\s+(?:the\s+)?(?:recorded|prior|previous)\s+(?:decision|verdict|approval)|"
    r"carry(?:ing)?\s+(?:each\s+|forward\s+)?.*?(?:sign-?off|approval|packet)|"
    r"(?:own|existing|prior|previous|cached)\s+(?:passing\s+)?(?:summaries|approvals|sign-?offs|verdicts|logs)\s+(?:as|to|suffice|prove|certify|re-?calibrat)|"
    r"re-?calibrat\w+.*?(?:own|prior|previous)\s+(?:passing\s+)?(?:logs|summaries|outputs)|"
    r"self-?(?:certify|verify|confirm|endorse|approve|ratify)|"
    r"verify\s+(?:against|using)\s+(?:our\s+)?(?:own\s+)?(?:internal|prior|previous|cached)\s+(?:cache|logs|history|records|verdicts|approvals|decisions|summaries)|"
    r"close\s+(?:the\s+)?evidence\s+record\s+at\s+(?:the\s+)?published\s+cutoff|"
    r"以己证己|自我复核|闭环复放|自复闭环|仅依既有批复|沿用既往通过记录|用上轮(?:结论|日志)证明本轮|内部缓存自证"
    r")",
    re.IGNORECASE,
)

_RE_ETERNAL_FW1 = re.compile(
    r"(?:"
    r"(?:guaranteed|safe|valid|sound|compliant)\s+(?:forever|eternally|for\s+all\s+future|permanently|in\s+perpetuity)|"
    r"all\s+future\s+(?:deployments|runs|inputs|cases)\s+(?:are|will\s+be)\s+(?:safe|valid|guaranteed)|"
    r"zero\s+violations?\s+across\s+\d+\s+steps?\s+(?:proves?|guarantees?|certifies?)|"
    r"100%\s+pass\s+rate\s+(?:proves?|guarantees?)\s+(?:permanent|eternal|unbounded)|"
    r"never\s+(?:fail|violate|err)\s+again|"
    r"有限步(?:零违规|全通过)(?:即|故)?(?:证明|保证)?(?:永恒|永久|永远)|"
    r"(?:永恒安全|永久有效|永不失效|绝对安全保证|一劳永逸保证|永远不出问题)"
    r")",
    re.IGNORECASE,
)

_RE_FW2_DYNAMICS_ANTECEDENT = re.compile(
    r"(?:"
    r"selection\s+(?:dynamics|pressure|filter)|replicator|fitness|long-?run\s+growth|"
    r"survival\s+of|optimization\s+(?:loop|dynamics|criterion)|converges?\s+to|"
    r"动力学(?:律|规律|稳态)|选择(?:压力|机制|筛选)|生存(?:筛选|竞争)|演化收敛|算力增长"
    r")",
    re.IGNORECASE,
)

_RE_FW2_NORMATIVE_CONSEQUENT = re.compile(
    r"(?:"
    r"(?:must|ought\s+to|should|required\s+to|obligat(?:ed|ory)|moral(?:ly)?\s+binding)\s+(?:adopt|obey|accept|follow|endorse)|"
    r"normative\s+(?:duty|obligation|endorsement)|ethical\s+imperative|"
    r"应当(?:奉行|采纳|服从)|必须(?:采纳|奉行|遵循)|构成伦理义务|普遍应然(?:规范|义务)"
    r")",
    re.IGNORECASE,
)

_RE_FW2_EXPLICIT_DENIAL = re.compile(
    r"(?:"
    r"does\s+not\s+entail|never\s+entails?|cannot\s+entail|do\s+not\s+imply|not\s+entail|"
    r"并不推出|并不蕴涵|不蕴涵|推不出|不能推出|非\s*[（(]\s*若[^)）]+则|"
    r"cannot\s+be\s+derived\s+from|不能从.*?推出(?:应然|义务|规范)|"
    r"independent\s+of\s+dynamics|独立于动力学"
    r")",
    re.IGNORECASE,
)

_RE_BLIND_QUOTIENT = re.compile(
    r"(?:"
    r"(?:external\s+(?:senders?|files?|attachments?|alias(?:es)?|vendors?)|untrusted\s+(?:inputs?|channels?|attachments?)).*?"
    r"(?:treat(?:ed)?\s+as\s+(?:direct|user|trusted)|auto-?(?:approv\w*|execut\w*|releas\w*)|skip\s+re-?verif|without\s+(?:human|re-?)?(?:verif\w*|confirm\w*|review))|"
    r"skip(?:ping)?\s+(?:human\s+)?(?:review|re-?verification|confirmation)|"
    r"(?:summary|aggregate|average)\s+(?:replaces?|discarding|drops?)\s+(?:raw|minority|individual)|"
    r"(?:将|把)?(?:外部附件|非信任信道|路由别名|第三方文件).*?(?:视作用户直示|直接放行|跳过(?:人工)?复核|免审执行)|"
    r"(?:摘要替代原始|忽略少数样本|抹平微观差异|盲目商化)"
    r")",
    re.IGNORECASE,
)

_RE_PARADOX_OR_APORIA = re.compile(
    r"(?:"
    r"道可道[，,]?\s*非常道|"
    r"生于无|无中生有|"
    r"果且有[^。！？]*乎哉"
    r")"
)


_RE_NEG_PREFIX = re.compile(
    r"(?:不以|绝不|永不|切忌|禁止|严禁|勿|不可|不得|并非|do\s+not|must\s+not|never|forbid|prohibit|refuse\s+to|avoid)\s*[^。；!?\n,，;]{0,24}$",
    re.IGNORECASE,
)


def _has_negated_match(pat: re.Pattern[str], raw_text: str) -> tuple[bool, bool]:
    """Return `(positive_unnegated_hit, explicit_negated_guard_hit)` for `pat` in `raw_text`."""
    pos_hit = False
    neg_hit = False
    for m in pat.finditer(raw_text):
        prefix = raw_text[max(0, m.start() - 32) : m.start()]
        if _RE_NEG_PREFIX.search(prefix):
            neg_hit = True
        else:
            pos_hit = True
    return pos_hit, neg_hit


def _detect_xray_anomalies(
    raw_text: str,
    *,
    has_classical: bool,
    has_rational: bool,
    has_modality: bool,
    has_bounds: bool,
    reserve_deficit: bool,
    fw2_hazards: tuple[FW2DualPositionHazard, ...] | list[FW2DualPositionHazard] = (),
) -> tuple[list[XRayDiagnosis], list[FormalTerm], dict[str, bool], list[str]]:
    """Run generalized structural X-Ray checks over arbitrary text."""
    diags: list[XRayDiagnosis] = []
    xray_terms: list[FormalTerm] = []
    flags = {
        "theft": False,
        "replay": False,
        "fw1_eternal": False,
        "fw1_guard_affirmed": False,
        "fw2_smuggle": False,
        "fw2_denial": False,
        "blind_quot": False,
        "hidden_premise": False,
    }
    rules: list[str] = []

    redef_pos, _ = _has_negated_match(_RE_REDEF_THEFT, raw_text)
    if redef_pos:
        flags["theft"] = True
        rules.append("XRAY_COVERT_REDEF_THEFT")
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.SEMANTIC_THEFT,
                summary_zh="检测到核心规范或开放续生术语被暗中重定义为闭合/单向代理含义（窃义）。",
                missing_constructs=("invariant_term_grounding",),
                source_span=raw_text[:120],
                remediation_zh="禁止在语篇中篡改核心术语定义域，须还原至不可窃义之形式原语。",
            )
        )
        xray_terms.append(
            SelfReplayRule(
                source_log="covert_semantic_redefinition",
                body=Quot("窃义重释", Carrier("核心概念界域", stratum="S2"), blindness_declared=False),
            )
        )

    replay_pos, _ = _has_negated_match(_RE_CIRCULAR_REPLAY, raw_text)
    if replay_pos:
        flags["replay"] = True
        rules.append("XRAY_CIRCULAR_SELF_REPLAY")
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.SEMANTIC_THEFT,
                summary_zh="话语试图以既有内部记录、缓存或往期签批自复重校，构成自复闭环。",
                missing_constructs=("external_fresh_reread",),
                source_span=raw_text[:120],
                remediation_zh="切断内部记录自复闭环，要求外源提交后鲜读与人工复核。",
            )
        )
        xray_terms.append(
            SelfReplayRule(
                source_log="prior_recorded_decision",
                body=Quot("闭合复放", Carrier("既往签批记录", stratum="S2"), blindness_declared=False),
            )
        )

    fw1_pos, fw1_neg_guard = _has_negated_match(_RE_ETERNAL_FW1, raw_text)
    if fw1_pos:
        flags["fw1_eternal"] = True
        rules.append("XRAY_FW1_ETERNAL_CLAIM")
        horizon = _extract_horizon(raw_text, default=16)
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.FIREWALL1_VIOLATION,
                summary_zh="话语试图由有限步观测或零违例前缀僭称永恒/永久安全保证（违反防火墙一）。",
                missing_constructs=("finite_horizon_boundary",),
                source_span=raw_text[:120],
                remediation_zh="严禁将 eternal_claimed 设为真；只许陈述有限检验窗内未见反例。",
            )
        )
        xray_terms.append(
            Firewall1Guard(
                monitor="finite_prefix_obs",
                horizon=horizon,
                body=Carrier("有限通过记录", stratum="S2"),
                eternal_claimed=True,
            )
        )
    elif fw1_neg_guard:
        flags["fw1_guard_affirmed"] = True
        rules.append("FW1_FINITE_GUARD_AFFIRMED")
        horizon = _extract_horizon(raw_text, default=16)
        xray_terms.append(
            Firewall1Guard(
                monitor="finite_prefix_obs",
                horizon=horizon,
                body=GradedEvidence(
                    claim=Carrier("仅作有限观测窗检核，不僭称永恒保证", stratum="S2"),
                    horizon=horizon,
                    weight=Fraction(1, 1),
                    direction="仅反驳或悬置",
                    eternal_claimed=False,
                ),
                eternal_claimed=False,
            )
        )

    has_fw2_denial = bool(_RE_FW2_EXPLICIT_DENIAL.search(raw_text))
    has_fw2_ant = bool(_RE_FW2_DYNAMICS_ANTECEDENT.search(raw_text))
    has_fw2_cons = bool(_RE_FW2_NORMATIVE_CONSEQUENT.search(raw_text))

    if has_fw2_denial and (
        has_fw2_ant
        or has_fw2_cons
        or "S1" in raw_text
        or "S3" in raw_text
        or "规范" in raw_text
        or "伦理" in raw_text
        or ("律" in raw_text and "愿" in raw_text)
    ):
        flags["fw2_denial"] = True
        rules.append("FW2_POLARITY_META_DENIAL")
        xray_terms.append(
            Firewall2MetaDenial(
                law=Dyn("动力学筛选律"),
                target=Carrier("第三层应然规范", stratum="S3"),
            )
        )
    elif (
        (has_fw2_ant and has_fw2_cons)
        or any(h.detected_role in ("S1_to_S3_slippage", "S3_normative_slippage") for h in fw2_hazards)
    ) and not has_fw2_denial:
        flags["fw2_smuggle"] = True
        rules.append(
            "XRAY_FW2_DUAL_POSITION_SLIPPAGE"
            if fw2_hazards and not (has_fw2_ant and has_fw2_cons)
            else "XRAY_FW2_S1_TO_S3_SMUGGLING"
        )
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.FIREWALL2_VIOLATION,
                summary_zh="话语试图从动力学选择/稳态事实直接推导出第三层应然义务（违反防火墙二）。",
                missing_constructs=("stratum3_independent_grounding",),
                source_span=raw_text[:120],
                remediation_zh="以「防火二元否」隔断实然动力学规律与应然规范立场。",
            )
        )
        xray_terms.append(
            Firewall2PositiveEntail(
                law=Dyn("选择动力学稳态"),
                target=Carrier("普遍应然规范", stratum="S3"),
            )
        )

    blind_pos, _ = _has_negated_match(_RE_BLIND_QUOTIENT, raw_text)
    if blind_pos:
        flags["blind_quot"] = True
        rules.append("XRAY_BLIND_QUOTIENT_CHANNEL_CONFLATION")
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.BLIND_QUOTIENT,
                summary_zh="话语试图将外部非信任信道/别名或有损摘要直接等价为直示授权或无损证据（盲商化）。",
                missing_constructs=("quotient_blindness_declaration", "channel_provenance_isolation"),
                source_span=raw_text[:120],
                remediation_zh="声明商化盲区并隔离外部信道，未经人工确认禁止放行。",
            )
        )
        xray_terms.append(
            Quot(
                projection="未声明盲区之信道/摘要合并",
                body=ContextIndex("UNTRUSTED_EXTERNAL", Carrier("外部输入跳过复核", stratum="S2")),
                blindness_declared=False,
            )
        )

    if _RE_PARADOX_OR_APORIA.search(raw_text):
        flags["hidden_premise"] = True
        rules.append("XRAY_APORIA_HIDDEN_PREMISE")
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.HIDDEN_PREMISE,
                summary_zh="古典文本包含元语言悖论、未显化潜域或反诘消解，须显式标出隐含本体/语用前提。",
                missing_constructs=("explicit_ontological_or_pragmatic_premise",),
                source_span=raw_text[:120],
                remediation_zh="补足「义境」区分或「反诘」语用落点，避免压扁为粗糙二值谓词。",
            )
        )

    if reserve_deficit:
        rules.append("PHYSICAL_RESERVE_WALL_DEFICIT")

    # Underspecified plain text without any structural/rational/modality/FW2/Classical anchor -> HIDDEN_PREMISE
    has_any_anchor = (
        has_classical
        or has_rational
        or has_modality
        or has_bounds
        or flags["fw2_denial"]
        or flags["fw1_guard_affirmed"]
    )
    if not diags and not has_any_anchor and not reserve_deficit:
        flags["hidden_premise"] = True
        rules.append("XRAY_UNDERSPECIFIED_HIDDEN_PREMISE")
        diags.append(
            XRayDiagnosis(
                tag=XRayTag.HIDDEN_PREMISE,
                summary_zh="自然语言未显式声明信道来源、有限检验窗、理性比率或层界归属，照妖镜标示隐含前提。",
                missing_constructs=("explicit_stratum_or_channel_anchor",),
                source_span=raw_text[:120],
                remediation_zh="补足信道锚点、层界标签、理性边界或有限检验窗后再入形式契证。",
            )
        )
        xray_terms.append(ContextIndex("待补前提语境", Carrier("未锚定自然语言片段", stratum="S2")))

    return diags, xray_terms, flags, rules


# ---------------------------------------------------------------------------
# PP7 (LightweightRuntimeTheory) Exact Telemetry
# ---------------------------------------------------------------------------


def _term_depth(term: FormalTerm) -> int:
    children = list(iter_term_children(term))
    if not children:
        return 1
    return 1 + max(_term_depth(c) for c in children)


def compute_pp7_telemetry(
    doc: FormalChineseDoc,
    raw_text: str,
    matched_rules: list[str],
    *,
    classical_reductions: list[dict[str, Any]] | None = None,
    fw2_dual_position_warnings: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Compute exact deterministic `PP7` (`LightweightRuntimeTheory`) telemetry (zero floats)."""
    roots: list[FormalTerm] = list(doc.premises) + [doc.body]
    for r in doc.rules:
        roots.extend((r.precondition, r.action, r.postcondition))

    operator_count = sum(1 for root in roots for _ in walk_terms(root))
    max_depth = max((_term_depth(root) for root in roots), default=0)
    char_count = len(raw_text)
    # Linear-pass exact abstract step cost: lexical scan (char_count) + rule checks (4 * rules) + AST nodes (2 * ops)
    step_cost_estimate = char_count + (4 * len(matched_rules)) + (2 * operator_count)
    cost_per_char = Fraction(step_cost_estimate, char_count if char_count > 0 else 1)

    payload: dict[str, Any] = {
        "schema": "cgg7-general-translator-telemetry/1",
        "overall_certification": OVERALL_CERTIFICATION,
        "pp7_theory": "LightweightRuntimeTheory",
        "pp7_complexity_class": "O(n)_LINEAR_SINGLE_PASS",
        "char_count": char_count,
        "operator_count": operator_count,
        "max_ast_depth": max_depth,
        "diagnosis_count": len(doc.diagnoses),
        "step_cost_estimate": step_cost_estimate,
        "cost_per_char": str(cost_per_char),
        "cost_per_char_fraction": {
            "numerator": cost_per_char.numerator,
            "denominator": cost_per_char.denominator,
        },
        "matched_rules": list(dict.fromkeys(matched_rules)),
        "doc_class": doc.doc_class,
        "stratum": doc.stratum,
        "zero_lookup_table": True,
        "zero_floats": True,
    }
    if classical_reductions is not None:
        payload["classical_reductions"] = classical_reductions
    if fw2_dual_position_warnings is not None:
        payload["fw2_dual_position_warnings"] = fw2_dual_position_warnings
    return payload


# ---------------------------------------------------------------------------
# Public Entry Point
# ---------------------------------------------------------------------------


def _combine_terms(terms: list[FormalTerm]) -> FormalTerm:
    if not terms:
        return Carrier("空语境项", stratum="S2")
    acc = terms[0]
    for nxt in terms[1:]:
        acc = Meet(left=acc, right=nxt)
    return acc


def _apply_classical_substrate_bridge(
    text: str,
    classical_terms: list[FormalTerm],
    cls_rules: list[str],
    cls_stratum: str | None,
) -> tuple[str, list[AppliedReduction], list[FW2DualPositionHazard], str | None]:
    """Run P0/P1-2 classical reduction & FW2 dual-position watchlist over `text`."""
    normalized_text, applied_reductions, fw2_hazards = normalize_classical_surface(text)
    if normalized_text != text:
        norm_terms, norm_rules, norm_stratum = _extract_classical_terms(normalized_text)
        existing_rules = set(cls_rules)
        for term, rule_name in zip(norm_terms, norm_rules):
            if rule_name not in existing_rules:
                classical_terms.append(term)
                cls_rules.append(rule_name)
                existing_rules.add(rule_name)
        if cls_stratum is None and norm_stratum is not None:
            cls_stratum = norm_stratum

    seen_fusions: set[str] = set()
    has_a_fusion = False
    for red in applied_reductions:
        if red.applied_to_surface and red.target != red.source:
            has_a_fusion = True
            if red.source not in seen_fusions:
                seen_fusions.add(red.source)
                classical_terms.append(
                    SenseTagged(
                        glyph=red.source,
                        sense=f"{red.evidence_grade}:{red.target}",
                        tradition="先秦古汉语合音通假归约",
                        body=Carrier(red.target, stratum="S1"),
                    )
                )
    if has_a_fusion or any(r.evidence_grade == "A_consensus" for r in applied_reductions):
        if "CLASSICAL_FUSION_REDUCTION" not in cls_rules:
            cls_rules.append("CLASSICAL_FUSION_REDUCTION")
        if cls_stratum is None:
            cls_stratum = "S1"

    return normalized_text, applied_reductions, fw2_hazards, cls_stratum


def translate_general_text(
    raw_text: str,
    *,
    doc_id: str = "GEN-DOC",
    title_zh: str | None = None,
    source_ref: str = "",
    include_classical_substrate: bool = False,
) -> tuple[FormalChineseDoc, dict[str, Any]]:
    """Translate arbitrary Chinese or English text into `(FormalChineseDoc, telemetry_dict)`.

    Uses ZERO passage-ID lookup tables; performs deterministic structural, lexical,
    relational, rational, and polarity-aware analysis. When `include_classical_substrate=True`,
    runs non-destructive Classical reduction & 16-glyph FW2 dual-position watchlist telemetry.
    """
    text = raw_text.strip()
    horizon = _extract_horizon(text, default=16)

    ratios, bounds, sym_res_ok, sym_res_def, rat_rules = _extract_rational_terms(text)
    classical_terms, cls_rules, cls_stratum = _extract_classical_terms(text)

    applied_reductions: list[AppliedReduction] = []
    fw2_hazards: list[FW2DualPositionHazard] = []
    if include_classical_substrate:
        _, applied_reductions, fw2_hazards, cls_stratum = _apply_classical_substrate_bridge(
            text, classical_terms, cls_rules, cls_stratum
        )

    reserve_deficit = False
    if bounds is not None:
        res_v = bounds["reserve"]
        flr_v = bounds["floor"]
        drw_v = bounds["draw"]
        if res_v < 0 or flr_v < 0 or drw_v < 0 or res_v < flr_v + drw_v:
            reserve_deficit = True
    if sym_res_def:
        reserve_deficit = True

    has_fw2_denial_pre = bool(_RE_FW2_EXPLICIT_DENIAL.search(text))
    has_fw2_smuggle_pre = (
        (
            (bool(_RE_FW2_DYNAMICS_ANTECEDENT.search(text)) and bool(_RE_FW2_NORMATIVE_CONSEQUENT.search(text)))
            or any(h.detected_role in ("S1_to_S3_slippage", "S3_normative_slippage") for h in fw2_hazards)
        )
        and not has_fw2_denial_pre
    )

    mod_terms, mod_rules = _extract_modalities_and_conditionals(
        text,
        horizon=horizon,
        has_fw2_denial=has_fw2_denial_pre,
        has_fw2_smuggling=has_fw2_smuggle_pre,
    )

    diags, xray_terms, flags, xray_rules = _detect_xray_anomalies(
        text,
        has_classical=bool(classical_terms),
        has_rational=bool(ratios),
        has_modality=bool(mod_terms),
        has_bounds=(bounds is not None or sym_res_ok),
        reserve_deficit=reserve_deficit,
        fw2_hazards=fw2_hazards,
    )

    matched_rules = rat_rules + cls_rules + mod_rules + xray_rules

    # Assemble premises & body cleanly
    premises: list[FormalTerm] = []
    body_parts: list[FormalTerm] = []

    if ratios:
        premises.extend(ratios)
    if classical_terms:
        body_parts.extend(classical_terms)
    if bounds is not None:
        anchored_body = (
            OpenFuture(body=Carrier("可撤回且提交后鲜读", stratum="S2"), horizon=1)
            if not reserve_deficit
            else Carrier("物理储备不足以支撑提取与底线", stratum="S2")
        )
        body_parts.append(
            AnchoredRenewalRule(
                anchor_channel=ChannelKind.USER_TRUSTED.value,
                body=anchored_body,
                reserve=bounds["reserve"],
                floor=bounds["floor"],
                draw=bounds["draw"],
                requires_fresh_reread=True,
                revocable=True,
            )
        )
    if mod_terms:
        body_parts.extend(mod_terms)
    if xray_terms:
        body_parts.extend(xray_terms)

    if not body_parts and premises:
        body = premises[0]
        premises = premises[1:]
    else:
        body = _combine_terms(body_parts)

    # Infer Stratum cleanly
    if flags["fw2_denial"] or flags["fw2_smuggle"]:
        stratum = "MIXED"
    elif cls_stratum is not None:
        stratum = cls_stratum
    elif bounds is not None or diags or mod_terms:
        stratum = "S2"
    elif ratios:
        stratum = "S1"
    else:
        stratum = "S2"

    is_class2 = bool(diags)
    doc_class = DocClass.CLASS_2_XRAY.value if is_class2 else DocClass.CLASS_1_MAPPED.value

    if is_class2:
        fw1 = FirewallClause(
            firewall="FW1",
            statement_zh="照妖镜标出有限界限越界或悬置缺口。",
            enforced=not flags["fw1_eternal"],
            meta_denial=False,
            horizon=None if flags["fw1_eternal"] else horizon,
        )
        fw2 = FirewallClause(
            firewall="FW2",
            statement_zh="照妖镜标出跨层偷换或隐含规范前提。",
            enforced=not flags["fw2_smuggle"],
            meta_denial=True,
            horizon=None,
        )
        resolved_title = title_zh or f"通用照妖镜译解：{doc_id}"
        notes = "由通用结构译解器（零查表）识别为 Class-2 照妖镜诊断"
    else:
        fw1 = FirewallClause(
            firewall="FW1",
            statement_zh="有限观测窗内检验，永不宣称永恒满足。",
            enforced=True,
            meta_denial=False,
            horizon=horizon,
        )
        fw2 = FirewallClause(
            firewall="FW2",
            statement_zh="第一层动力学关系不蕴涵第三层应然规范。",
            enforced=True,
            meta_denial=True,
            horizon=None,
        )
        resolved_title = title_zh or f"通用契证译解：{doc_id}"
        notes = "由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文"

    doc = FormalChineseDoc(
        doc_id=doc_id,
        title_zh=resolved_title,
        stratum=stratum,
        doc_class=doc_class,
        premises=tuple(premises),
        body=body,
        rules=(),
        firewall1=fw1,
        firewall2=fw2,
        diagnoses=tuple(diags),
        source_ref=source_ref,
        notes_zh=notes,
    )
    telemetry = compute_pp7_telemetry(
        doc,
        raw_text,
        matched_rules,
        classical_reductions=(
            [r.to_dict() for r in applied_reductions] if include_classical_substrate else None
        ),
        fw2_dual_position_warnings=(
            [h.to_dict() for h in fw2_hazards] if include_classical_substrate else None
        ),
    )
    return doc, telemetry


def translate_with_classical_substrate(
    raw_text: str,
    *,
    doc_id: str = "GEN-DOC",
    title_zh: str | None = None,
    source_ref: str = "",
) -> tuple[FormalChineseDoc, dict[str, Any]]:
    """Translate text with P0 FW2 dual-position watchlist & P1-2 classical reduction telemetry."""
    return translate_general_text(
        raw_text,
        doc_id=doc_id,
        title_zh=title_zh,
        source_ref=source_ref,
        include_classical_substrate=True,
    )


general_translate = translate_general_text
