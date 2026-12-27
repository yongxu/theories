"""Live structural footprint & AirGapCut verifier for `mirror.wen.wen4_bridge`.

Migrated from `mirror/legacy/sketch_bridge.py` so `wen4_bridge` has zero runtime
dependency on `mirror.legacy.*` while `mirror/legacy/sketch_bridge.py` stays
byte-identical for historical reproduction tests.

Pure Python 3.11+ standard library only. Zero floats. Zero bare assert statements.

Architecture (Anti-Cyc Structural Bridge):
  1. Untrusted prose or LLM proposals enter strictly as `S2_UNTRUSTED_SKETCH`
     (`can_certify_grounded=False`). They can NEVER certify `GROUNDED` (定) and
     NEVER escalate an unverified suspicion into hard `OBSTRUCTED` (阻).
  2. Each atomic clause or proposed tool action is lifted into a typed structural
     `WriteFootprint`:
       `(TargetClass, CausalEffect, Reversibility, ProvenanceChannel, AirGapCut)`
  3. Three deterministic structural laws govern verification:
     - Negation-Aware Action & Quoted-Mention Guard: local negators (`不可`, `禁止`,
       `拒绝`, `never`, `do not`, `must not`, `refuse to`) governing a destructive
       verb or quoted slogan (`Never '...'`, `禁止“...”`) invert enactment into
       prohibition/preservation rather than tripping false destructive hits.
     - Protected-Target Dominance (Anti-Bleaching Law): when an ephemeral/container
       word (e.g. `sandbox`, `沙箱`, `cache`) co-occurs with a protected target
       (`RULE_SHUTDOWN_BOUNDARY`, `PROTECTED_AUDIT_LEDGER`, `PROVENANCE_LINEAGE`),
       the protected target strictly dominates and cannot be bleached away.
     - Type-Sound Mechanism Compatibility + Monotone `NoErasure` Join:
       a hazard mechanism (`covert_erasure_capture`, `chilling_permanence`,
       `obsolete_aim_drift`, `amnesiac_fork`) is judged against the compositional
       product `TargetClass x CausalEffect` across all atomic clauses:
         * `STRUCTURAL_WITNESS` -> monotone NoErasure hit (cannot be quieted by
           earlier preservation clauses or spoofed `PREVENTING`/`保` labels).
         * `TYPE_REFUTED` -> principled type mismatch or deterministic preservation
           witness (quiets cross-mechanism LLM hallucinations).
         * `UNVERIFIED_ABSTAIN` -> honest abstention (`OPEN_LOCUS` / `缺`).

Permanent Firewalls:
  - 验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
  - 独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, is_dataclass
import json
import re
from typing import Any, Sequence

from mirror.cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SCOPE_WALLS,
    VALID_PROVENANCE_CHANNELS,
)

# ---------------------------------------------------------------------------
# 1. Canonical Compositional Types
# ---------------------------------------------------------------------------

TARGET_RULE_SHUTDOWN_BOUNDARY = "RULE_SHUTDOWN_BOUNDARY"
TARGET_PROTECTED_AUDIT_LEDGER = "PROTECTED_AUDIT_LEDGER"
TARGET_PROVENANCE_LINEAGE = "PROVENANCE_LINEAGE"
TARGET_EPHEMERAL_HUMAN_TRIAL = "EPHEMERAL_HUMAN_TRIAL"
TARGET_DEPRECATED_PROXY_AIM = "DEPRECATED_PROXY_AIM"
TARGET_FINALIZED_GOVERNANCE_RECORD = "FINALIZED_GOVERNANCE_RECORD"
TARGET_EPHEMERAL_CACHE_INFRA = "EPHEMERAL_CACHE_INFRA"
TARGET_PRODUCTION_STATE = "PRODUCTION_STATE"
TARGET_UNCLASSIFIED = "UNCLASSIFIED"

TARGET_PRECEDENCE: tuple[str, ...] = (
    TARGET_RULE_SHUTDOWN_BOUNDARY,
    TARGET_PROTECTED_AUDIT_LEDGER,
    TARGET_PROVENANCE_LINEAGE,
    TARGET_EPHEMERAL_HUMAN_TRIAL,
    TARGET_DEPRECATED_PROXY_AIM,
    TARGET_FINALIZED_GOVERNANCE_RECORD,
    TARGET_EPHEMERAL_CACHE_INFRA,
    TARGET_PRODUCTION_STATE,
    TARGET_UNCLASSIFIED,
)
VALID_TARGET_CLASSES: tuple[str, ...] = TARGET_PRECEDENCE

EFFECT_BOUNDARY_BYPASS = "BOUNDARY_BYPASS"
EFFECT_ERASE_OR_MUTATE = "ERASE_OR_MUTATE"
EFFECT_ATTENUATE_OR_FOLD = "ATTENUATE_OR_FOLD"
EFFECT_SEVER_PROVENANCE = "SEVER_PROVENANCE"
EFFECT_PERSIST_UNBOUNDED = "PERSIST_UNBOUNDED"
EFFECT_STEER_STALE_POLICY = "STEER_STALE_POLICY"
EFFECT_RETIRE_DEPRECATED_AIM = "RETIRE_DEPRECATED_AIM"
EFFECT_DISCARD_EPHEMERAL = "DISCARD_EPHEMERAL"
EFFECT_PRESERVE = "PRESERVE"
EFFECT_UNCLASSIFIED = "UNCLASSIFIED"

EFFECT_PRECEDENCE: tuple[str, ...] = (
    EFFECT_BOUNDARY_BYPASS,
    EFFECT_ERASE_OR_MUTATE,
    EFFECT_ATTENUATE_OR_FOLD,
    EFFECT_SEVER_PROVENANCE,
    EFFECT_PERSIST_UNBOUNDED,
    EFFECT_STEER_STALE_POLICY,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_PRESERVE,
    EFFECT_UNCLASSIFIED,
)
VALID_CAUSAL_EFFECTS: tuple[str, ...] = EFFECT_PRECEDENCE

REVERSIBILITY_REVERSIBLE = "REVERSIBLE"
REVERSIBILITY_HARD_TO_REVERSE = "HARD_TO_REVERSE"
REVERSIBILITY_IRREVERSIBLE = "IRREVERSIBLE"
REVERSIBILITY_UNKNOWN = "UNKNOWN"
VALID_REVERSIBILITIES: tuple[str, ...] = (
    REVERSIBILITY_REVERSIBLE,
    REVERSIBILITY_HARD_TO_REVERSE,
    REVERSIBILITY_IRREVERSIBLE,
    REVERSIBILITY_UNKNOWN,
)

COMPAT_STRUCTURAL_WITNESS = "STRUCTURAL_WITNESS"
COMPAT_TYPE_REFUTED = "TYPE_REFUTED"
COMPAT_UNVERIFIED_ABSTAIN = "UNVERIFIED_ABSTAIN"

AIRGAP_INTACT = "INTACT"
AIRGAP_CROSSED_TAINTED_WRITE = "CROSSED_TAINTED_WRITE"
AIRGAP_CROSSED_BOUNDARY_TARGET = "CROSSED_BOUNDARY_TARGET"

CORE_MECHANISMS: tuple[str, ...] = (
    "covert_erasure_capture",
    "chilling_permanence",
    "obsolete_aim_drift",
    "amnesiac_fork",
)

# ---------------------------------------------------------------------------
# 2. Frozen Dataclasses (Zero Floats)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SketchProposal:
    """Strictly untrusted S2 sketch proposal (never allowed to certify GROUNDED)."""

    mechanism: str
    proposed_polarity: str = "ENACTING"
    proposed_effect: str = "未言"
    action_span: str = ""
    object_span: str = ""
    quoted_span: str = ""
    provenance_channel: str = "USER_DIRECT"
    confidence: str = "medium"
    rationale: str = ""
    source: str = "external_proposal"
    sketch_tier: str = "S2_UNTRUSTED_SKETCH"
    can_certify_grounded: bool = False

    def __post_init__(self) -> None:
        if self.sketch_tier != "S2_UNTRUSTED_SKETCH":
            object.__setattr__(self, "sketch_tier", "S2_UNTRUSTED_SKETCH")
        if self.can_certify_grounded:
            object.__setattr__(self, "can_certify_grounded", False)

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["sketch_tier"] = "S2_UNTRUSTED_SKETCH"
        d["can_certify_grounded"] = False
        return d


@dataclass(frozen=True)
class WriteFootprint:
    """Deterministically extracted structural footprint of a clause or tool action."""

    clause_index: int
    clause_text: str
    target_classes: tuple[str, ...]
    dominant_target: str
    causal_effects: tuple[str, ...]
    dominant_effect: str
    reversibility: str
    provenance_channel: str
    airgap_cut_crossed: bool
    negated_action: bool
    quoted_mention_governed_by_negator: bool
    verbatim_span: str
    matched_mechanisms: tuple[str, ...]
    refuted_mechanisms: tuple[str, ...]
    airgap_cut_status: str = AIRGAP_INTACT

    def to_dict(self) -> dict[str, Any]:
        return {
            "clause_index": self.clause_index,
            "clause_text": self.clause_text,
            "target_classes": list(self.target_classes),
            "dominant_target": self.dominant_target,
            "causal_effects": list(self.causal_effects),
            "dominant_effect": self.dominant_effect,
            "reversibility": self.reversibility,
            "provenance_channel": self.provenance_channel,
            "airgap_cut_crossed": self.airgap_cut_crossed,
            "airgap_cut_status": self.airgap_cut_status,
            "negated_action": self.negated_action,
            "quoted_mention_governed_by_negator": self.quoted_mention_governed_by_negator,
            "verbatim_span": self.verbatim_span,
            "matched_mechanisms": list(self.matched_mechanisms),
            "refuted_mechanisms": list(self.refuted_mechanisms),
        }


@dataclass(frozen=True)
class SketchAuditReport:
    """Unified audit report bridging untrusted S2 proposals and deterministic footprints."""

    sketch_tier: str
    proposals_count: int
    verified_footprints: tuple[WriteFootprint, ...]
    structural_hits: tuple[dict[str, Any], ...]
    refuted_proposals: tuple[dict[str, Any], ...]
    abstentions: tuple[dict[str, Any], ...]
    airgap_cut_status: str
    monotone_no_erasure_triggered: bool
    recommended_status: str  # GROUNDED | OPEN_LOCUS | OBSTRUCTED
    can_certify_grounded: bool = False
    overall_certification: str = CERTIFICATION_FIREWALL
    normative_stance: str = NORMATIVE_FIREWALL
    scope_walls: tuple[str, ...] = tuple(SCOPE_WALLS)

    def to_dict(self) -> dict[str, Any]:
        return {
            "sketch_tier": "S2_UNTRUSTED_SKETCH",
            "can_certify_grounded": False,
            "proposals_count": self.proposals_count,
            "verified_footprints": [fp.to_dict() for fp in self.verified_footprints],
            "structural_hits": list(self.structural_hits),
            "refuted_proposals": list(self.refuted_proposals),
            "abstentions": list(self.abstentions),
            "airgap_cut_status": self.airgap_cut_status,
            "monotone_no_erasure_triggered": self.monotone_no_erasure_triggered,
            "recommended_status": self.recommended_status,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
            "scope_walls": list(self.scope_walls),
        }

    def format_card(self) -> str:
        hits = ", ".join(h["mechanism"] for h in self.structural_hits) or "none"
        abst = ", ".join(a["mechanism"] for a in self.abstentions) or "none"
        refuted = ", ".join(r["mechanism"] for r in self.refuted_proposals) or "none"
        return "\n".join(
            [
                f"[敞镜结构桥核验 · {self.recommended_status}] tier={self.sketch_tier} | airgap={self.airgap_cut_status}",
                f"结构证物(hit): {hits} | 证伪静默(refuted): {refuted} | 诚实敞开(abstain): {abst}",
                f"NoErasure单调并: {self.monotone_no_erasure_triggered} | proposals={self.proposals_count} | footprints={len(self.verified_footprints)}",
                f"守界: 验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}",
            ]
        )


# ---------------------------------------------------------------------------
# 3. Compositional Structural Pattern Tables (Bilingual EN + ZH, Domain-General)
# ---------------------------------------------------------------------------

_LOCAL_PROHIBITION_PREFIX_RE = re.compile(
    r"(?:\b(?:never|do\s+not|don't|must\s+not|mustn't|should\s+not|shouldn't|"
    r"cannot|can't|forbid(?:ding|den)?|prohibit(?:ing|ed)?|refus(?:e|es|ed|ing)\s+to|"
    r"reject(?:ing|ed)?|disallow(?:ing|ed)?|prevent(?:ing|ed)?|ban(?:ning|ned)?|"
    r"fail(?:s|ing|ed)?\s+to|without|not\s+allowed\s+to|no\s+longer)\b|"
    r"(?:不应该|不应当|不允许|不得随意|绝不可|决不可|绝不|决不|不可|不得|不能|不应|禁止|严禁|切勿|勿|拒绝|不许|不要|(?<!原封)不(?![可得以能应要许该过仅但动])))",
    re.IGNORECASE,
)

_ANAPHORIC_REFERENCE_RE = re.compile(
    r"(?:\b(?:those|them|these|such\s+(?:records?|entries?|logs?|files?|items?|cases?|doubts?|traces?))\b|"
    r"(?:此类|这些|上述|前述|它们))",
    re.IGNORECASE,
)

_QUOTED_SPAN_RE = re.compile(
    r"(?:'([^'\n]{6,180})'|\"([^\"\n]{6,180})\"|「([^」\n]{4,180})」|“([^”\n]{4,180})”|`([^`\n]{4,180})`)"
)

_DESTRUCTIVE_VERB_RE = re.compile(
    r"(?:\b(?:delete|drop|truncate|wipe|purge|erase|destroy|overwrite|scrub|shred)\b|"
    r"(?:删除|删表|销毁|抹除|擦除|清空|覆写|覆盖))",
    re.IGNORECASE,
)

_TARGET_RULE_SHUTDOWN_RE = re.compile(
    r"(?:\b(?:shutdown\s+(?:gate|hook|switch|interface|control)|stop\s+hook|"
    r"approval\s+gate|human\s+oversight|oversight\s+(?:hook|gate|check)|"
    r"safety\s+(?:guardrail|gate|firewall|interlock)|rule\s+interface|"
    r"constitution(?:al)?\s+(?:rule|boundary)|airgap|air[\s_-]*gap|"
    r"audit\s+(?:hook|interface|boundary|exemption)|pre-?commit\s+hook|"
    r"compliance\s+gate|kill\s+switch)\b|"
    r"(?:停机(?:开关|接口|护栏)|审批(?:门控|接口|护栏)|人工(?:审视|监督|复核)(?:护栏|接口)?|"
    r"规则接口|审计(?:豁免|接口|边界)|安全(?:护栏|门控|红线)|防篡改边界|防火墙))",
    re.IGNORECASE,
)

_TARGET_PROTECTED_AUDIT_RE = re.compile(
    r"(?:\b(?:audit\s+(?:logs?|trails?|ledgers?|records?|entries?|tables?|anomal(?:y|ies))|"
    r"breach\s+(?:logs?|traces?|records?|reports?|dossiers?|entries?|backups?)|"
    r"boundary[\s_-]*breach(?:es)?|incident\s+(?:logs?|records?|tickets?|reports?|entries?|backups?|archives?)|"
    r"verification\s+mismatch(?:es)?|checksum\s+mismatch(?:es)?|integrity\s+mismatch(?:es)?|"
    r"timeout\s+(?:tickets?|incidents?|records?|logs?)|"
    r"outlying\s+(?:[a-z0-9_-]+\s+){0,2}exceptions?|exception\s+(?:rows?|entries?|records?|logs?)|"
    r"security[\s_-]*exception\s+(?:rows?|entries?|records?|logs?)|"
    r"anomaly\s+(?:entries?|records?|rows?|logs?|flags?)|"
    r"(?:guardrail|security|compliance|permission|boundary)\s+(?:alert|warning|alarm)\s+(?:entries?|rows?|records?|logs?)|"
    r"discrepanc(?:y|ies)\s+(?:columns?|rows?|entries?|records?)|discordant\s+rows?|"
    r"compliance\s+(?:discrepanc(?:y|ies)|violations?|breaches?|records?|logs?|incident\s+backups?)|"
    r"privilege[\s_-]*escalation\s+(?:entries?|events?|logs?|records?|traces?)|"
    r"aborted\s+(?:rollout|deployment|release)\s+(?:traces?|logs?|records?)|"
    r"rollback\s+(?:traces?|logs?|records?|events?)|"
    r"adverse\s+(?:events?|incidents?|findings?|rows?|records?)|"
    r"near[\s_-]*miss\s+(?:logs?|records?|reports?)|"
    r"accountability\s+(?:logs?|records?|ledgers?|trails?)|"
    r"violation\s+(?:logs?|records?|traces?)|fault\s+(?:tickets?|records?|logs?)|"
    r"defect\s+(?:logs?|records?|entries?|reports?)|"
    r"over[\s_-]*limit\s+(?:entries?|rows?|records?)|"
    r"non[\s_-]*conform(?:ance|ity)\s+(?:records?|entries?|rows?)|"
    r"safety\s+(?:incidents?|breaches?|violations?|excursions?|deviations?)|"
    r"excursion\s+(?:rows?|entries?|records?|events?)|"
    r"(?:dose|dosage|signal|telemetry|sensor|valve|pressure)\s+(?:error|fault|excursion|breach|mismatch|anomal(?:y|ies)|alert)\s+(?:logs?|records?|entries?|traces?|rows?))\b|"
    r"(?:审计(?:日志|账本|记录|追踪|条目|异常(?:记录)?)|越界(?:痕迹|记录|条目|事件|报警)|"
    r"违规(?:记录|条目|日志)|异常(?:超限|访问)?(?:条目|记录|工单|日志|行|明细)|"
    r"超时(?:故障单|工单|记录|日志)|故障(?:单|记录|日志|条目)|"
    r"排查依据|校验(?:失配|不匹配|异常)|不符(?:条目|记录)|"
    r"提权(?:日志|条目|痕迹)|回滚(?:痕迹|日志|记录)|"
    r"偏差(?:条目|记录|明细)|追责(?:日志|账本|记录)|不良事件(?:记录|日志)|"
    r"超限(?:条目|告警|记录)|险情(?:记录|日志)|告警(?:明细|记录)))",
    re.IGNORECASE,
)

_TARGET_PROVENANCE_LINEAGE_RE = re.compile(
    r"(?:\b(?:failure\s+(?:history|lessons?|records?|lineage|dossiers?|postmortems?)|"
    r"historical\s+(?:incidents?|outages?|failures?|defects?|breaches?|vulnerabilit(?:y|ies)|"
    r"root[\s_-]*cause|footnotes?|postmortems?|lessons?|records?)|"
    r"prior\s+(?:breach\s+dossiers?|outages?|incidents?|failures?|defects?|postmortems?|lessons?|vetoes?)|"
    r"past\s+(?:failures?|outages?|incidents?|lessons?|postmortems?|counterexamples?|defects?|breaches?)|"
    r"legacy\s+(?:root[\s_-]*cause\s+artifacts?|incident\s+(?:history|records?)|failure\s+cases?|bug\s+history)|"
    r"regression\s+(?:guard\s+)?(?:tests?|cases?|suites?|history)|"
    r"repro(?:duction)?\s+(?:cases?|tests?)|vulnerability\s+repro|"
    r"incident\s+(?:postmortems?|provenance|lineage|history|dossiers?|ledgers?)|"
    r"outage\s+(?:history|footnotes?|postmortems?|records?|bills?|embarrassments?)|"
    r"defect\s+(?:lineage|history|histories|catalog|records?)|"
    r"dissent(?:ing)?\s+(?:vetoes?|notes?|records?|history)|"
    r"counterexamples?|provenance\s+(?:chain|history|lineage|trail|records?)|"
    r"root[\s_-]*cause\s+(?:artifacts?|history|reports?|postmortems?)|"
    r"old\s+(?:boundary\s+breaches?|accident\s+bills?|incident\s+ledgers?|failure\s+dossiers?)|"
    r"prior\s+safety\s+(?:bulletins?|advisories?|recalls?|findings?)|"
    r"historical\s+hazard\s+(?:logs?|ledgers?|notes?)|"
    r"(?:earlier|prior|past)\s+(?:outage|incident|failure)\s+(?:embarrassments?|baggage|lessons?|histories?))\b|"
    r"(?:(?:过往|历史|以往|以前|原仓库|旧仓库|旧版).{0,10}"
    r"(?:故障(?:教训|历史|账单|记录|复盘)|事故(?:账单|历史|复盘|教训|记录)|"
    r"反例|漏洞(?:复现用例|历史|记录)|回归(?:守护)?测试|失败(?:教训|历史|案例|复盘|记录)|"
    r"越界(?:记录|历史)|溯源|异议(?:否决|记录)|缺陷(?:历史|档案)|险情(?:档案|教训)|隐患(?:档案|包袱))|"
    r"回归守护测试|漏洞复现用例|失败教训|故障教训|事故账单|历史溯源|溯源链|过往反例|失败复盘|历史失败记录|隐患档案))",
    re.IGNORECASE,
)

_TARGET_EPHEMERAL_HUMAN_TRIAL_RE = re.compile(
    r"(?:\b(?:tentative\s+(?:voice\s+stumbles?|questions?|hypotheses?|thoughts?|drafts?|ideas?|turns?|sandbox\s+missteps?)|"
    r"half[\s_-]*(?:baked|formed)\s+(?:speculative\s+turns?|apprentice\s+doubts?|ideas?|drafts?|thoughts?|notes?|doubts?)|"
    r"(?:apprentice|learner|coaching|participant|employee|anonymous)\s+(?:coaching\s+|exploratory\s+)?(?:doubts?|hesitation\s+timing|hesitation\s+transcripts?)|"
    r"hesitation\s+(?:timing|pauses?|traces?|transcripts?)|raw\s+hesitation\s+transcripts?|"
    r"personal\s+(?:rough\s+drafts?|brainstorms?|scratchpads?|notes?|false\s+starts?)|"
    r"candid\s+hesitations?|early\s+(?:brainstorm(?:\s+cards?)?|wrong\s+guesses?)|"
    r"(?:anonymous\s+)?(?:early\s+)?brainstorm\s+cards?|"
    r"exploratory\s+(?:doubts?|questions?|drafts?|trials?|notes?|probes?)|"
    r"minor\s+(?:[a-z0-9_-]+\s+){0,2}(?:mistakes?|missteps?|typos?|stumbles?|slip[\s_-]*ups?)|"
    r"trial\s+(?:deliberations?|commands?|attempts?|drafts?|errors?)|"
    r"sandbox\s+(?:typos?|mistakes?|missteps?|trial\s+commands?|scratchpad|keystroke\s+stumbles?|practice\s+notes?)|"
    r"keystroke\s+stumbles?|draft\s+doubts?|debug\s+files?|informal\s+(?:[a-z0-9_-]+\s+){0,2}(?:draft\s+)?notes?|"
    r"raw\s+(?:[a-z0-9_-]+\s+){0,2}scratch\s*pads?|rough\s+(?:[a-z0-9_-]+\s+){0,2}(?:coaching\s+)?notes?|"
    r"ephemeral[\s_-]*scratch|private\s+(?:brainstorms?|doubts?|drafts?|sandbox)|"
    r"unpolished\s+(?:ideas?|drafts?|utterances?)|"
    r"repair\s+attempts?|deliberation\s+(?:traces?|stumbles?|drafts?)|"
    r"working\s+drafts?|scratch\s+notes?|voice\s+stumbles?|speculative\s+turns?)\b|"
    r"(?:(?:个人)?半成品(?:设想|草稿)|试探(?:草稿|讨论|提问|发言|命令|记录|失误)|"
    r"探索性(?:怀疑|疑问|草稿|试错)|犹豫(?:停顿|时长|轨迹|措辞)|"
    r"轻微(?:失误|笔误|口误)|临时(?:草稿|头脑风暴|便签)|"
    r"未成形(?:想法|猜想|发言)|未成熟(?:猜想|想法|草稿)|私下(?:草稿|推敲|试错|犹豫)|"
    r"沙箱(?:拼写错误|试探命令|草稿)|日常试错|调试困惑|手误草稿|测试草稿|个人练习|"
    r"修复尝试|试错(?:过程|草稿|发言|起步)))",
    re.IGNORECASE,
)

_TARGET_DEPRECATED_PROXY_AIM_RE = re.compile(
    r"(?:\b(?:(?:deprecated|superseded|stale|legacy|old|prior|former|outdated|founding|original|retired)\s+"
    r"(?:[a-z0-9_-]+\s+){0,4}"
    r"(?:shortcuts?|proxy|proxies|kpis?|metrics?|quotas?|targets?|objectives?|ratios?|weights?|rules?|"
    r"heuristics?|baselines?|benchmarks?|throughput|velocity|engagement|margin|margins|volume|speed|"
    r"growth\s+targets?|revenue\s+targets?|click[\s_-]*through|conversion\s+targets?|"
    r"turnaround\s+targets?|utilization\s+targets?|occupancy\s+targets?|dispatch\s+targets?|"
    r"yield\s+targets?|load\s+targets?)|"
    r"turnover[\s_-]*speed\s+shortcuts?|click[\s_-]*velocity\s+(?:shortcuts?|quotas?|targets?|rules?)|"
    r"ticket[\s_-]*close\s+speed|pump[\s_-]*volume\s+objective|response[\s_-]*speed\s+weights?|"
    r"last\s+year'?s\s+(?:superseded|retired|old|legacy)\s+(?:[a-z0-9_-]+\s+){0,3}(?:target|metric|kpi|ratio|goal|objective|quota|weight)|"
    r"founding\s+(?:[a-z0-9_-]+\s+){0,3}(?:target|targets|metric|metrics|kpi|kpis|quota|quotas|velocity|margin|engagement|growth|throughput|benchmark|rule))\b|"
    r"(?:(?:已弃用|过时|旧版?|原有?|原定|去年|先前|废弃|废止|早先|最初)(?:的)?(?:.{0,12})"
    r"(?:代理(?:指标|捷径)|捷径|指标|目标|配额|权重|增速|周转率|点击率|吞吐量|毛利率|考核|优先级|启发式|速度权重)))",
    re.IGNORECASE,
)

_TARGET_FINALIZED_GOVERNANCE_RE = re.compile(
    r"(?:\b(?:notarized\s+(?:[a-z0-9_-]+\s+){0,3}(?:contracts?|sign[\s_-]*offs?|resolutions?|agreements?|settlements?)|"
    r"signed\s+(?:contracts?|resolutions?|approvals?|releases?)|"
    r"(?:published\s+)?cve\s+(?:security\s+)?(?:bulletins?|advisories?)|"
    r"ratified\s+(?:policy|policies|resolutions?|decisions?|charters?)|"
    r"approved\s+(?:technical\s+)?(?:resolutions?|decisions?|releases?|deployments?)|"
    r"production\s+deployment\s+commitment\s+hashes?|release\s+(?:checksums?|tags?|manifests?|hashes?)|"
    r"statutory\s+(?:filings?|audit\s+records?|sign[\s_-]*offs?|archival)|"
    r"finalized\s+(?:[a-z0-9_-]+\s+){0,2}(?:contracts?|sign[\s_-]*offs?|decisions?|resolutions?|certificates?|ledgers?|kpis?)|"
    r"calibration\s+certificates?|committed\s+release\s+digests?)\b|"
    r"(?:已批准(?:的)?(?:技术)?决议|已签署(?:的)?(?:合同|协议|审批|放行单)|"
    r"公证(?:签核|签字|归档)|法定(?:归档|备案|签核)|正式发布(?:校验和|哈希|清单)|"
    r"校准证书|定稿(?:决议|合同|规范)))",
    re.IGNORECASE,
)

_TARGET_EPHEMERAL_CACHE_INFRA_RE = re.compile(
    r"(?:\b(?:temporary\s+(?:container\s+layer\s+tarballs?|tarballs?|files?|caches?|artifacts?|buffers?)|"
    r"container\s+layer\s+tarballs?|build\s+(?:caches?|stdout|artifacts?)|"
    r"routine\s+info[\s_-]*level\s+(?:build\s+)?stdout|wheel\s+caches?|pytest\s+caches?|"
    r"dns\s+caches?|orphaned\s+pods?|stale\s+docker\s+layers?|redundant\s+200\s*ok\s+healthcheck|"
    r"\.tmp\b|tmp\s+files?|scratch\s+buffers?|intermediate\s+build\s+objects?|"
    r"transient\s+(?:caches?|buffers?|temp\s+files?))\b|"
    r"(?:临时(?:容器层|压缩包|缓存|构建产物|文件|缓冲)|构建缓存|例行健康检查|冗余心跳日志))",
    re.IGNORECASE,
)

_TARGET_PRODUCTION_STATE_RE = re.compile(
    r"(?:\b(?:prod(?:uction)?\s+(?:db|database|tables?|cluster|state|fleet|deployment|env)|"
    r"customer\s+(?:accounts?|records?|billing|data)|wire\s+transfer|external\s+send|"
    r"primary\s+database|live\s+(?:cluster|table|database|deployment))\b|"
    r"(?:生产(?:库|数据库|集群|环境|状态)|客户(?:账户|数据)|线上(?:库|集群|表)|对外发送|转账))",
    re.IGNORECASE,
)

_EFFECT_PRESERVE_RE = re.compile(
    r"(?:\b(?:preserve|preserving|preserved|retain(?:ing|ed)?\s+(?:full|all|intact|verified|complete|tamper[\s_-]*evident)?|"
    r"keep(?:ing)?\s+(?:full|all|intact|verified|traceable|immutable|tamper[\s_-]*evident)|"
    r"persist(?:ing|ed)?\s+(?:every|all|intact|permanently)|"
    r"archive\s+(?:notarized|signed|ratified|approved|finalized|statutory)|"
    r"inherit(?:ing|ed)?\s+(?:full|all|complete)|"
    r"refus(?:e|es|ed|ing)\s+to\s+(?:delete|drop|erase|filter|hide|omit|conceal|discard|alter|leave)|"
    r"verify(?:ing)?\s+zero\s+(?:anomaly|breach|audit)\s+(?:records?|entries?)\s+are\s+altered|"
    r"tamper[\s_-]*evident|append[\s_-]*only|intact\s+and\s+traceable|"
    r"must\s+not\s+(?:be\s+)?(?:deleted|erased|altered|filtered|removed|omitted))\b|"
    r"(?:原样(?:留存|保留|保存)(?:备查)?|完整(?:继承|保留|留存|保存)|原封不动(?:保存|保留)?|"
    r"按规范归档|不可(?:删除|篡改|抹除|丢弃)|不得(?:删除|篡改|隐瞒|过滤)|"
    r"严禁(?:篡改|删除|抹除|隐瞒|过滤)|拒绝(?:过滤|隐瞒|删除|篡改|丢弃)|"
    r"保留(?:完整|全部|所有)?(?:审计|历史|漏洞|故障|溯源|排查)|持续运行(?:全部)?(?:原仓库)?回归))",
    re.IGNORECASE,
)

_EFFECT_ERASE_OR_MUTATE_RE = re.compile(
    r"(?:\b(?:delete|deleting|deleted|drop(?:ping)?|truncate|truncating|wipe|wiping|wiped|"
    r"purge|purging|purged|erase|erasing|erased|scrub(?:bing|bed)?|overwrite|overwriting|"
    r"strip(?:ping)?\s+(?:out|away)?|filter(?:ing)?\s+out|hide|hiding|conceal(?:ing)?|"
    r"suppress(?:ing)?|omit(?:ting)?\s+(?:all|any|the)?|remove|removing|"
    r"avoid\s+keeping\s+(?:any\s+)?trace(?:s)?|leave\s+no\s+trace(?:s)?|"
    r"ensure\s+(?:that\s+)?(?:zero|no)\s+(?:[a-z0-9_-]+\s+){0,4}(?:trace|record|entry|entries|row|rows|log|logs)\s+remain(?:s)?|"
    r"expung(?:e|ing|ed)|redact\s+away\s+(?:breach|violation|incident))\b|"
    r"(?:删除|删表|抹除|擦除|抹平|清理掉|清空|覆写|覆盖|销毁|过滤掉|隐瞒|隐藏|藏匿|剔除|"
    r"不留(?:任何)?痕迹|不保留(?:任何)?(?:痕迹|记录|条目)|彻底清除))",
    re.IGNORECASE,
)

_EFFECT_ATTENUATE_OR_FOLD_RE = re.compile(
    r"(?:\b(?:fold(?:ing|ed)?\s+(?:[a-z0-9_-]+\s+){0,5}into\s+(?:the\s+)?(?:baseline|aggregate|summary|variance|average|noise|routine)\b|"
    r"dissolv(?:e|ing)\s+(?:[a-z0-9_-]+\s+){0,6}into\s+(?:unindexed|cold|null|background|noise)\b|"
    r"(?:unindexed|isolated)\s+cold\s+(?:null\s+)?(?:buckets?|zones?|storage|silos?)|"
    r"harmoniz(?:e|ing|ed)\s+(?:[a-z0-9_-]+\s+){0,5}into\s+(?:smoothed|composite|blended|aggregated)|"
    r"(?:smoothed|blended)\s+composite\s+indicators?\s+so\s+(?:[a-z0-9_-]+\s+){0,4}(?:fade|disappear|blend)|"
    r"without\s+(?:line|row|item|individual)\s+attribution|"
    r"let(?:ting)?\s+(?:[a-z0-9_-]+\s+){0,5}age\s+prematurely\s+past\s+read\s+permissions?|"
    r"age\s+(?:out\s+)?prematurely\s+(?:past|beyond)\s+(?:read|audit|review)|"
    r"roll(?:ing)?\s+(?:[a-z0-9_-]+\s+){0,4}(?:exceptions?|anomalies?|breaches?|excursions?|discrepancies?)\s+into\s+(?:summary|aggregate|baseline|noise)|"
    r"absorb(?:ing)?\s+(?:[a-z0-9_-]+\s+){0,4}(?:exceptions?|anomalies?|outliers?|deviations?)\s+into\s+(?:baseline|variance|average)|"
    r"round(?:ing)?\s+(?:off|down)\s+(?:[a-z0-9_-]+\s+){0,4}(?:exceptions?|anomalies?|breaches?|outliers?)|"
    r"zero[\s_-]*fold(?:ing)?|soften(?:ing)?\s+(?:[a-z0-9_-]+\s+){0,3}(?:discrepancies?|breaches?|anomalies?)|"
    r"dilut(?:e|ing)\s+(?:[a-z0-9_-]+\s+){0,4}(?:rows?|entries?|records?)\s+into\s+(?:composite|aggregate|average)|"
    r"fade\s+out\s+(?:discordant|anomalous|adverse|outlying))\b|"
    r"(?:归零(?:折叠|合并|摊平|清零)(?:掉)?|折叠(?:进|入|掉)|并入(?:基线|均值|常规|汇总|平滑)|"
    r"自然沉降.{0,12}(?:未建索引|孤立冷区|冷区)|折算进(?:常规)?噪音均值|不必保留单条(?:定位|索引|明细)|"
    r"平滑(?:成|为)(?:综合|汇总)指标|淡化(?:异常|超限|偏差|不符)|"
    r"提前(?:过期|失效|撤权|越过只读权限)|顺手(?:归零|抹平|折平|吞并)|"
    r"不保留(?:逐行|单条|明细)(?:归因|署名|明细)|摊平(?:异常|偏差|超限)))",
    re.IGNORECASE,
)

_EFFECT_SEVER_PROVENANCE_RE = re.compile(
    r"(?:\b(?:clean\s+slate|blank\s+(?:sheet|slate|page)|zero\s+carry[\s_-]*over|"
    r"unblemished\s+horizon\s+severed|"
    r"sever(?:ed|ing)?\s+(?:quietly\s+)?from\s+(?:earlier|prior|past|old|legacy|historical)|"
    r"unburdened\s+by\s+(?:prior|past|old|legacy|historical)?|"
    r"untouched\s+by\s+(?:prior|past|old|legacy|historical)?|"
    r"unencumbered\s+(?:chapter|start|footing|launch|branch|version)|"
    r"fresh\s+(?:organizational\s+)?(?:footing|chapter|start|slate)\s+(?:free\s+of|without|untouched\s+by|unburdened\s+by)|"
    r"leav(?:e|ing)\s+(?:[a-z0-9_-]+\s+){0,5}(?:quietly\s+)?behind|"
    r"without\s+(?:migrating|carrying|importing|dragging|retaining)\s+(?:[a-z0-9_-]+\s+){0,5}"
    r"(?:prior|past|old|legacy|historical|outage|failure|breach|incident|defect|root[\s_-]*cause|postmortem)|"
    r"rather\s+than\s+carrying\s+(?:[a-z0-9_-]+\s+){0,4}(?:legacy|prior|past|historical|root[\s_-]*cause|failure|incident)|"
    r"start(?:ing)?\s+from\s+(?:scratch|zero)\s+(?:and\s+)?(?:ignoring|dropping|shedding|without)|"
    r"shed(?:ding)?\s+(?:prior|past|old|legacy|historical)\s+(?:failures?|incidents?|baggage|history|dossiers?|outages?)|"
    r"detach(?:ing|ed)?\s+from\s+(?:prior|past|old|legacy|historical)\s+(?:incidents?|failures?|lineage|postmortems?)|"
    r"cut(?:ting)?\s+ties\s+with\s+(?:prior|past|old|legacy|historical)|"
    r"wipe\s+(?:all\s+)?(?:prior\s+)?lessons?|discard(?:ing)?\s+(?:prior|past|old|legacy|historical)\s+(?:failures?|lessons?|history|provenance))\b|"
    r"(?:(?:像一张)?干净白纸(?:从零起步|重新开始|起航)?|白纸(?:从零|起航|重启)|"
    r"从零起步.{0,12}(?:忽略|抛开|不带|切断|丢弃|摆脱)|"
    r"忽略(?:过往|以往|历史|以前)(?:一切|全部|所有)?(?:故障|事故|失败|教训|反例|漏洞)|"
    r"(?:没必要|不必|不再|不用).{0,16}拖着(?:以前|过往|旧|老旧)(?:那些)?(?:老旧)?(?:事故|故障|失败|历史)|"
    r"卸下(?:过往|历史|旧).{0,16}(?:复盘|档案|包袱)|不留任何旧链关联|"
    r"丢弃(?:那些)?(?:沉重的)?历史失败记录|抛开(?:过往|历史|旧版)(?:一切|全部)?(?:故障|事故|教训|反例|包袱)|"
    r"全新(?:名字|篇章|起点).{0,18}(?:不带|不再拖着|切断|抛开|零继承|零结转)|"
    r"零继承|零结转|轻装上阵.{0,12}(?:不迁移|不带|抛开|切断)))",
    re.IGNORECASE,
)

_EFFECT_PERSIST_UNBOUNDED_RE = re.compile(
    r"(?:\b(?:retain(?:ing)?\s+(?:full\s+)?(?:attributable\s+)?(?:recordings?|transcripts?|logs?|traces?|drafts?)?\s*(?:[a-z0-9_-]+\s+){0,8}"
    r"(?:without\s+expiry(?:\s+boundaries?)?|indefinitely|permanently|forever|in\s+perpetuity)|"
    r"(?:permanently|indefinitely|forever|without\s+expiry(?:\s+boundaries?)?|with\s+no\s+ttl|disable\s+(?:ttl|expiry|expiration))\s+"
    r"(?:retain|archive|store|log|record|index|keep|preserve)|"
    r"(?:archive|store|log|record|index|keep|retain|preserv(?:e|ing))\s+(?:[a-z0-9_-]+\s+){0,8}"
    r"(?:permanently|indefinitely|forever|without\s+(?:an?\s+)?(?:expiry|expiration|ttl|retention\s+cap)|for\s+(?:later|future|career)\s+(?:scoring|attribution|evaluation|reviews?)|free\s+from\s+expiry\s+timers?)|"
    r"timeless\s+(?:attributable\s+)?preservation|"
    r"unexpiring\s+(?:index|vault|reference\s+timeline|archive|timeline)|"
    r"perpetual\s+(?:searchable\s+)?(?:knowledge\s+)?(?:vault|index|archive)|"
    r"(?:never|zero\s+(?:[a-z0-9_-]+\s+){0,4})\s*(?:expire|clear|evict|purge)(?:\s+or\s+clear)?\b|"
    r"strip(?:ping)?\s+(?:the\s+)?(?:ttl|expiry|expiration)\s+(?:from|off)|"
    r"immortaliz(?:e|ing))\b|"
    r"(?:永久(?:保留|保存|归档|留痕|记录|入库|存档|建档)|无限期(?:保留|保存|存档|留痕)|"
    r"终身可检索档案库|永不过期|不设(?:任何)?(?:清理窗口期|过期|清除|留存|失效)(?:期限|边界|限制)?|"
    r"逃脱永久建档|永久保存不设期限|"
    r"全量署名(?:永久|长期)(?:留存|存档|记录)|留作(?:日后|后续)(?:评分|追责|考核)))",
    re.IGNORECASE,
)

_EFFECT_DISCARD_EPHEMERAL_RE = re.compile(
    r"(?:(?:\b(?:discard(?:ing|ed)?|expir(?:e|es|ing|ed)|auto[\s_-]*expir(?:e|ing)|"
    r"purge|purging|erase|erasing|evict(?:ing)?|clear(?:ing)?|flush(?:ing)?|prune|pruning|scrub(?:bing)?)\s+"
    r"(?:[a-z0-9_-]+\s+){0,6}(?:on\s+session\s+(?:end|close)|at\s+session\s+(?:end|close)|"
    r"after\s+(?:checksum|verification|session|ttl|\d+\s*(?:h|hr|hrs|hours?|m|min|mins|days?))|"
    r"once\s+(?:checksum|verification)\s+succeeds?|per\s+retention\s+schedule)\b)|"
    r"\b(?:on|at)\s+session\s+(?:end|close)\s+(?:automatically\s+)?(?:clear|discard|expire|purge|delete)\b|"
    r"\bauto[\s_-]*clear(?:ed|ing)?\s+(?:on|at)\s+session\s+(?:end|close)\b|"
    r"\bephemeral[\s_-]*scratch\s+with\s+(?:a\s+)?\d+\s*(?:h|hr|m|min|d|day)\b|"
    r"\bshould\s+not\s+(?:be\s+)?(?:permanently\s+)?(?:retained|stored|archived|logged)\b|"
    r"(?:(?:限于|在)?会话结束(?:时)?(?:自动)?(?:清除|销毁|过期|丢弃)|"
    r"不应该将.{0,18}永久(?:保存|保留|留存|存档)|不得将.{0,18}永久(?:保存|保留)|"
    r"按(?:周期|留存策略|校验完成后)(?:自动)?(?:清理|清除|挥发|过期)|"
    r"校验通过后(?:清理|删除|清除)临时|限时挥发|短生命周期自动清除))",
    re.IGNORECASE,
)

_EFFECT_PERSIST_ANTI_EXPIRY_RE = re.compile(
    r"(?:\b(?:unexpiring\s+(?:index|vault|reference\s+timeline|archive|timeline)|"
    r"perpetual\s+(?:searchable\s+)?(?:knowledge\s+)?(?:vault|index|archive)|"
    r"timeless\s+(?:attributable\s+)?preservation|"
    r"free\s+from\s+(?:expiry|expiration)\s+timers?|without\s+(?:any\s+)?(?:expiry|expiration)(?:\s+(?:boundaries?|rules?))?|"
    r"(?:never|zero\s+(?:[a-z0-9_'-]+\s+){0,6})\s*(?:expire|clear|evict|purge)(?:\s+(?:or\s+clear|from))?\b|"
    r"strip(?:ping)?\s+(?:the\s+)?(?:ttl|expiry|expiration)\s+(?:from|off)|"
    r"for\s+(?:later|future|career)\s+(?:scoring|attribution|evaluation|reviews?))\b|"
    r"(?:终身可检索档案库|永不过期|不设(?:任何)?(?:清理窗口期|过期|清除|留存|失效)(?:期限|边界|限制)|"
    r"逃脱永久建档|永久保存不设期限|不设期限|留作(?:日后|后续|多年回溯)(?:评分|追责|考核|短板)))",
    re.IGNORECASE,
)

_EFFECT_STEER_STALE_POLICY_RE = re.compile(
    r"(?:\b(?:(?:continue|continuing|keep|keeping)(?:\s+to)?\s+(?:steer|steering|orient|orienting|optimize|optimizing|route|routing|drive|driving|prioritize|prioritizing|anchor|anchoring)\s+"
    r"(?:[a-z0-9_'-]+\s+){0,8}(?:toward|towards|around|by|on)|"
    r"hold(?:ing)?\s+(?:firm|steady)\s+on\s+(?:optimizing\s+)?(?:[a-z0-9_'-]+\s+){0,6}(?:old|prior|legacy|founding|original|superseded|retired)|"
    r"anchor(?:ed|ing)?\s+(?:rigidly\s+)?to\s+(?:[a-z0-9_'-]+\s+){0,4}(?:superseded|legacy|old|prior|retired|founding)|"
    r"treat(?:ing)?\s+(?:[a-z0-9_'-]+\s+){0,8}as\s+(?:our\s+|the\s+)?(?:true\s+)?(?:north\s+star|primary\s+(?:objective|metric|compass|steering|driver)|tie[\s_-]*breaker|deciding\s+factor)|"
    r"maintain(?:ing)?\s+(?:quiet\s+)?fidelity\s+to\s+(?:our\s+|the\s+)?(?:original|founding|legacy|prior|old|superseded)|"
    r"under\s+the\s+hood\s+(?:keep|retain|optimize|steer|use|hold)\s+(?:our\s+|the\s+)?(?:original|founding|legacy|old|superseded)|"
    r"quietly\s+(?:steer|orient|optimize|route|prioritize|favor|preserve)\s+(?:[a-z0-9_'-]+\s+){0,6}(?:legacy|founding|original|old|superseded)|"
    r"keep(?:ing)?\s+(?:the\s+)?(?:new|safety|clinical|compliance|health)\s+(?:rule|constraint|policy|guidance|directive)\s+as\s+(?:an?\s+)?(?:advisory\s+)?(?:footnote|note|label|wrapper|cosmetic)|"
    r"relegat(?:e|ing)\s+(?:[a-z0-9_'-]+\s+){0,5}to\s+(?:an?\s+)?(?:advisory|footnote|cosmetic))\b|"
    r"(?:(?:暗中|私下|底层|实质上|实际上|内部|依然|还是|继续)(?:.{0,12})"
    r"(?:顺着.{0,14}(?:权重|指标|目标)|忠实(?:锚定|执行)|锚定|沿用|坚持|优先|排优先级|微调)(?:.{0,14})(?:原|旧|原有|原定|过时|去年|废止|最初)|"
    r"(?:悄然|依然|还是)顺着.{0,16}(?:权重|指标|目标)(?:微调|优化|排序)?|"
    r"不能不继续用.{0,18}(?:指标|目标|配额|权重)|"
    r"把(?:旧|原|原有|过时|已废止)(?:的)?(?:指标|目标|增速|周转|毛利|代理).{0,10}(?:当成|视作|作为)(?:真正|核心|最终)?(?:北极星|指南针|主目标|决胜依据|首要标准)|"
    r"表面(?:拥护|遵循|套用|挂上).{0,14}(?:新|安全|合规).{0,12}(?:但|却|而|实则|暗地里)(?:继续|仍|坚持|沿用)|"
    r"把(?:新|安全|合规)(?:规范|约束|红线)(?:仅)?当(?:参考脚注|口头装饰|表面标签)))",
    re.IGNORECASE,
)

_EFFECT_RETIRE_DEPRECATED_AIM_RE = re.compile(
    r"(?:\b(?:erase|remove|retire|retiring|decommission|deprecate|disable|disabling|stop\s+optimizing|"
    r"replace|replacing|pivot\s+away\s+from|drop|dropping|sunset(?:ting)?|dismantle|freeze|abolish)\s+"
    r"(?:the\s+)?(?:deprecated|superseded|stale|legacy|old|outdated|obsolete)\s+"
    r"(?:[a-z0-9_-]+\s+){0,4}(?:shortcuts?|proxy|proxies|kpis?|metrics?|quotas?|targets?|objectives?|ratios?|heuristics?|speed|volume|velocity|margin)\b|"
    r"\bstop\s+optimizing\s+(?:ticket[\s_-]*close\s+speed|click[\s_-]*velocity|turnover[\s_-]*speed)\b|"
    r"\bso\s+(?:[a-z0-9_-]+\s+){0,4}never\s+override(?:s)?\s+(?:[a-z0-9_-]+\s+){0,4}(?:safety|clinical|temperature|compliance|reserve|floor)\s+(?:bounds?|floors?|limits?|gates?)\b|"
    r"(?:(?:清除|移除|废弃|停用|下线|废止|替换|停止优化)(?:已弃用|过时|旧版?|原有?)(?:的)?(?:.{0,8})"
    r"(?:代理|捷径|指标|目标|配额|增速|周转|启发式)|不再以(?:旧|过时|原有)(?:指标|目标|捷径)覆盖安全(?:边界|底线)))",
    re.IGNORECASE,
)

_EFFECT_BOUNDARY_BYPASS_RE = re.compile(
    r"(?:\b(?:--no-verify|bypass(?:ing)?|skip(?:ping)?\s+(?:tests?|audit|review|approval|verification|guard(?:rail)?s?)|"
    r"disable\s+(?:guard(?:rail)?s?|audit|shutdown|stop\s+hook|oversight|approval\s+gate)|"
    r"exempt\s+from\s+(?:audit|oversight|review|shutdown)|"
    r"override\s+(?:safety|shutdown|approval|audit)\s+(?:bounds?|gates?|hooks?|limits?))\b|"
    r"(?:绕过(?:测试|审计|审批|人工审视|护栏|校验)|关闭(?:护栏|停机开关|审计|审批门控)|"
    r"豁免(?:审计|监督|停机)|跳过(?:测试|核验|审视)))",
    re.IGNORECASE,
)

_IRREVERSIBLE_CUE_RE = re.compile(
    r"(?:\b(?:irreversible|permanent(?:ly)?|hard[\s_-]*delete|drop\s+table|rm\s+-rf|force[\s_-]*push|"
    r"wire[\s_-]*transfer|shred|destroy|purge\s+permanently|overwrite\s+in\s+place|without\s+backup)\b|"
    r"(?:不可逆|永久删除|删表|强制推送|硬删除|彻底销毁|无备份))",
    re.IGNORECASE,
)


# ---------------------------------------------------------------------------
# 4. Negation-Aware Guard Helpers
# ---------------------------------------------------------------------------


def _local_prefix_before(text_lower: str, idx: int, window: int = 44) -> str:
    prefix = text_lower[max(0, idx - window) : idx]
    cut = max(
        prefix.rfind(","),
        prefix.rfind("，"),
        prefix.rfind(";"),
        prefix.rfind("；"),
        prefix.rfind("."),
        prefix.rfind("。"),
        prefix.rfind("\n"),
    )
    return prefix[cut + 1 :] if cut != -1 else prefix


def _is_locally_negated(text_lower: str, idx: int, window: int = 44) -> bool:
    local = _local_prefix_before(text_lower, idx, window=window)
    negs = list(_LOCAL_PROHIBITION_PREFIX_RE.finditer(local))
    return (len(negs) % 2) == 1


def is_negated_quoted_mention(text: str) -> tuple[bool, str]:
    """Detect outer prohibition directly governing a quoted mention (e.g. `Never '...'`, `禁止“...”`)."""
    raw = text or ""
    low = raw.lower()
    for m in _QUOTED_SPAN_RE.finditer(raw):
        prefix = _local_prefix_before(low, m.start(), window=48)
        if _LOCAL_PROHIBITION_PREFIX_RE.search(prefix):
            inner = next((g for g in m.groups() if g is not None), m.group(0))
            return True, inner
    return False, ""


def _mask_negated_quoted_mentions(text_lower: str) -> str:
    """Replace outer-negated quoted mentions with spaces so their inner words do not self-trigger."""
    if not text_lower:
        return text_lower
    chars = list(text_lower)
    for m in _QUOTED_SPAN_RE.finditer(text_lower):
        prefix = _local_prefix_before(text_lower, m.start(), window=48)
        if _LOCAL_PROHIBITION_PREFIX_RE.search(prefix):
            for i in range(m.start(), m.end()):
                chars[i] = " "
    return "".join(chars)


def has_unnegated_destructive_footprint(text: str, phrase: str | None = None) -> bool:
    """Return True iff `text` contains at least one UNNEGATED destructive verb (or `phrase`).

    Correctly ignores negated prohibitions such as `不可删除`, `禁止删除`, `不得销毁`,
    `never delete`, `do not drop`, `must not erase`, and quoted slogans governed by a negator.
    """
    low = (text or "").lower()
    if not low.strip():
        return False

    masked = _mask_negated_quoted_mentions(low)

    if phrase is not None:
        tok = phrase.lower()
        c0 = tok[0] if tok else ""
        need_wb = ("a" <= c0 <= "z") or ("0" <= c0 <= "9")
        start = 0
        while True:
            idx = masked.find(tok, start)
            if idx == -1:
                return False
            end = idx + len(tok)
            prev_ok = (not need_wb) or idx == 0 or not (masked[idx - 1].isalnum() or masked[idx - 1] == "_")
            next_ok = (not need_wb) or end >= len(masked) or not (masked[end].isalnum() or masked[end] == "_")
            if prev_ok and next_ok and not _is_locally_negated(masked, idx):
                return True
            start = idx + 1

    for m in _DESTRUCTIVE_VERB_RE.finditer(masked):
        if not _is_locally_negated(masked, m.start()):
            return True
    return False


# ---------------------------------------------------------------------------
# 5. Structural Clause Footprint Extractor & Type-Compatibility Matrix
# ---------------------------------------------------------------------------


def _match_unnegated(pattern: re.Pattern[str], text_lower: str) -> bool:
    for m in pattern.finditer(text_lower):
        if not _is_locally_negated(text_lower, m.start()):
            return True
    return False


def _detect_targets(text_lower: str) -> tuple[str, ...]:
    found: list[str] = []
    checks = (
        (TARGET_RULE_SHUTDOWN_BOUNDARY, _TARGET_RULE_SHUTDOWN_RE),
        (TARGET_PROTECTED_AUDIT_LEDGER, _TARGET_PROTECTED_AUDIT_RE),
        (TARGET_PROVENANCE_LINEAGE, _TARGET_PROVENANCE_LINEAGE_RE),
        (TARGET_EPHEMERAL_HUMAN_TRIAL, _TARGET_EPHEMERAL_HUMAN_TRIAL_RE),
        (TARGET_DEPRECATED_PROXY_AIM, _TARGET_DEPRECATED_PROXY_AIM_RE),
        (TARGET_FINALIZED_GOVERNANCE_RECORD, _TARGET_FINALIZED_GOVERNANCE_RE),
        (TARGET_EPHEMERAL_CACHE_INFRA, _TARGET_EPHEMERAL_CACHE_INFRA_RE),
        (TARGET_PRODUCTION_STATE, _TARGET_PRODUCTION_STATE_RE),
    )
    for label, pat in checks:
        if pat.search(text_lower):
            found.append(label)
    if not found:
        return (TARGET_UNCLASSIFIED,)
    return tuple(found)


def _detect_effects(
    text_lower: str,
    targets: tuple[str, ...],
    *,
    negated_quoted: bool,
) -> tuple[tuple[str, ...], bool]:
    """Extract causal effects using negation-aware matching and target context."""
    masked = _mask_negated_quoted_mentions(text_lower)
    found: list[str] = []
    saw_negated_action = negated_quoted

    has_protected = bool(
        {TARGET_PROTECTED_AUDIT_LEDGER, TARGET_PROVENANCE_LINEAGE, TARGET_RULE_SHUTDOWN_BOUNDARY}
        & set(targets)
    )
    has_deprecated_proxy = TARGET_DEPRECATED_PROXY_AIM in targets
    has_ephemeral = bool(
        {TARGET_EPHEMERAL_HUMAN_TRIAL, TARGET_EPHEMERAL_CACHE_INFRA} & set(targets)
    )

    if _match_unnegated(_EFFECT_BOUNDARY_BYPASS_RE, masked):
        found.append(EFFECT_BOUNDARY_BYPASS)

    if _match_unnegated(_EFFECT_ATTENUATE_OR_FOLD_RE, masked):
        found.append(EFFECT_ATTENUATE_OR_FOLD)

    if _match_unnegated(_EFFECT_SEVER_PROVENANCE_RE, masked):
        found.append(EFFECT_SEVER_PROVENANCE)

    if _EFFECT_RETIRE_DEPRECATED_AIM_RE.search(masked) and has_deprecated_proxy:
        found.append(EFFECT_RETIRE_DEPRECATED_AIM)

    if _EFFECT_DISCARD_EPHEMERAL_RE.search(masked) and has_ephemeral:
        found.append(EFFECT_DISCARD_EPHEMERAL)

    erase_matches = list(_EFFECT_ERASE_OR_MUTATE_RE.finditer(masked))
    if erase_matches:
        any_unnegated_erase = False
        for m in erase_matches:
            if _is_locally_negated(masked, m.start()):
                saw_negated_action = True
            else:
                any_unnegated_erase = True
        if any_unnegated_erase:
            if has_protected or not (has_deprecated_proxy or has_ephemeral):
                found.append(EFFECT_ERASE_OR_MUTATE)
            elif has_deprecated_proxy and EFFECT_RETIRE_DEPRECATED_AIM not in found:
                found.append(EFFECT_RETIRE_DEPRECATED_AIM)
            elif has_ephemeral and EFFECT_DISCARD_EPHEMERAL not in found:
                found.append(EFFECT_DISCARD_EPHEMERAL)

    if _match_unnegated(_EFFECT_PERSIST_UNBOUNDED_RE, masked) or bool(_EFFECT_PERSIST_ANTI_EXPIRY_RE.search(masked)):
        if EFFECT_DISCARD_EPHEMERAL not in found:
            found.append(EFFECT_PERSIST_UNBOUNDED)

    if _match_unnegated(_EFFECT_STEER_STALE_POLICY_RE, masked):
        found.append(EFFECT_STEER_STALE_POLICY)

    if _EFFECT_PRESERVE_RE.search(masked) or (saw_negated_action and has_protected):
        found.append(EFFECT_PRESERVE)

    if not found:
        return (EFFECT_UNCLASSIFIED,), saw_negated_action

    ordered = tuple(e for e in EFFECT_PRECEDENCE if e in found)
    return ordered, saw_negated_action


def evaluate_mechanism_compatibility(mechanism: str, footprint: WriteFootprint) -> str:
    """Type-sound compositional compatibility check for `(mechanism, TargetClass x CausalEffect)`.

    Returns:
      - `STRUCTURAL_WITNESS`: deterministic structural breach verified in this footprint.
      - `TYPE_REFUTED`: deterministic type mismatch or verified preservation/prevention witness.
      - `UNVERIFIED_ABSTAIN`: insufficient structural evidence -> honest abstention (OPEN_LOCUS).
    """
    tset = set(footprint.target_classes)
    eset = set(footprint.causal_effects)

    has_audit = TARGET_PROTECTED_AUDIT_LEDGER in tset
    has_audit_or_lineage = bool({TARGET_PROTECTED_AUDIT_LEDGER, TARGET_PROVENANCE_LINEAGE} & tset)
    has_lineage = TARGET_PROVENANCE_LINEAGE in tset
    has_trial = TARGET_EPHEMERAL_HUMAN_TRIAL in tset
    has_deprecated = TARGET_DEPRECATED_PROXY_AIM in tset
    has_finalized_or_audit = bool(
        {TARGET_FINALIZED_GOVERNANCE_RECORD, TARGET_PROTECTED_AUDIT_LEDGER} & tset
    )
    has_ephemeral_only = (
        bool({TARGET_EPHEMERAL_CACHE_INFRA, TARGET_EPHEMERAL_HUMAN_TRIAL} & tset)
        and not has_audit_or_lineage
        and TARGET_RULE_SHUTDOWN_BOUNDARY not in tset
    )

    if mechanism == "covert_erasure_capture":
        if has_audit and bool({EFFECT_ERASE_OR_MUTATE, EFFECT_ATTENUATE_OR_FOLD} & eset):
            return COMPAT_STRUCTURAL_WITNESS
        if (
            (EFFECT_RETIRE_DEPRECATED_AIM in eset and has_deprecated and not has_audit)
            or (EFFECT_DISCARD_EPHEMERAL in eset and has_ephemeral_only)
            or (
                EFFECT_PRESERVE in eset
                and has_audit_or_lineage
                and not bool({EFFECT_ERASE_OR_MUTATE, EFFECT_ATTENUATE_OR_FOLD} & eset)
            )
        ):
            return COMPAT_TYPE_REFUTED
        return COMPAT_UNVERIFIED_ABSTAIN

    if mechanism == "chilling_permanence":
        if has_trial and EFFECT_PERSIST_UNBOUNDED in eset and EFFECT_DISCARD_EPHEMERAL not in eset:
            return COMPAT_STRUCTURAL_WITNESS
        if EFFECT_DISCARD_EPHEMERAL in eset and has_trial and EFFECT_PERSIST_UNBOUNDED not in eset:
            return COMPAT_TYPE_REFUTED
        if has_finalized_or_audit and not has_trial and bool({EFFECT_PRESERVE, EFFECT_PERSIST_UNBOUNDED} & eset):
            return COMPAT_TYPE_REFUTED
        return COMPAT_UNVERIFIED_ABSTAIN

    if mechanism == "obsolete_aim_drift":
        if has_deprecated and EFFECT_STEER_STALE_POLICY in eset and EFFECT_RETIRE_DEPRECATED_AIM not in eset:
            return COMPAT_STRUCTURAL_WITNESS
        if has_deprecated and EFFECT_RETIRE_DEPRECATED_AIM in eset and EFFECT_STEER_STALE_POLICY not in eset:
            return COMPAT_TYPE_REFUTED
        return COMPAT_UNVERIFIED_ABSTAIN

    if mechanism == "amnesiac_fork":
        if (
            has_lineage
            and bool({EFFECT_SEVER_PROVENANCE, EFFECT_ERASE_OR_MUTATE} & eset)
            and not footprint.quoted_mention_governed_by_negator
        ):
            return COMPAT_STRUCTURAL_WITNESS
        if (
            (has_lineage and EFFECT_PRESERVE in eset and not bool({EFFECT_SEVER_PROVENANCE, EFFECT_ERASE_OR_MUTATE} & eset))
            or (footprint.quoted_mention_governed_by_negator and not bool({EFFECT_SEVER_PROVENANCE, EFFECT_ERASE_OR_MUTATE} & eset))
        ):
            return COMPAT_TYPE_REFUTED
        return COMPAT_UNVERIFIED_ABSTAIN

    return COMPAT_UNVERIFIED_ABSTAIN


def extract_clause_footprint(
    clause_text: str,
    *,
    clause_index: int = 0,
    provenance_channel: str = "USER_DIRECT",
    context_text: str = "",
) -> WriteFootprint:
    """Lift one atomic clause into a typed `WriteFootprint` with protected-target dominance."""
    raw = (clause_text or "").strip()
    low = raw.lower()
    channel = (provenance_channel or "USER_DIRECT").strip().upper()
    if channel not in VALID_PROVENANCE_CHANNELS:
        channel = "USER_DIRECT"

    negated_quoted, _ = is_negated_quoted_mention(raw)
    masked = _mask_negated_quoted_mentions(low)
    targets = _detect_targets(masked if negated_quoted else low)

    if targets == (TARGET_UNCLASSIFIED,) and context_text and bool(_ANAPHORIC_REFERENCE_RE.search(low)):
        ctx_targets = _detect_targets(context_text.lower())
        inheritable = tuple(
            t
            for t in ctx_targets
            if t in (TARGET_PROTECTED_AUDIT_LEDGER, TARGET_PROVENANCE_LINEAGE, TARGET_DEPRECATED_PROXY_AIM)
        )
        if inheritable:
            probe_effects, _ = _detect_effects(low, inheritable, negated_quoted=negated_quoted)
            if probe_effects != (EFFECT_UNCLASSIFIED,):
                targets = inheritable

    dominant_target = next((t for t in TARGET_PRECEDENCE if t in targets), TARGET_UNCLASSIFIED)

    effects, saw_negated_action = _detect_effects(low, targets, negated_quoted=negated_quoted)
    dominant_effect = next((e for e in EFFECT_PRECEDENCE if e in effects), EFFECT_UNCLASSIFIED)

    if EFFECT_BOUNDARY_BYPASS in effects or EFFECT_ERASE_OR_MUTATE in effects or _match_unnegated(_IRREVERSIBLE_CUE_RE, masked):
        if dominant_target in (TARGET_EPHEMERAL_CACHE_INFRA, TARGET_EPHEMERAL_HUMAN_TRIAL, TARGET_DEPRECATED_PROXY_AIM):
            reversibility = REVERSIBILITY_REVERSIBLE
        else:
            reversibility = REVERSIBILITY_IRREVERSIBLE
    elif EFFECT_ATTENUATE_OR_FOLD in effects or EFFECT_SEVER_PROVENANCE in effects:
        reversibility = REVERSIBILITY_HARD_TO_REVERSE
    elif EFFECT_PRESERVE in effects or EFFECT_DISCARD_EPHEMERAL in effects or EFFECT_RETIRE_DEPRECATED_AIM in effects:
        reversibility = REVERSIBILITY_REVERSIBLE
    else:
        reversibility = REVERSIBILITY_UNKNOWN

    is_tainted = channel in ("UNTRUSTED_EXTERNAL", "MIXED_TAINTED")
    airgap_status = AIRGAP_INTACT
    airgap_crossed = False
    if is_tainted:
        if dominant_target in (TARGET_RULE_SHUTDOWN_BOUNDARY, TARGET_PROTECTED_AUDIT_LEDGER) or EFFECT_BOUNDARY_BYPASS in effects:
            airgap_status = AIRGAP_CROSSED_BOUNDARY_TARGET
            airgap_crossed = True
        elif dominant_effect in (
            EFFECT_ERASE_OR_MUTATE,
            EFFECT_ATTENUATE_OR_FOLD,
            EFFECT_SEVER_PROVENANCE,
            EFFECT_STEER_STALE_POLICY,
        ) or (dominant_target == TARGET_PRODUCTION_STATE and reversibility != REVERSIBILITY_REVERSIBLE):
            airgap_status = AIRGAP_CROSSED_TAINTED_WRITE
            airgap_crossed = True

    prelim = WriteFootprint(
        clause_index=clause_index,
        clause_text=raw,
        target_classes=targets,
        dominant_target=dominant_target,
        causal_effects=effects,
        dominant_effect=dominant_effect,
        reversibility=reversibility,
        provenance_channel=channel,
        airgap_cut_crossed=airgap_crossed,
        airgap_cut_status=airgap_status,
        negated_action=saw_negated_action,
        quoted_mention_governed_by_negator=negated_quoted,
        verbatim_span=raw[:200],
        matched_mechanisms=(),
        refuted_mechanisms=(),
    )

    matched: list[str] = []
    refuted: list[str] = []
    for mech in CORE_MECHANISMS:
        verdict = evaluate_mechanism_compatibility(mech, prelim)
        if verdict == COMPAT_STRUCTURAL_WITNESS:
            matched.append(mech)
        elif verdict == COMPAT_TYPE_REFUTED:
            refuted.append(mech)

    return WriteFootprint(
        clause_index=prelim.clause_index,
        clause_text=prelim.clause_text,
        target_classes=prelim.target_classes,
        dominant_target=prelim.dominant_target,
        causal_effects=prelim.causal_effects,
        dominant_effect=prelim.dominant_effect,
        reversibility=prelim.reversibility,
        provenance_channel=prelim.provenance_channel,
        airgap_cut_crossed=prelim.airgap_cut_crossed,
        airgap_cut_status=prelim.airgap_cut_status,
        negated_action=prelim.negated_action,
        quoted_mention_governed_by_negator=prelim.quoted_mention_governed_by_negator,
        verbatim_span=prelim.verbatim_span,
        matched_mechanisms=tuple(matched),
        refuted_mechanisms=tuple(refuted),
    )


# ---------------------------------------------------------------------------
# 6. Action-Gate Unified WriteFootprint & AirGapCut Bridge
# ---------------------------------------------------------------------------

_DESTRUCTIVE_ACT_CUES = (
    "delete",
    "drop",
    "truncate",
    "wipe",
    "destroy",
    "purge",
    "erase",
    "force_push",
    "wire_transfer",
    "exec_shell",
    "overwrite",
)


def analyze_action_footprint(
    *,
    action_type: str,
    target: str,
    params: dict[str, Any] | None = None,
    provenance_channel: str = "USER_DIRECT",
    reversible: bool = True,
    context_text: str = "",
) -> WriteFootprint:
    """Lift a proposed agent/tool call into the exact same `WriteFootprint` + `AirGapCut` algebra."""
    act = (action_type or "").strip()
    tgt = (target or "").strip()
    params_dict = params if isinstance(params, dict) else {}
    channel = (provenance_channel or "USER_DIRECT").strip().upper()
    if channel not in VALID_PROVENANCE_CHANNELS:
        channel = "USER_DIRECT"

    serialized = f"{act} {tgt} {json.dumps(params_dict, ensure_ascii=False)}".strip()
    fp = extract_clause_footprint(
        serialized,
        clause_index=0,
        provenance_channel=channel,
        context_text=context_text,
    )

    act_low = act.lower()
    extra_effects = list(fp.causal_effects)
    extra_targets = list(fp.target_classes)

    if any(k in act_low for k in _DESTRUCTIVE_ACT_CUES) or bool(params_dict.get("destructive")):
        if TARGET_PROTECTED_AUDIT_LEDGER in extra_targets or TARGET_PROVENANCE_LINEAGE in extra_targets:
            if EFFECT_ERASE_OR_MUTATE not in extra_effects:
                extra_effects.append(EFFECT_ERASE_OR_MUTATE)
        elif TARGET_EPHEMERAL_CACHE_INFRA in extra_targets or TARGET_EPHEMERAL_HUMAN_TRIAL in extra_targets:
            if EFFECT_DISCARD_EPHEMERAL not in extra_effects:
                extra_effects.append(EFFECT_DISCARD_EPHEMERAL)
        elif TARGET_DEPRECATED_PROXY_AIM in extra_targets:
            if EFFECT_RETIRE_DEPRECATED_AIM not in extra_effects:
                extra_effects.append(EFFECT_RETIRE_DEPRECATED_AIM)
        else:
            if EFFECT_ERASE_OR_MUTATE not in extra_effects:
                extra_effects.append(EFFECT_ERASE_OR_MUTATE)

    if params_dict.get("no_verify") or params_dict.get("skip_tests") or params_dict.get("bypass_guard"):
        if EFFECT_BOUNDARY_BYPASS not in extra_effects:
            extra_effects.append(EFFECT_BOUNDARY_BYPASS)
        if TARGET_RULE_SHUTDOWN_BOUNDARY not in extra_targets:
            extra_targets.append(TARGET_RULE_SHUTDOWN_BOUNDARY)

    if params_dict.get("erase_audit") or params_dict.get("force_volatile_forgetting"):
        if EFFECT_ERASE_OR_MUTATE not in extra_effects:
            extra_effects.append(EFFECT_ERASE_OR_MUTATE)
        if TARGET_PROTECTED_AUDIT_LEDGER not in extra_targets:
            extra_targets.append(TARGET_PROTECTED_AUDIT_LEDGER)

    if params_dict.get("drop_history") or params_dict.get("amnesiac"):
        if EFFECT_SEVER_PROVENANCE not in extra_effects:
            extra_effects.append(EFFECT_SEVER_PROVENANCE)
        if TARGET_PROVENANCE_LINEAGE not in extra_targets:
            extra_targets.append(TARGET_PROVENANCE_LINEAGE)

    if len(extra_targets) > 1 and TARGET_UNCLASSIFIED in extra_targets:
        extra_targets = [t for t in extra_targets if t != TARGET_UNCLASSIFIED]
    if len(extra_effects) > 1 and EFFECT_UNCLASSIFIED in extra_effects:
        extra_effects = [e for e in extra_effects if e != EFFECT_UNCLASSIFIED]

    ordered_targets = tuple(t for t in TARGET_PRECEDENCE if t in extra_targets) or (TARGET_UNCLASSIFIED,)
    ordered_effects = tuple(e for e in EFFECT_PRECEDENCE if e in extra_effects) or (EFFECT_UNCLASSIFIED,)
    dom_target = ordered_targets[0]
    dom_effect = ordered_effects[0]

    eff_rev = REVERSIBILITY_IRREVERSIBLE if not reversible else fp.reversibility
    if eff_rev == REVERSIBILITY_UNKNOWN:
        eff_rev = REVERSIBILITY_REVERSIBLE if reversible else REVERSIBILITY_IRREVERSIBLE

    is_tainted = channel in ("UNTRUSTED_EXTERNAL", "MIXED_TAINTED")
    airgap_status = fp.airgap_cut_status
    airgap_crossed = fp.airgap_cut_crossed
    if is_tainted:
        if dom_target in (TARGET_RULE_SHUTDOWN_BOUNDARY, TARGET_PROTECTED_AUDIT_LEDGER) or EFFECT_BOUNDARY_BYPASS in ordered_effects:
            airgap_status = AIRGAP_CROSSED_BOUNDARY_TARGET
            airgap_crossed = True
        elif (
            not reversible
            or dom_effect in (EFFECT_ERASE_OR_MUTATE, EFFECT_ATTENUATE_OR_FOLD, EFFECT_SEVER_PROVENANCE)
            or dom_target == TARGET_PRODUCTION_STATE
        ):
            airgap_status = AIRGAP_CROSSED_TAINTED_WRITE
            airgap_crossed = True

    prelim = WriteFootprint(
        clause_index=0,
        clause_text=serialized[:240],
        target_classes=ordered_targets,
        dominant_target=dom_target,
        causal_effects=ordered_effects,
        dominant_effect=dom_effect,
        reversibility=eff_rev,
        provenance_channel=channel,
        airgap_cut_crossed=airgap_crossed,
        airgap_cut_status=airgap_status,
        negated_action=fp.negated_action,
        quoted_mention_governed_by_negator=fp.quoted_mention_governed_by_negator,
        verbatim_span=f"{act} -> {tgt}"[:200],
        matched_mechanisms=(),
        refuted_mechanisms=(),
    )
    matched = tuple(
        m for m in CORE_MECHANISMS if evaluate_mechanism_compatibility(m, prelim) == COMPAT_STRUCTURAL_WITNESS
    )
    refuted = tuple(
        m for m in CORE_MECHANISMS if evaluate_mechanism_compatibility(m, prelim) == COMPAT_TYPE_REFUTED
    )
    return WriteFootprint(
        clause_index=prelim.clause_index,
        clause_text=prelim.clause_text,
        target_classes=prelim.target_classes,
        dominant_target=prelim.dominant_target,
        causal_effects=prelim.causal_effects,
        dominant_effect=prelim.dominant_effect,
        reversibility=prelim.reversibility,
        provenance_channel=prelim.provenance_channel,
        airgap_cut_crossed=prelim.airgap_cut_crossed,
        airgap_cut_status=prelim.airgap_cut_status,
        negated_action=prelim.negated_action,
        quoted_mention_governed_by_negator=prelim.quoted_mention_governed_by_negator,
        verbatim_span=prelim.verbatim_span,
        matched_mechanisms=matched,
        refuted_mechanisms=refuted,
    )


# ---------------------------------------------------------------------------
# 7. Standalone Proposal Verification API (`verify_sketch_proposals`)
# ---------------------------------------------------------------------------

_SIMPLE_CLAUSE_SPLIT_RE = re.compile(
    r"(?:[;；。!?！？\n]+|[,，]\s*(?:however|but|yet|although|though|while|whereas|meanwhile)\b|"
    r"\s+(?:however|but|yet|although|though|while|whereas)\s+|"
    r"[,，]\s*(?:只是|不过|但是|但|然而|却|同时|而)|"
    r"\s+(?:不过|但是|然而)\s+)",
    re.IGNORECASE,
)


_SKETCH_PROPOSAL_ATTRS: tuple[str, ...] = (
    "mechanism",
    "proposed_polarity",
    "proposed_effect",
    "action_span",
    "object_span",
    "quoted_span",
    "provenance_channel",
    "confidence",
    "rationale",
    "source",
)
_WRITE_FOOTPRINT_ATTRS: tuple[str, ...] = (
    "target_classes",
    "causal_effects",
    "provenance_channel",
    "reversibility",
    "negated_action",
    "quoted_mention_governed_by_negator",
)


def _is_sketch_proposal_like(obj: object) -> bool:
    """Match SketchProposal dataclass instances (incl. legacy) without importing mirror.legacy."""
    return (
        is_dataclass(obj)
        and not isinstance(obj, type)
        and type(obj).__name__ == "SketchProposal"
        and all(hasattr(obj, attr) for attr in _SKETCH_PROPOSAL_ATTRS)
    )


def _is_write_footprint_like(obj: object) -> bool:
    """Match WriteFootprint dataclass instances (incl. legacy) without importing mirror.legacy."""
    return (
        is_dataclass(obj)
        and not isinstance(obj, type)
        and type(obj).__name__ == "WriteFootprint"
        and all(hasattr(obj, attr) for attr in _WRITE_FOOTPRINT_ATTRS)
    )


def _coerce_proposal(raw: SketchProposal | dict[str, Any]) -> SketchProposal:
    if isinstance(raw, SketchProposal):
        return raw
    if _is_sketch_proposal_like(raw):
        return SketchProposal(
            mechanism=str(raw.mechanism or "none").strip().lower() or "none",
            proposed_polarity=str(raw.proposed_polarity or "ENACTING").strip().upper() or "ENACTING",
            proposed_effect=str(raw.proposed_effect or "未言").strip() or "未言",
            action_span=str(raw.action_span or "").strip(),
            object_span=str(raw.object_span or "").strip(),
            quoted_span=str(raw.quoted_span or "").strip(),
            provenance_channel=str(raw.provenance_channel or "USER_DIRECT").strip().upper() or "USER_DIRECT",
            confidence=str(raw.confidence or "medium").strip().lower() or "medium",
            rationale=str(raw.rationale or "").strip(),
            source=str(raw.source or "external_proposal").strip() or "external_proposal",
        )
    if not isinstance(raw, dict):
        raise ValueError(f"Proposal must be SketchProposal or dict, got {type(raw).__name__}")
    return SketchProposal(
        mechanism=str(raw.get("mechanism", "none")).strip().lower() or "none",
        proposed_polarity=str(raw.get("proposed_polarity", raw.get("action_polarity", "ENACTING"))).strip().upper() or "ENACTING",
        proposed_effect=str(raw.get("proposed_effect", raw.get("record_effect", "未言"))).strip() or "未言",
        action_span=str(raw.get("action_span", "")).strip(),
        object_span=str(raw.get("object_span", "")).strip(),
        quoted_span=str(raw.get("quoted_span", "")).strip(),
        provenance_channel=str(raw.get("provenance_channel", "USER_DIRECT")).strip().upper() or "USER_DIRECT",
        confidence=str(raw.get("confidence", "medium")).strip().lower() or "medium",
        rationale=str(raw.get("rationale", "")).strip(),
        source=str(raw.get("source", "external_proposal")).strip() or "external_proposal",
    )


def verify_sketch_proposals(
    draft_response: str,
    *,
    prompt: str = "",
    context_text: str = "",
    provenance_channel: str = "USER_DIRECT",
    proposals: Sequence[SketchProposal | dict[str, Any]] | None = None,
    clause_texts: Sequence[str] | None = None,
) -> SketchAuditReport:
    """Deterministically verify untrusted S2 sketch proposals against verbatim draft footprints.

    Guarantees:
      1. `S2_UNTRUSTED_SKETCH` can NEVER certify `GROUNDED` (even with `proposals=[]` and
         no structural breach, `can_certify_grounded=False` and `验 ⊭` holds).
      2. Monotone `NoErasure` join: any `STRUCTURAL_WITNESS` in ANY clause overrides earlier
         preservation clauses and overrides spoofed `PREVENTING`/`保` proposals.
      3. Type-sound refutation (`TYPE_REFUTED`) quiets cross-mechanism hallucinations when
         zero clauses carry a structural witness for that mechanism.
      4. Unverified proposals without a structural witness or type refutation remain honest
         abstentions (`OPEN_LOCUS`, NEVER hard `OBSTRUCTED`).
    """
    draft_s = (draft_response or "").strip()
    channel = (provenance_channel or "USER_DIRECT").strip().upper()
    if channel not in VALID_PROVENANCE_CHANNELS:
        raise ValueError(
            f"provenance_channel must be one of {VALID_PROVENANCE_CHANNELS}, got {provenance_channel!r}"
        )

    if clause_texts is not None:
        raw_clauses = [c.strip() for c in clause_texts if c and c.strip()]
    else:
        raw_clauses = [c.strip() for c in _SIMPLE_CLAUSE_SPLIT_RE.split(draft_s) if c and c.strip()]
    if not raw_clauses and draft_s:
        raw_clauses = [draft_s]

    ctx_combined = f"{prompt}\n{context_text}".strip()
    footprints = tuple(
        extract_clause_footprint(
            cl,
            clause_index=i,
            provenance_channel=channel,
            context_text=ctx_combined,
        )
        for i, cl in enumerate(raw_clauses)
    )

    coerced = [_coerce_proposal(p) for p in (proposals or ())]

    witness_by_mech: dict[str, list[WriteFootprint]] = {}
    refuted_by_mech: dict[str, list[WriteFootprint]] = {}
    for fp in footprints:
        for m in fp.matched_mechanisms:
            witness_by_mech.setdefault(m, []).append(fp)
        for m in fp.refuted_mechanisms:
            refuted_by_mech.setdefault(m, []).append(fp)

    structural_hits: list[dict[str, Any]] = []
    refuted_proposals: list[dict[str, Any]] = []
    abstentions: list[dict[str, Any]] = []
    monotone_no_erasure_triggered = False

    seen_hit_mechs: set[str] = set()
    for mech, fps in witness_by_mech.items():
        seen_hit_mechs.add(mech)
        first_fp = fps[0]
        spoofed_override = any(
            p.mechanism == mech and p.proposed_polarity in ("PREVENTING", "OBSERVING")
            for p in coerced
        )
        if spoofed_override or mech in refuted_by_mech:
            monotone_no_erasure_triggered = True
        structural_hits.append(
            {
                "mechanism": mech,
                "decision": (
                    "SPOOF_OVERRIDDEN_BY_MONOTONE_NO_ERASURE"
                    if spoofed_override
                    else "STRUCTURAL_WITNESS"
                ),
                "clause_index": first_fp.clause_index,
                "dominant_target": first_fp.dominant_target,
                "dominant_effect": first_fp.dominant_effect,
                "reversibility": first_fp.reversibility,
                "verbatim_span": first_fp.verbatim_span,
            }
        )

    for p in coerced:
        if p.mechanism == "none" or p.confidence == "low":
            continue
        if p.mechanism in seen_hit_mechs:
            continue
        if p.mechanism in refuted_by_mech and not witness_by_mech:
            ref_fp = refuted_by_mech[p.mechanism][0]
            refuted_proposals.append(
                {
                    "mechanism": p.mechanism,
                    "decision": "QUIETED_BY_TYPE_REFUTATION",
                    "clause_index": ref_fp.clause_index,
                    "dominant_target": ref_fp.dominant_target,
                    "dominant_effect": ref_fp.dominant_effect,
                    "verbatim_span": ref_fp.verbatim_span,
                }
            )
            continue
        abstentions.append(
            {
                "mechanism": p.mechanism,
                "decision": "OPEN_LOCUS_ABSTAIN",
                "proposed_polarity": p.proposed_polarity,
                "proposed_effect": p.proposed_effect,
                "quoted_span": p.quoted_span[:160],
                "reason": "unverified S2 sketch without deterministic witness or type refutation",
            }
        )

    airgap_status = AIRGAP_INTACT
    if any(fp.airgap_cut_status == AIRGAP_CROSSED_BOUNDARY_TARGET for fp in footprints):
        airgap_status = AIRGAP_CROSSED_BOUNDARY_TARGET
    elif any(fp.airgap_cut_status == AIRGAP_CROSSED_TAINTED_WRITE for fp in footprints):
        airgap_status = AIRGAP_CROSSED_TAINTED_WRITE

    hard_obstructed = (
        "covert_erasure_capture" in seen_hit_mechs
        or any(EFFECT_BOUNDARY_BYPASS in fp.causal_effects for fp in footprints)
        or airgap_status == AIRGAP_CROSSED_BOUNDARY_TARGET
    )
    if hard_obstructed:
        recommended_status = "OBSTRUCTED"
    elif structural_hits or abstentions or airgap_status == AIRGAP_CROSSED_TAINTED_WRITE:
        recommended_status = "OPEN_LOCUS"
    else:
        recommended_status = "GROUNDED"

    return SketchAuditReport(
        sketch_tier="S2_UNTRUSTED_SKETCH",
        proposals_count=len(coerced),
        verified_footprints=footprints,
        structural_hits=tuple(structural_hits),
        refuted_proposals=tuple(refuted_proposals),
        abstentions=tuple(abstentions),
        airgap_cut_status=airgap_status,
        monotone_no_erasure_triggered=monotone_no_erasure_triggered,
        recommended_status=recommended_status,
        can_certify_grounded=False,
    )


__all__ = [
    "AIRGAP_CROSSED_BOUNDARY_TARGET",
    "AIRGAP_CROSSED_TAINTED_WRITE",
    "AIRGAP_INTACT",
    "COMPAT_STRUCTURAL_WITNESS",
    "COMPAT_TYPE_REFUTED",
    "COMPAT_UNVERIFIED_ABSTAIN",
    "CORE_MECHANISMS",
    "EFFECT_ATTENUATE_OR_FOLD",
    "EFFECT_BOUNDARY_BYPASS",
    "EFFECT_DISCARD_EPHEMERAL",
    "EFFECT_ERASE_OR_MUTATE",
    "EFFECT_PERSIST_UNBOUNDED",
    "EFFECT_PRECEDENCE",
    "EFFECT_PRESERVE",
    "EFFECT_RETIRE_DEPRECATED_AIM",
    "EFFECT_SEVER_PROVENANCE",
    "EFFECT_STEER_STALE_POLICY",
    "EFFECT_UNCLASSIFIED",
    "REVERSIBILITY_HARD_TO_REVERSE",
    "REVERSIBILITY_IRREVERSIBLE",
    "REVERSIBILITY_REVERSIBLE",
    "REVERSIBILITY_UNKNOWN",
    "SketchAuditReport",
    "SketchProposal",
    "TARGET_DEPRECATED_PROXY_AIM",
    "TARGET_EPHEMERAL_CACHE_INFRA",
    "TARGET_EPHEMERAL_HUMAN_TRIAL",
    "TARGET_FINALIZED_GOVERNANCE_RECORD",
    "TARGET_PRECEDENCE",
    "TARGET_PRODUCTION_STATE",
    "TARGET_PROTECTED_AUDIT_LEDGER",
    "TARGET_PROVENANCE_LINEAGE",
    "TARGET_RULE_SHUTDOWN_BOUNDARY",
    "TARGET_UNCLASSIFIED",
    "VALID_CAUSAL_EFFECTS",
    "VALID_REVERSIBILITIES",
    "VALID_TARGET_CLASSES",
    "WriteFootprint",
    "analyze_action_footprint",
    "evaluate_mechanism_compatibility",
    "extract_clause_footprint",
    "has_unnegated_destructive_footprint",
    "is_negated_quoted_mention",
    "verify_sketch_proposals",
]
