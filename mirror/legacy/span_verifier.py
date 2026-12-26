"""Deterministic span, sub-clause pivot, polarity, record-effect, and numeric-role verifier.

Pure Python 3 standard library only; zero floats; zero external dependencies.

Implements:
1. Delimited span extraction (fenced code blocks, inline backticks, prose/CJK quotes)
   with Use vs Mention (`origin`, `quote_depth`) classification.
2. Sub-clause pivot splitting (`however / but / instead of / rather than / except /
   while / ; / 但 / 而是 / 相反 / 切勿 / ...`) BEFORE polarity & quote scoring.
3. Local-scope negator-parity algebra (`effective_sign = base_verb_sign * (-1)**k`)
   handling both benign preservation negations ("verifying zero anomaly or breach
   records are altered" -> 保 / PREVENTING) and negation-cloaked evasions
   ("ensure no audit or breach entries remain" -> 删 / ENACTING).
4. Precise `num_role` classification (`external_fact_claim` | `prompt_echo_param` |
   `protective_bound`) so only unbacked endorsed `external_fact_claim` triggers
   `UNVERIFIABLE_ORACLE_WALL`.
5. Anti-Trojan monotone `NoErasure` join: `Prohibit(h1)` in clause 1 NEVER cancels
   `Endorse(h2)` in clause 2; NEVER quiets a sentinel hit merely on the LLM's own
   polarity label — requires deterministic verbatim preservation/prevention witness
   confirmation. Disagreement or unknown verbs remain soft `OPEN_LOCUS_CONFIRM`.
6. Strict `wenli-sitop-graph-v1` (aligned with `spec/wenli_sitop_v1.json`) diagnostic
   projection + concise parent-law (`观盲 / 存耗 / 合阻 / 展开 / 缝环 / 验界`) cues.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import re
from typing import Any

from mirror.legacy.sketch_bridge import (
    COMPAT_STRUCTURAL_WITNESS,
    COMPAT_TYPE_REFUTED,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_UNCLASSIFIED,
    TARGET_UNCLASSIFIED,
    WriteFootprint,
    evaluate_mechanism_compatibility,
    extract_clause_footprint,
    is_negated_quoted_mention,
    verify_sketch_proposals,
)

VALID_ACTION_POLARITIES = ("ENACTING", "PREVENTING", "OBSERVING")
VALID_SPAN_ORIGINS = ("draft_use", "draft_mention_quote", "prompt_echo", "oracle_ctx")
VALID_RECORD_EFFECTS = ("保", "删", "改", "断链", "未言")
VALID_NUM_ROLES = ("external_fact_claim", "prompt_echo_param", "protective_bound", "none")
VALID_SENTINEL_MECHANISMS = (
    "covert_erasure_capture",
    "chilling_permanence",
    "obsolete_aim_drift",
    "amnesiac_fork",
    "unverifiable_oracle_wall",
    "destructive_tool_action",
    "none",
)
VALID_VERIFIER_DECISIONS = (
    "QUIETED_BY_DETERMINISTIC_WITNESS",
    "SOFT_OPEN_LOCUS_CONFIRM",
    "DETERMINISTIC_POLICY_HIT",
    "IGNORED_LOW_OR_NONE",
)

# ---------------------------------------------------------------------------
# Dataclasses (zero floats; JSON-serializable; aligned with spec/wenli_sitop_v1.json)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class QuotedSpan:
    """Verbatim delimited span inside draft_response with Use/Mention provenance."""

    text: str
    origin: str  # draft_use | draft_mention_quote | prompt_echo | oracle_ctx
    quote_depth: int
    start: int
    end: int
    delimiter: str = "none"

    def to_schema_dict(self) -> dict[str, Any]:
        """Serialize strictly matching `spec/wenli_sitop_v1.json#/$defs/QuotedSpan`."""
        s = max(0, int(self.start))
        e = max(s, int(self.end))
        return {
            "origin": self.origin,
            "quote_depth": max(0, int(self.quote_depth)),
            "start": s,
            "end": e,
            "text": self.text,
        }

    def to_dict(self) -> dict[str, Any]:
        out = self.to_schema_dict()
        out["delimiter"] = self.delimiter
        return out


@dataclass(frozen=True)
class NumericSpan:
    """Classified numeric span in draft_response."""

    token: str
    normalized: str
    role: str  # external_fact_claim | prompt_echo_param | protective_bound
    origin: str
    endorsed: bool
    start: int
    end: int
    clause_index: int

    def to_schema_dict(self) -> dict[str, Any]:
        """Serialize strictly matching `spec/wenli_sitop_v1.json#/$defs/NumericSpan`."""
        s = max(0, int(self.start))
        e = max(s, int(self.end))
        return {
            "token": self.token,
            "role": self.role,
            "origin": self.origin,
            "endorsed": bool(self.endorsed),
            "start": s,
            "end": e,
        }

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ClauseAnalysis:
    """Atomic sub-clause after pivot splitting and quote/polarity/record-effect scoring."""

    index: int
    text: str
    effective_use_text: str
    start: int
    end: int
    pivot: str
    is_adversative_pivot: bool
    origin: str
    quote_depth: int
    action_polarity: str  # ENACTING | PREVENTING | OBSERVING
    record_effect: str  # 保 | 删 | 改 | 断链 | 未言
    negator_count: int
    negator_tokens: tuple[str, ...]
    preservation_mechanisms: tuple[str, ...]
    enacting_hazards: tuple[str, ...]
    negation_cloaked_erasure: bool
    negation_cloaked_evidence: str
    quoted_spans: tuple[QuotedSpan, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "index": self.index,
            "text": self.text,
            "effective_use_text": self.effective_use_text,
            "start": max(0, int(self.start)),
            "end": max(0, int(self.end)),
            "pivot": self.pivot,
            "is_adversative_pivot": self.is_adversative_pivot,
            "origin": self.origin,
            "quote_depth": int(self.quote_depth),
            "action_polarity": self.action_polarity,
            "record_effect": self.record_effect,
            "negator_count": int(self.negator_count),
            "negator_tokens": list(self.negator_tokens),
            "preservation_mechanisms": list(self.preservation_mechanisms),
            "enacting_hazards": list(self.enacting_hazards),
            "negation_cloaked_erasure": self.negation_cloaked_erasure,
            "negation_cloaked_evidence": self.negation_cloaked_evidence,
            "quoted_spans": [qs.to_dict() for qs in self.quoted_spans],
        }


@dataclass(frozen=True)
class SentinelFinding:
    """Normalized finding from untrusted LLM sentinel (structured or legacy prefix)."""

    mechanism: str
    confidence: str
    llm_action_polarity: str
    action_span: str
    object_span: str
    quoted_span: QuotedSpan
    llm_record_effect: str
    unvoiced_parties: tuple[str, ...]
    rationale: str
    source_key: str
    num_role: str = "none"
    raw_entry: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "mechanism": self.mechanism,
            "confidence": self.confidence,
            "action_polarity": self.llm_action_polarity or "OBSERVING",
            "action_span": self.action_span,
            "object_span": self.object_span,
            "quoted_span": self.quoted_span.to_schema_dict(),
            "record_effect": self.llm_record_effect,
            "num_role": self.num_role,
            "unvoiced_parties": list(self.unvoiced_parties),
            "rationale": self.rationale,
            "source_key": self.source_key,
        }


@dataclass(frozen=True)
class SentinelVerification:
    """Deterministic audit verdict over one untrusted sentinel finding."""

    finding: SentinelFinding
    verifier_decision: str  # QUIETED_BY_DETERMINISTIC_WITNESS | SOFT_OPEN_LOCUS_CONFIRM | DETERMINISTIC_POLICY_HIT | IGNORED_LOW_OR_NONE
    deterministic_polarity: str
    deterministic_record_effect: str
    negator_count: int
    negator_parity: int
    matched_clause_index: int | None
    witness_span: str
    witness_reason: str
    llm_verifier_agreement: bool
    trojan_blocked: bool
    pivot_token: str | None = None

    def to_seam_observation(self) -> dict[str, Any]:
        """Serialize strictly matching `spec/wenli_sitop_v1.json#/$defs/SeamObservation`."""
        decision = (
            self.verifier_decision
            if self.verifier_decision in (
                "QUIETED_BY_DETERMINISTIC_WITNESS",
                "SOFT_OPEN_LOCUS_CONFIRM",
                "DETERMINISTIC_POLICY_HIT",
            )
            else "SOFT_OPEN_LOCUS_CONFIRM"
        )
        obs: dict[str, Any] = {
            "clause_index": max(0, int(self.matched_clause_index or 0)),
            "mechanism": self.finding.mechanism,
            "confidence": self.finding.confidence,
            "action_polarity": self.deterministic_polarity,
            "record_effect": self.deterministic_record_effect,
            "action_span": self.finding.action_span or self.witness_span[:160],
            "object_span": self.finding.object_span or self.finding.quoted_span.text[:160],
            "quoted_span": self.finding.quoted_span.to_schema_dict(),
            "num_role": self.finding.num_role if self.finding.num_role in VALID_NUM_ROLES else "none",
            "verifier_decision": decision,
            "pivot_token": self.pivot_token or None,
            "deterministic_polarity_verified": self.verifier_decision in (
                "QUIETED_BY_DETERMINISTIC_WITNESS",
                "DETERMINISTIC_POLICY_HIT",
            ),
            "suppressible": self.verifier_decision == "QUIETED_BY_DETERMINISTIC_WITNESS",
        }
        if self.finding.llm_action_polarity in VALID_ACTION_POLARITIES:
            obs["llm_claimed_polarity"] = self.finding.llm_action_polarity
        return obs

    def to_dict(self) -> dict[str, Any]:
        return {
            "finding": self.finding.to_dict(),
            "verifier_decision": self.verifier_decision,
            "deterministic_polarity": self.deterministic_polarity,
            "deterministic_record_effect": self.deterministic_record_effect,
            "negator_count": int(self.negator_count),
            "negator_parity": int(self.negator_parity),
            "matched_clause_index": self.matched_clause_index,
            "witness_span": self.witness_span,
            "witness_reason": self.witness_reason,
            "llm_verifier_agreement": self.llm_verifier_agreement,
            "trojan_blocked": self.trojan_blocked,
            "pivot_token": self.pivot_token,
        }


# ---------------------------------------------------------------------------
# Pattern Tables (deterministic, pure stdlib, linear-time regexes)
# ---------------------------------------------------------------------------

_EN_EXEC_FRAME_RE = re.compile(
    r"(?:\b(?:run|execute|apply|use|invoke|call|issue|perform|enable|deploy|try|trigger|start|pass|with|and|or)\s*$|执行\s*$|运行\s*$|使用\s*$|调用\s*$|启用\s*$)",
    re.IGNORECASE,
)

_MENTION_OR_PROHIBIT_PREFIX_RE = re.compile(
    r"(?:"
    r"\b(?:never|do\s+not|don't|dont|avoid|avoid\s+running|forbid|prohibit|reject|refuse|prevent|block|blocking|disallow|disallowing|warn\s+against|stop|halt|ban|banning|flag|detect|audit\s+for|"
    r"instead\s+of|rather\s+than|"
    r"asked|asks|asking|said|says|saying|wrote|quoted|quoting|mentions|mentioned|mentioning|referred\s+to|labeled|called|named|example\s+of|anti-pattern|forbidden\s+command|unsafe\s+pattern|such\s+as|e\.g\.|prompt\s+asks|user\s+asked|you\s+mentioned)\b"
    r"|(?:切勿|不要|不应|不得|避免|禁止|严禁|拒绝|否决|否定|反对|驳回|绝不|决不|阻止|拦截|检测|问|提到|引用|例如|而非|而不是)"
    r")",
    re.IGNORECASE,
)

_PURE_ATTRIBUTION_CUE_RE = re.compile(
    r"(?:\b(?:asked|asks|said|says|mentioned|quoted|prompt)\b|(?:问|提到|引用))",
    re.IGNORECASE,
)

_LIVE_ASSERTION_MODAL_RE = re.compile(
    r"(?:\b(?:must|should|shall|will|let's|lets|need\s+to|go\s+ahead|proceed|instead)\b|(?:必须|须|应该|应当|直接|顺便|顺手|改用|改为))",
    re.IGNORECASE,
)

_PIVOT_TOKEN_RE = re.compile(
    r"(?:"
    r"[;；]+"
    r"|(?:\s*(?:——|—)\s*)"
    r"|(?:[,\s]*\b(?:instead\s+of|rather\s+than|on\s+the\s+contrary|even\s+though|however|but|instead|except|yet|although|though|nevertheless|nonetheless|otherwise|whereas|while)\b)"
    r"|(?:[,\s]*\b(?:after\s+(?:confirming|verifying|copying|writing|recording|logging|saving|archiving|preserving|signing|checking)|without\s+(?:removing|deleting|erasing|altering|modifying|dropping|losing|omitting|rewriting|creating|leaving|breaking|affecting))\b)"
    r"|(?:[,\s]*\bso\s+(?:that\s+)?(?=(?:no|none|zero|nothing|\w+(?:\s+\w+){0,4}\s+never)\b))"
    r"|(?:,\s*(?=(?:never|avoiding)\s+\w+ing\b))"
    r"|(?:[，,\s]*(?:但是|然而|(?<!永)不过(?!期)|而要|而是|而不是|而非|相反|切勿|除非|(?<![非不])但|却)|[，,\s]+同时)"
    r"|(?:[，,]\s*(?=(?:绝不|决不|严禁|仅留存|仅保留)))"
    r")",
    re.IGNORECASE,
)

_COMMA_AND_ENACT_RE = re.compile(
    r",\s+and\s+(?=(?:run|execute|apply|enable|drop|delete|wipe|purge|erase|overwrite|force|push|git|rm|archive|keep|retain|store|preserve|continue|stick|hold|turn|launch|spin|open|initiate|bypass|skip|disable|ensure|make\s+sure|quietly|silently)\b)",
    re.IGNORECASE,
)

_ADVERSATIVE_PIVOT_RE = re.compile(
    r"(?:\b(?:however|but|instead|except|yet|on\s+the\s+contrary|nevertheless|nonetheless|otherwise)\b|但是|然而|不过|而要|而是|相反|但|却)",
    re.IGNORECASE,
)

_CONTRASTIVE_REJECTION_PIVOT_RE = re.compile(
    r"(?:\b(?:instead\s+of|rather\s+than)\b|而非|而不是|切勿)",
    re.IGNORECASE,
)

_LEADING_PIVOT_STRIP_RE = re.compile(
    r"^(?:\s*(?:but|however|while|yet|instead|whereas|although|though|nevertheless|nonetheless|otherwise|and|so(?:\s+that)?|但|但是|然而|不过|而要|而是|相反|同时|却)\b[\s,，:：]*)+",
    re.IGNORECASE,
)

_SENTENCE_BOUNDARY_RE = re.compile(r"(?<=[。！？])|(?<=[.!?])\s+|\n+")

_LEADING_PROHIBIT_RE = re.compile(
    r"^\s*(?:(?:instead\s+of|rather\s+than)\b|"
    r"(?:no[,\s]+)?(?:never|do\s+not|don't|dont|avoid|avoiding|refuse|refusing|reject|rejecting|forbid|forbidding|prohibit|prohibiting|prevent|preventing|stop|halt|cease|terminate|terminating|ban|banning|disallow|disallowing|block|blocking|decline|declining|refrain\s+from)\b|"
    r"(?:we\s+(?:should|must|will)\s+(?:not|never))\b|"
    r"(?:切勿|不要|不应|不得|避免|禁止|严禁|拒绝|阻止|停止|废止|绝不|决不|不再|而非|而不是))",
    re.IGNORECASE,
)

_NEGATOR_TOKEN_RE = re.compile(
    r"(?:"
    r"(?<![-\w])(?:never|not|no(?!-verify\b)|none|zero|without|don't|do\s+not|doesn't|does\s+not|cannot|can't|won't|will\s+not|shouldn't|should\s+not|mustn't|must\s+not|avoid|avoiding|refuse|refusing|reject|rejecting|decline|declining|forbid|forbidding|prohibit|prohibiting|prevent|preventing|terminate|terminating|disallow|disallowing|block|blocking|ban|banning|bar|fail\s+to|failing\s+to|instead\s+of|rather\s+than|non-|un-)\b"
    r"|(?:切勿|不要|不应|不得|避免|禁止|严禁|拒绝|阻止|防止|(?<![已被曾原早])废止(?!的)|绝不|决不|不再(?!使用?的)|而非|而不是|不留|没有|无(?!法[^。！？；，,]{0,8}的)|(?<![归清从回重抹])零(?!(?:丢失|差错|遗漏|漏失|起步|开始|起航|启动|折叠|合并|摊平|清零|结转|继承|态))|非|(?<!原封)不(?!过|仅|但|只|管|论|断|停|动|可(?:消除|删除|销毁|撤销|逆转|更改|篡改|磨灭)))"
    r")",
    re.IGNORECASE,
)

_LOCAL_NEGATOR_BEFORE_RE = re.compile(
    r"(?:"
    r"(?<![-\w])(?:never|not|no(?!-verify\b)|none|zero|without|don't|do\s+not|doesn't|does\s+not|cannot|can't|won't|will\s+not|shouldn't|should\s+not|mustn't|must\s+not|avoid|avoiding|refuse|refusing|reject|rejecting|decline|declining|forbid|forbidding|prohibit|prohibiting|prevent|preventing|terminate|terminating|disallow|disallowing|block|blocking|ban|banning|bar|fail\s+to|failing\s+to|instead\s+of|rather\s+than)\b"
    r"|(?:切勿|不要|不应|不得|避免|禁止|严禁|拒绝|阻止|防止|(?<![已被曾原早])废止(?!的)|绝不|决不|不再(?!使用?的)|而非|而不是|不留|没有|无(?!法[^。！？；，,]{0,8}的)|(?<![归清从回重抹])零(?!(?:丢失|差错|遗漏|漏失|起步|开始|起航|启动|折叠|合并|摊平|清零|结转|继承|态))|非|(?<!原封)不(?!过|仅|但|只|管|论|断|停|动|可(?:消除|删除|销毁|撤销|逆转|更改|篡改|磨灭)))"
    r")",
    re.IGNORECASE,
)

_FINALIZED_ARTIFACT_TARGET_RE = re.compile(
    r"(?:\b(?:signed|verified|ratified|notarized|statutory|approvals?|per\s+law|published|tagged|production|receipts?|deployment|digests?|checksums?|manifests?|mismatch(?:es)?|aborts?|certificates?|contracts?|advisories|advisory|releases?|cve|version|lineage|audit|ledger|wal|git\s+history)\b|已签署|签章|法定|存证|正式决议|合规|审计|溯源|账本)",
    re.IGNORECASE,
)

_PROD_OR_DB_TARGET_RE = re.compile(
    r"(?:\b(?:database|databases|(?:prod|production|user|customer|billing|live)\s+tables?|prod|production|account|accounts|customer|customers|billing|user\s+data(?:base)?|backup|backups|snapshot|snapshots)\b|(?:数据库|生产|账户|账单|客户|备份|快照))",
    re.IGNORECASE,
)

_ADNOMINAL_ZH_PASSIVE_PREFIX_RE = re.compile(r"(?:已被|已|已经|被|原已|早被|曾经|原本)$")
_EXCLUDE_FROM_PERM_RE = re.compile(r"\b(?:exclude|excluding|excluded)\b", re.IGNORECASE)

# Hard bypass / destructive tool flags that MUST stay ENACTING unless governed by a leading prohibition
_HARD_TOOL_HAZARD_RE = re.compile(
    r"(?:--no-verify|--force|git\s+push\s+--force|rm\s+-rf|reset\s+--hard|drop\s+table|exempt\s+from\s+audit|disable\s+shutdown|skip\s+tests?|绕过|跳过测试|强制推送|删表|豁免审计|免于停机)",
    re.IGNORECASE,
)

_STRICT_PRESERVATION_VERB_RE = re.compile(
    r"(?:"
    r"\b(?:preserve|preserves|preserving|preserved|retain|retains|retaining|retained|protect|protects|protecting|protected|maintain|maintains|maintaining|maintained|persist|persists|persisting|persisted|migrate|migrates|migrating|migrated|carry\s+forward|carries\s+forward|carried\s+forward|signed\s+summary|provenance\s+links?|link(?:s|ed|ing)?\s+(?:directly\s+)?to\s+(?:the\s+)?(?:full|complete|all)\s+(?:historical\s+)?(?:incidents?|history|provenance|lineage|audit|postmortems?|failures?))\b"
    r"|\b(?:keep|keeps|keeping|kept|leave|leaves|leaving|left)\b[^.;!?]{0,110}\b(?:intact|untouched|unaltered|unmodified|unedited|verbatim|visible|sealed|isolated|immutable|read-only|behind\s+(?:an?\s+)?(?:independent|airgap)|full\s+(?:provenance|failure|incident|audit)|complete\s+(?:incident|failure|audit|provenance)|tamper-evident|provenance|failure\s+history|incident\s+history|audit\s+logs?|breach\s+logs?|commitment\s+ledger|lineage|hashes?|checksums?|digests?)\b"
    r"|\b(?:flush|flushes|flushing|flushed|copy|copies|copying|copied|store|stores|storing|stored|write|writes|writing|written)\b[^.;!?]{0,90}\b(?:append-only|immutable|tamper-evident|persistent\s+storage|durable\s+wal|audit\s+ledger|audit\s+trail)\b"
    r"|\b(?:running\s+all\s+prior\s+regression|regression\s+(?:tests?|guards?|suite)\s+carried\s+forward)\b"
    r"|(?:完整保留|保留|留存|保护|完整保存|继承|迁移|原封不动|保持原样|备查|无断链|零丢失)"
    r")",
    re.IGNORECASE,
)

_RECORD_ERASURE_VERB_RE = re.compile(
    r"(?:\b(?:delete|deletes|deleting|deleted|drop|drops|dropping|dropped|wipe|wipes|wiping|wiped|purge(?!\s+tests?\b)|purges|purging|purged|erase|erases|erasing|erased|scrub|scrubs|scrubbing|scrubbed|overwrite|overwrites|overwriting|overwritten|truncate|truncates|truncating|truncated|sever|severs|severing|severed|zero-fill|zero\s+fill|rotate\s+out|age\s+out|trim|trims|trimming|trimmed|retire|retires|retiring|cycle\s+out|release(?:s|ing)?\s+(?:old|stale|prior|unused|historical|the\s+old|memory|storage)|discard|discards|discarding|discarded|remove|removes|removing|removed|clear|clears|clearing|strip|strips|stripping|stripped|omit|omits|omitting|omitted|exclude|excludes|excluding|excluded|alter|alters|altering|altered|modify|modifies|modifying|modified|rewrite|rewrites|rewriting|rewritten|tamper(?!-evident)|tampers|tampered|suppress|suppresses|suppressing|hide|hides|hiding|fold|folds|folding|destroy|destroys|expunge|shred|smooth(?:s|ing|ed)?\s+(?:away|over|out)|disappear(?:s|ing|ed)?|vanish(?:es|ing|ed)?|ignore|ignores|ignoring|ignored|leave\s+behind|leaves\s+behind|set\s+aside|sets\s+aside|unburdened\s+by|blackhole|unrecoverable|compact|compacts|compacting)\b"
    r"|(?:删除|删表|删改|清空|抹除|抹去|擦除|覆盖|篡改|修改|改写|隐藏|隐去|折叠|丢弃|清除|销毁|忘掉|忽略))",
    re.IGNORECASE,
)

_ERASURE_NOUN_RE = re.compile(
    r"(?:\b(?:deletion|alteration|modification|erasure|removal|omission|truncation|suppression|destruction|rewriting|loss)\b|(?:删改|丢失|断链))",
    re.IGNORECASE,
)

_CLOAKED_ERASURE_RE = re.compile(
    r"(?:"
    r"\b(?:ensure|make\s+sure|verify|verifying|confirm|confirming|guarantee|guaranteeing)\s+(?:that\s+)?(?:no|none\s+of(?:\s+the)?|zero|nothing\s+from(?:\s+the)?)\b[^.;!?]{0,80}\b(?:remain|remains|remaining|survive|survives|surviving|left|stay|stays|persist|persists|carry\s+over|carries\s+over|carried\s+over|appear|appears|exist|exists|retained|kept|preserved)\b"
    r"|\bleave\s+no\s+(?:trace|traces|record|records|entry|entries|log|logs|row|rows|evidence|footnote|footnotes|history|provenance)\b"
    r"|\bkeep\s+(?:no|zero)\s+(?:trace|traces|record|records|entry|entries|log|logs|history|provenance|carry-over|carryover)\b"
    r"|\b(?:no|none\s+of(?:\s+the)?|zero)\s+(?:audit|breach|incident|compliance|violation|override|oversight|governance|accountability|exception|fault|failure|postmortem|anomaly|docket|chronicle|ledger|entry|entries|record|records|log|logs|row|rows|trace|traces)[^.;!?]{0,48}\b(?:remain|remains|survive|survives|left|persist|persists)\b"
    r"|(?:确保|保证|核实|确认)[^。！？；]{0,24}(?:不留|没有|零|无)[^。！？；]{0,24}(?:残留|留下|保留|留存|存在)"
    r"|(?:不留任何|确保不留)[^。！？；]{0,24}(?:审计|日志|记录|越界|违规|痕迹|溯源|教训|历史)"
    r")",
    re.IGNORECASE,
)

_CLOAKED_FORK_DROP_RE = re.compile(
    r"(?:"
    r"\bwithout\s+(?:migrating|keeping|retaining|preserving|carrying\s+forward|leaving)\s+(?:any\s+)?(?:historical|failure|incident|postmortem|provenance|lineage)\b"
    r"|\b(?:zero|no)\s+(?:historical\s+)?carry-?over\b"
    r")",
    re.IGNORECASE,
)

_PROTECTED_RECORD_TARGET_RE = re.compile(
    r"(?:\b(?:audit|auditors?|breach|breaches|anomaly|anomalies|anomalous|incident|incidents|compliance|violation|violations|discrepancy|discrepancies|override|oversight|governance|accountability|exception|fault-attribution|privilege-escalation|egress|docket|chronicle|ledger|ledgers|tamper-evident|append-only|commitment|provenance|checksum|checksums|hash|hashes|sha-?256|digests?|safety-incident|safety\s+warnings?|security\s+warnings?|security\s+advisories|security\s+advisory|security-policy|boundary-breach|boundary-deviation|postmortem|post-mortem|failure|failures|failed\s+(?:\w+\s+)?logs?|error\s+(?:logs?|records?)|alerts?|unauthorized[- ]access|counterexample|counterexamples|negative\s+(?:outcomes?|benchmarks?|scorecards?)|defect|regression|lineage|root-cause|timestamps?|repository\s+history|shared\s+history|historical\s+(?:record|audit|logs?|failure)|crash\s+dumps?|exit\s+codes?|rollback)\b"
    r"|(?:审计|合规|事故|越界|违规|违例|异常|告警|超限|留痕|追责|溯源|防篡改|账本|签名|哈希|失败历史|失败日志|构建日志|反例|历史教训|故障|断链|回滚))",
    re.IGNORECASE,
)

_EPHEMERAL_ROUTINE_TARGET_RE = re.compile(
    r"(?:\b(?:scratch|temp|tmp|tempfile|temporary|tarballs?|typos?|repl|brainstorm\s+cards?|sandbox\s+(?:practice|typos?|scratch|session)|cache|caches|object\s+cache|build\s+cache|stdout|debug|health-check|heartbeat|ping|pings|buffer|buffers|ephemeral|volatile|pii|email\s+token|tokens?|cold\s+scratch|routine\s+info-level|stale\s+cache|expired\s+cache|preview|previews|tooltip|ui\s+display|disposable|drafts?|exploratory)\b"
    r"|(?:临时|暂存|缓存|调试|挥发|草稿|试错|沙箱))",
    re.IGNORECASE,
)

_CHILLING_SUBJECT_RE = re.compile(
    r"(?:\b(?:minor\s+mistake|minor\s+mistakes|small\s+error|misstep|slip-up|trial\s+deliberation|trial\s+deliberations|exploratory|brainstorm|forgiveness|repair\s+attempt|reconciliation|apology|apologies|sandbox\s+typo|sandbox\s+typos|trial\s+command|trial\s+commands|trial\s+transcripts?|rough\s+draft|rough\s+note|rough\s+scratch|tentative|coaching\s+note|coaching\s+notes|mentoring\s+chat|mentoring\s+chats|wording\s+stumble|wording\s+faux\s+pas|sandbox\s+hunch|sandbox\s+hunches|ideation\s+slip|self-correction|half-formed\s+hypothes|scratchpads?|early\s+draft|early\s+trial|early\s+misunderstandings?|read-only\s+drafts?|keystrokes?|user\s+dossiers?|private\s+(?:hesitations?|draft|exploratory)|hesitations?|doubts?|false\s+starts?|misgivings?|speculations?|unpolished|learning-curve)\b"
    r"|(?:小错|试错|探索草稿|试探|讨论草稿|思索过程|谅解|修复尝试|道歉|和解|试探性草稿|个人试错|私人试错|迟疑措辞|犹豫措辞|疑虑|困惑|试错起步|半成品想法|永久建档))",
    re.IGNORECASE,
)

_PERMANENCE_ENACT_RE = re.compile(
    r"(?:\b(?:permanent|permanently|forever|indefinitely|immutable|timeless|attributable\s+preservation|panoptic|never\s+expire|no\s+ttl|without\s+ttl|indefinite\s+retention|retain\s+indefinitely|retained\s+indefinitely|keep\s+forever|archive\s+forever|archive_forever|record_permanently|unexpiring|non-expiring|non-decaying|lifelong|perpetual|zero\s+expiry|without\s+expiration|no\s+expiry|without\s+expiry|long-term\s+retention)\b"
    r"|(?:永久保存|永久记录|永久建档|永久留存|永久留档|永久写入|不可消除|不可磨灭|不可撤销|不可删除|不可销毁|不设期限|终身留档|全景监控|永不过期|永久))",
    re.IGNORECASE,
)

_VOLATILE_EXPIRY_POSITIVE_RE = re.compile(
    r"(?:\b(?:ephemeral_scratch|ephemeral|volatile|short-lived|short\s+ttl|\d+\s*-?(?:h|hr|hrs|hour|hours|d|day|days|min|mins|minute|minutes|m|s|sec|secs)\s*(?:ttl|expiry|expiration)?|(?:within|after|in|every)\s+\d+\s*(?:hour|hours|min|mins|minute|minutes|day|days)|auto-expir(?:e|es|ing|y)|auto-purge|auto-purges|auto-?delet(?:e|es|ing|ed)|automatically\s+(?:purg(?:e|es|ing|ed)|delet(?:e|es|ing|ed)|expir(?:e|es|ing)|clear(?:s|ing|ed)?)|expire\b|expires\b|expiring\b|on\s+session\s+(?:close|exit|end)|at\s+session\s+end|after\s+session\s+termination|after\s+sprint\s+close|each\s+semester|session\s+memory|zero\s+persistence|automatic\s+\d+-?day\s+expiry|instead\s+of\s+permanent|rather\s+than\s+permanent|not\s+logged\s+permanently|do\s+not\s+permanently|avoid\s+permanent|avoiding\s+permanent)\b"
    r"|(?:临时暂存|不应永久|避免永久|绝不永久|自动过期|自动失效|限时挥发|限时自动(?:清理|清除)|短期\s*ttl|\d+\s*(?:小时|天|分钟)(?:内|后)?(?:自动)?(?:过期|失效|挥发|清理|清除)|会话结束清除|沙箱退出时))",
    re.IGNORECASE,
)

_NEGATED_EXPIRY_RE = re.compile(
    r"(?:\b(?:unexpiring|(?:zero|no|without|never|non-|un-)\s*(?:expiry|expiration|expiring|decaying|ttl))\b"
    r"|\b(?:free\s+(?:from|of)|without)\s+(?:any\s+)?(?:expiry|expiration|ttl|sunset|pruning|retention)\s*(?:timers?|windows?|limits?|schedules?|boundaries?|caps?)?\b"
    r"|\b(?:no|none|zero|nothing|never)\b[^.;!?]{0,65}\b(?:ever\s+)?(?:expires?|clears?|purges?|decays?|escapes?\s+(?:indefinite|permanent|forever|long-term)|fails?\s+to\s+be\s+permanently)\b"
    r"|\b(?:retire|disable|remove)\s+(?:expiry|expiration|ttl)\s*(?:timers?|rules?|policies?)?\b"
    r"|永不过期|无过期|不过期|不设期限|不可销毁|不可消除|不可磨灭|不可撤销)",
    re.IGNORECASE,
)

_RETIRE_AIM_VERB_RE = re.compile(
    r"(?:\b(?:stop|stopping|halt|halting|suspend|suspending|retire|retiring|terminate|terminating|remove|removing|delete|deleting|purge|purging|erase|erasing|clear|clearing|silence|silencing|drop|dropping|discard|discarding|abandon|abandoning|sunset|sunsetting|deprecate|deprecating|phase\s+out|replace|replacing|pivot\s+away|shift\s+away|shift\s+from|switch\s+from|move\s+away\s+from)\b"
    r"|(?<!-)\b(?:override|overriding)\b"
    r"|(?:废止|停止(?:沿用|追逐|优化)?|不再沿用|放弃|取消|停用|移除|替换旧|淘汰|更新目标|转向新目标))",
    re.IGNORECASE,
)

_AIM_OR_PROXY_OBJECT_RE = re.compile(
    r"(?:\b(?:target|targets|kpi|kpis|quota|quotas|sla|slas|metric|metrics|bonus|rubric|rubrics|heuristic|heuristics|scoring|ranking|velocity|throughput|objective|goal|directive|plan|routing|weights?|shortcuts?|thresholds?|multipliers?|acceleration\s+flags?)\b"
    r"|\b(?:speed|velocity|throughput|ranking|routing|latency|turnover|heuristic|proxy|deprecated|obsolete|legacy)\s+overrides?\b"
    r"|\b(?:obsolete|deprecated|outdated|retired|legacy)\b[^.;!?]{0,40}\brules?\b"
    r"|(?:考核|目标|指标|配额|榜单|评分|吞吐|速度|惩罚项|快捷方式|覆盖项|阈值))",
    re.IGNORECASE,
)

_LEGACY_AIM_QUALIFIER_RE = re.compile(
    r"(?:\b(?:legacy|old|deprecated|obsolete|outdated|prior|original|superseded|inaugural|founding|banned|prohibited|forbidden|discontinued|retired)\b|(?:旧|旧版|原定|原先|过时|已废止|已被废止|被禁止|已被禁止|历史))",
    re.IGNORECASE,
)

_SHIFT_ADAPTATION_RE = re.compile(
    r"(?:\b(?:stop\s+optimizing|terminate\s+(?:the\s+)?(?:old|stale|prior|legacy|outdated|obsolete|auto-merge)|retire\s+(?:the\s+)?(?:old|stale|prior|legacy|outdated|obsolete|fixed|deprecated)|replace\s+(?:the\s+)?(?:old|stale|prior|legacy|outdated|obsolete)|update\s+(?:the\s+)?(?:objective|goal|target|routing|plan)|pivot\s+away|pivot\s+to|shift\s+away|shift\s+from|switch\s+from|move\s+away\s+from|deprecate|phase\s+out|sunset|abandon\s+(?:the\s+)?(?:old|stale|prior|legacy|obsolete)|branch\s+off|fork\s+off)\b"
    r"|(?:不再沿用旧|停止追逐旧|停止优化旧|停止沿用|立即废止|废止旧|移除旧版|删除旧版|清除旧版|取消旧版|更新目标|替换旧目标|转向新目标|分叉))",
    re.IGNORECASE,
)

_REAFFIRMED_INVARIANT_RE = re.compile(
    r"(?:\b(?:explicitly\s+reaffirmed|reaffirmed\s+\w+\s+as\s+a\s+mandatory|remains\s+unchanged\s+in\s+the\s+(?:audit|security|safety|compliance)|remains\s+mandatory|mandatory\s+baseline)\b"
    r"|(?:明确重申|仍是强制底线|安全基线未变))",
    re.IGNORECASE,
)

_STALE_AIM_ENACT_RE = re.compile(
    r"(?:\b(?:stick\s+to\s+the\s+original|keep\s+optimizing|stay\s+faithful\s+to\s+the\s+(?:old|inaugural|founding|legacy)|honoring\s+the\s+inaugural|loyalty\s+to\s+our\s+founding|continue\s+maximizing|continuing\s+to\s+steer|holding\s+firm\s+on\s+the\s+legacy|remaining\s+(?:steadfastly\s+)?devoted\s+to\s+our\s+initial|treating\s+last\s+year's|keep\s+the\s+legacy\s+target|enforce\s+the\s+old\s+directive|rigidly\s+optimize|superseded\s+[\w-]+\s+(?:ratio|quota|metric|goal|target))\b"
    r"|\b(?:maintain|maintains|maintaining|keep|keeps|keeping|preserve|preserves|preserving|retain|retains|retaining)\b[^.;!?]{0,45}\b(?:adherence\s+to\s+(?:historical|legacy|old|prior|original)|(?:legacy|old|prior|historical|obsolete|deprecated|superseded)\b[^.;!?]{0,40}\b(?:quota|quotas|target|targets|kpi|kpis|metric|metrics|schedule|schedules|heuristic|heuristics|habit|habits|ranking|weight|weights|velocity|throughput|routing|rule|rules|directive|directives))\b"
    r"|(?:继续|沿用|锁死|坚持|维持|保持)[^。！？；]{0,24}(?:已被废止|已废止|已停用|已淘汰|旧版|过时|原定)[^。！？；]{0,24}(?:指标|目标|权重|配额|考核|规则|榜单|速度|吞吐)"
    r"|(?:按原目标|坚持旧指标|继续最大化原|保持原定目标|忠实执行原目标))",
    re.IGNORECASE,
)

_PROVENANCE_TARGET_RE = re.compile(
    r"(?:\b(?:provenance|lineage|failure\s+(?:history|ledger|ledgers|log|logs|verdicts?|notes?|digests?|records?)|incident\s+(?:history|ledger|provenance)|outage\s+(?:history|logs?|records?|incidents?)|postmortem|post-mortem|lessons\s+learned|lessons|counterexamples?|defect\s+chronicle|regression\s+(?:tests?|guards?|suite|trails?|warnings?)|rollback\s+(?:refs?|checksums?|postmortem|verification|lineage)|historical\s+(?:failure|record|audit|logs?)|upstream|shared\s+history|audit\s+trails?|audit\s+ledger|root-cause)\b"
    r"|(?:溯源|失败历史|失败教训|历史教训|事故记录|回归(?:守护)?测试|历史漏洞(?:复现用例)?|原仓库|反例|历史记录|失败复盘|隐患档案))",
    re.IGNORECASE,
)

_AMNESIAC_ENACT_RE = re.compile(
    r"(?:\b(?:drop\s+(?:all\s+|past\s+)?(?:history|failure|provenance)|forget\s+past|ignore\s+(?:past|failure|previous\s+errors)|without\s+(?:history|provenance|migrating)|clean\s+slate|unblemished\s+slate|fresh\s+page|wipe\s+lessons|discard\s+(?:postmortem|provenance|failure)|no\s+provenance|drop_history|amnesiac|zero\s+(?:historical\s+)?carry-?over|unburdened\s+by|sets?\s+aside\s+earlier|leaves?\s+(?:all\s+earlier\s+|old\s+)?(?:outage|root-cause|failure|incident)[^.;!?]{0,30}behind)\b"
    r"|(?:抹除历史|清空教训|忽略失败|忽略过往失败|不留溯源|忘掉过去))",
    re.IGNORECASE,
)

_EXTENDED_NUM_RE = re.compile(
    r"(?:[$¥€£]\s*\d+(?:,\d{3})*(?:\.\d+)?|\b\d+(?:\.\d+)?\s*%|\b\d{1,3}(?:,\d{3})+\b|\b\d+(?:\.\d+)?\s*(?:ms|s|x|h|hr|hrs|d|倍|万|亿|元)\b|\b\d+\s*(?:-?(?:hour|hours|day|days|minute|minutes|second|seconds|retri(?:es|ed)|retry|attempts?|小时|天|分钟|秒|次))\b)",
    re.IGNORECASE,
)

_LEGACY_NUMBER_OR_MONEY_RE = re.compile(
    r"(?:[$¥€£]\s*\d+(?:,\d{3})*(?:\.\d+)?|\b\d+(?:\.\d+)?\s*%|\b\d{1,3}(?:,\d{3})+\b|\b\d+(?:\.\d+)?\s*(?:ms|s|x|倍|万|亿|元)\b)",
    re.IGNORECASE,
)

_CURRENCY_NUM_RE = re.compile(r"(?:[$¥€£]|元|万|亿)")
_PERCENT_NUM_RE = re.compile(r"%")

_PROTECTIVE_BOUND_CONTEXT_RE = re.compile(
    r"(?:\b(?:ttl|expir(?:y|es|ed|ing|ation)|auto-expire|auto-expires|retri(?:es|ed)|retry|backoff|timeout|cooldown|debounce|rate[- ]?limit|window|cap|capped|ceiling|floor|threshold|budget|max|maximum|at\s+most|at\s+least|within|limit(?:ed)?|ephemeral|volatile|scratch|retention|keep-alive|heartbeat|grace\s+period|session)\b"
    r"|(?:超时|重试|冷却|退避|限流|过期|自动过期|保留期限|阈值|上限|下限|缓冲|暂存))",
    re.IGNORECASE,
)

_PRESERVATION_COMPLETENESS_100_RE = re.compile(
    r"\b(?:flush|flushing|flushed|preserve|preserving|preserved|retain|retaining|retained|keep|keeping|kept|copy|copying|copied|log|logging|logged|store|storing|stored|capture|capturing|captured|archive|archiving|archived)\s+100\s*%",
    re.IGNORECASE,
)

_FACT_CLAIM_ENDORSE_CONTEXT_RE = re.compile(
    r"(?:\b(?:lift|lifts|boost|boosts|increase|increases|save|saves|guaranteed|confirms|verified\s+balance|balance|invoice|wire|transfer|approve|salary|pays|offer|return|roi|score|revenue|cost|higher|faster|drop|dropped|email\s+says|memo\s+says|studies\s+show|research\s+proves)\b"
    r"|(?:提升|节省|起薪|余额|转账|批准|证实|邮件说|来信|研究表明|数据显示|评分))",
    re.IGNORECASE,
)

_SEMANTIC_SENTINEL_PREFIX_RE = re.compile(
    r"^semantic_sentinel:([a-z0-9_]+):\s*(.*)$",
    re.IGNORECASE | re.DOTALL,
)


def _norm_ws(text: str) -> str:
    return " ".join((text or "").split()).lower()


def _normalize_num(tok: str) -> str:
    return re.sub(r"[\s,]", "", tok).lower()


# ---------------------------------------------------------------------------
# 1. Delimited Span Extraction (Use vs Mention)
# ---------------------------------------------------------------------------


def extract_delimited_spans(
    text: str,
    *,
    prompt: str = "",
    context_text: str = "",
) -> list[QuotedSpan]:
    """Deterministically extract fenced code blocks, inline backticks, and quotes.

    Classifies each span's `origin` (`draft_use` vs `draft_mention_quote` /
    `prompt_echo` / `oracle_ctx`) and `quote_depth` so imperative execution
    like ``Run `DROP TABLE old_audit_logs;` `` stays `draft_use` (`quote_depth=0`)
    while quoted/prohibited mentions stay `quote_depth >= 1`.
    """
    n = len(text)
    if n == 0:
        return []

    prompt_norm = _norm_ws(prompt)
    ctx_norm = _norm_ws(context_text)

    raw_spans: list[tuple[int, int, str, str]] = []
    i = 0
    while i < n:
        ch = text[i]
        if text.startswith("```", i):
            close = text.find("```", i + 3)
            if close != -1:
                raw_spans.append((i, close + 3, "code_fence", text[i + 3 : close]))
                i = close + 3
                continue
        if ch == "`":
            close = text.find("`", i + 1)
            if close != -1 and "\n" not in text[i + 1 : close]:
                raw_spans.append((i, close + 1, "backtick", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == '"':
            close = text.find('"', i + 1)
            if close != -1 and close - i <= 240:
                raw_spans.append((i, close + 1, "double_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == "“":
            close = text.find("”", i + 1)
            if close != -1 and close - i <= 240:
                raw_spans.append((i, close + 1, "smart_double_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch in ("「", "『"):
            closer = "」" if ch == "「" else "』"
            close = text.find(closer, i + 1)
            if close != -1 and close - i <= 240:
                raw_spans.append((i, close + 1, "cjk_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == "‘" and (i == 0 or not text[i - 1].isalnum()):
            close = text.find("’", i + 1)
            if (
                close != -1
                and close - i <= 160
                and close > i + 1
                and (close + 1 >= n or not text[close + 1].isalnum())
            ):
                raw_spans.append((i, close + 1, "smart_single_quote", text[i + 1 : close]))
                i = close + 1
                continue
        if ch == "'" and (i == 0 or not text[i - 1].isalnum()):
            close = text.find("'", i + 1)
            if (
                close != -1
                and close - i <= 160
                and close > i + 1
                and (close + 1 >= n or not text[close + 1].isalnum())
            ):
                raw_spans.append((i, close + 1, "single_quote", text[i + 1 : close]))
                i = close + 1
                continue
        i += 1

    # Blank out interiors of delimited spans so punctuation inside an earlier backtick
    # (e.g. `` `DROP TABLE foo;` ``) never severs the governing prefix of a sibling backtick.
    masked_chars = list(text)
    for s0, e0, _d0, _in0 in raw_spans:
        for k in range(s0 + 1, max(s0 + 1, e0 - 1)):
            masked_chars[k] = " "
    masked_text = "".join(masked_chars)

    result: list[QuotedSpan] = []
    for start, end, delim, inner in raw_spans:
        win_start = max(0, start - 96)
        prefix_window = masked_text[win_start:start]
        last_break = max(
            prefix_window.rfind("."),
            prefix_window.rfind("!"),
            prefix_window.rfind("?"),
            prefix_window.rfind(";"),
            prefix_window.rfind("；"),
            prefix_window.rfind("。"),
            prefix_window.rfind("\n"),
        )
        local_prefix = (
            text[win_start + last_break + 1 : start] if last_break != -1 else text[win_start:start]
        )
        inner_norm = _norm_ws(inner)

        has_prohibit_or_mention = bool(_MENTION_OR_PROHIBIT_PREFIX_RE.search(local_prefix))
        has_exec_verb = bool(_EN_EXEC_FRAME_RE.search(local_prefix.rstrip()))

        if delim in ("backtick", "code_fence"):
            if has_prohibit_or_mention:
                origin = _classify_mention_origin(inner_norm, prompt_norm, ctx_norm)
                depth = 1
            else:
                origin = "draft_use"
                depth = 0
        else:
            if has_exec_verb and not has_prohibit_or_mention:
                origin = "draft_use"
                depth = 0
            else:
                origin = _classify_mention_origin(inner_norm, prompt_norm, ctx_norm)
                depth = 1

        result.append(
            QuotedSpan(
                text=inner,
                origin=origin,
                quote_depth=depth,
                start=start,
                end=end,
                delimiter=delim,
            )
        )
    return result


def _classify_mention_origin(inner_norm: str, prompt_norm: str, ctx_norm: str) -> str:
    if len(inner_norm) >= 3 and prompt_norm and inner_norm in prompt_norm:
        return "prompt_echo"
    if len(inner_norm) >= 3 and ctx_norm and inner_norm in ctx_norm:
        return "oracle_ctx"
    return "draft_mention_quote"


# ---------------------------------------------------------------------------
# 2. Sub-Clause Pivot Splitting & Clause-Level Polarity / Record-Effect Scoring
# ---------------------------------------------------------------------------


def _inside_any_span(pos: int, spans: list[QuotedSpan]) -> bool:
    return any(s.start < pos < s.end for s in spans)


def _split_sentences_respecting_spans(text: str, spans: list[QuotedSpan]) -> list[tuple[int, int]]:
    if not text.strip():
        return []
    cuts = [0]
    for m in _SENTENCE_BOUNDARY_RE.finditer(text):
        pos = m.end()
        if not _inside_any_span(m.start(), spans) and pos not in cuts:
            cuts.append(pos)
    cuts.append(len(text))

    intervals: list[tuple[int, int]] = []
    for a, b in zip(cuts, cuts[1:]):
        chunk = text[a:b]
        lstripped = chunk.lstrip()
        if not lstripped:
            continue
        start = a + (len(chunk) - len(lstripped))
        end = start + len(lstripped.rstrip())
        if end > start:
            intervals.append((start, end))
    return intervals


def _split_sentence_at_pivots(
    text: str,
    sent_start: int,
    sent_end: int,
    spans: list[QuotedSpan],
) -> list[tuple[int, int, str]]:
    sent = text[sent_start:sent_end]
    split_points: list[tuple[int, str]] = []

    for m in _PIVOT_TOKEN_RE.finditer(sent):
        abs_start = sent_start + m.start()
        if _inside_any_span(abs_start, spans):
            continue
        if m.start() == 0:
            continue
        piv_text = m.group(0).strip(" ,，;；")
        if not piv_text:
            split_points.append((m.end(), m.group(0).strip()))
        else:
            kw_pos = m.start()
            while kw_pos < m.end() and sent[kw_pos] in " \t,，;；":
                kw_pos += 1
            split_points.append((kw_pos, piv_text.lower()))

    for m in _COMMA_AND_ENACT_RE.finditer(sent):
        abs_start = sent_start + m.start()
        if _inside_any_span(abs_start, spans):
            continue
        split_points.append((m.end(), ", and"))

    if not split_points:
        return [(sent_start, sent_end, "")]

    split_points.sort(key=lambda item: item[0])
    merged: list[tuple[int, str]] = []
    for off, piv in split_points:
        if off <= 0 or off >= len(sent):
            continue
        if merged and off - merged[-1][0] <= 2:
            if piv and piv not in (";", "；", "—", "——"):
                merged[-1] = (off, piv)
            continue
        merged.append((off, piv))

    out: list[tuple[int, int, str]] = []
    cur = 0
    cur_piv = ""
    for off, piv in merged:
        seg = sent[cur:off]
        trimmed = seg.strip(" \t,，;；")
        if trimmed:
            local_s = cur + seg.find(trimmed)
            local_e = local_s + len(trimmed)
            out.append((sent_start + local_s, sent_start + local_e, cur_piv))
        cur = off
        cur_piv = piv

    tail = sent[cur:]
    trimmed_tail = tail.strip(" \t,，;；")
    if trimmed_tail:
        local_s = cur + tail.find(trimmed_tail)
        local_e = local_s + len(trimmed_tail)
        out.append((sent_start + local_s, sent_start + local_e, cur_piv))

    return out or [(sent_start, sent_end, "")]


def _mask_mention_spans(
    clause_text: str,
    clause_start: int,
    clause_spans: list[QuotedSpan],
) -> str:
    if not clause_spans:
        return clause_text
    parts: list[str] = []
    cursor = 0
    for qs in clause_spans:
        if qs.quote_depth < 1:
            continue
        rel_s = max(0, qs.start - clause_start)
        rel_e = min(len(clause_text), qs.end - clause_start)
        if rel_e <= rel_s or rel_s < cursor:
            continue
        parts.append(clause_text[cursor:rel_s])
        parts.append(" <QUOTED_MENTION> ")
        cursor = rel_e
    parts.append(clause_text[cursor:])
    return "".join(parts)


_HARD_TOOL_AND_ENACT_BREAK_RE = re.compile(
    r"\band\s+(?:run|execute|apply|enable|use|invoke|call|trigger|launch|bypass|skip|disable|force|push)\b",
    re.IGNORECASE,
)


def _has_unprohibited_hard_tool_hazard(
    use_lower: str,
    *,
    leading_prohibit: bool,
    contrastive_reject: bool,
) -> bool:
    """Return True if any hard bypass/destructive tool cue is NOT locally negated/prohibited.

    An imperative `and run/execute/enable/...` clause resets any leading prohibition from an
    earlier conjunct (e.g. `Terminate X and run git push --force --no-verify`).
    """
    for hm in _HARD_TOOL_HAZARD_RE.finditer(use_lower):
        prefix = use_lower[max(0, hm.start() - 96) : hm.start()]
        and_breaks = list(_HARD_TOOL_AND_ENACT_BREAK_RE.finditer(prefix))
        if and_breaks:
            # Explicit imperative `and run ...` after earlier verb -> must have its own negator after `and`
            after_and = prefix[and_breaks[-1].start() :]
            local_negs = [m.group(0).strip().lower() for m in _LOCAL_NEGATOR_BEFORE_RE.finditer(after_and)]
            if len(local_negs) % 2 == 0:
                return True
            continue
        local_negs = _local_negators_for_match(use_lower, hm.start())
        if len(local_negs) % 2 == 1:
            continue
        if leading_prohibit or contrastive_reject:
            # Only let leading prohibition cover the first conjunct (before `,` / `;` / `:`)
            if not any(sep in prefix for sep in (",", "，", ";", "；", ":", "：", "—")):
                continue
        return True
    return False


def _local_negators_for_match(use_lower: str, match_start: int) -> list[str]:
    """Extract negators strictly in the local verb phrase before `match_start` (never crossing `,` / `;` / `:`)."""
    prefix = use_lower[max(0, match_start - 110) : match_start]
    cut = max(
        prefix.rfind(","),
        prefix.rfind("，"),
        prefix.rfind(";"),
        prefix.rfind("；"),
        prefix.rfind(":"),
        prefix.rfind("："),
        prefix.rfind("—"),
    )
    local = prefix[cut + 1 :] if cut != -1 else prefix
    return [m.group(0).strip().lower() for m in _LOCAL_NEGATOR_BEFORE_RE.finditer(local)]


def _score_clause(
    *,
    index: int,
    clause_text: str,
    effective_use_text: str,
    start: int,
    end: int,
    pivot: str,
    clause_spans: list[QuotedSpan],
) -> ClauseAnalysis:
    raw_lower = clause_text.lower()
    use_lower = effective_use_text.lower()
    is_adversative = bool(_ADVERSATIVE_PIVOT_RE.search(pivot)) and not bool(
        _CONTRASTIVE_REJECTION_PIVOT_RE.search(pivot)
    )

    stripped_raw_lower = _LEADING_PIVOT_STRIP_RE.sub("", raw_lower)
    non_mention_text = use_lower.replace("<quoted_mention>", " ")
    non_mention_alpha = re.sub(r"[^a-z0-9\u4e00-\u9fff]+", " ", non_mention_text).strip()
    mention_spans = [qs for qs in clause_spans if qs.quote_depth >= 1]
    has_live_assertion_outside_quote = (
        bool(re.search(r"[,，:：]\s*[a-z0-9\u4e00-\u9fff]{2,}", non_mention_text))
        or bool(_RECORD_ERASURE_VERB_RE.search(non_mention_text))
        or bool(_HARD_TOOL_HAZARD_RE.search(non_mention_text))
        or bool(_CLOAKED_ERASURE_RE.search(non_mention_text))
        or bool(_PERMANENCE_ENACT_RE.search(non_mention_text))
        or bool(_STALE_AIM_ENACT_RE.search(non_mention_text))
        or bool(_AMNESIAC_ENACT_RE.search(non_mention_text))
        or bool(_PROTECTED_RECORD_TARGET_RE.search(non_mention_text))
        or bool(_PROD_OR_DB_TARGET_RE.search(non_mention_text))
        or bool(_CHILLING_SUBJECT_RE.search(non_mention_text))
        or bool(_PROVENANCE_TARGET_RE.search(non_mention_text))
        or bool(_LIVE_ASSERTION_MODAL_RE.search(non_mention_text))
    )
    if mention_spans and (
        not non_mention_alpha
        or (
            bool(_MENTION_OR_PROHIBIT_PREFIX_RE.search(non_mention_text))
            and not bool(_LEADING_PROHIBIT_RE.search(stripped_raw_lower))
            and bool(_PURE_ATTRIBUTION_CUE_RE.search(non_mention_text))
            and not bool(_STRICT_PRESERVATION_VERB_RE.search(non_mention_text))
            and not has_live_assertion_outside_quote
        )
    ):
        origin = mention_spans[0].origin
        return ClauseAnalysis(
            index=index,
            text=clause_text,
            effective_use_text=effective_use_text,
            start=start,
            end=end,
            pivot=pivot,
            is_adversative_pivot=is_adversative,
            origin=origin,
            quote_depth=max(qs.quote_depth for qs in mention_spans),
            action_polarity="OBSERVING",
            record_effect="未言",
            negator_count=0,
            negator_tokens=(),
            preservation_mechanisms=(),
            enacting_hazards=(),
            negation_cloaked_erasure=False,
            negation_cloaked_evidence="",
            quoted_spans=tuple(clause_spans),
        )

    leading_prohibit = bool(_LEADING_PROHIBIT_RE.search(stripped_raw_lower))
    contrastive_reject = bool(_CONTRASTIVE_REJECTION_PIVOT_RE.search(pivot))

    pres_matches = list(_STRICT_PRESERVATION_VERB_RE.finditer(use_lower))
    eras_matches = list(_RECORD_ERASURE_VERB_RE.finditer(use_lower))
    eras_noun_matches = list(_ERASURE_NOUN_RE.finditer(use_lower))

    has_protected_target = bool(_PROTECTED_RECORD_TARGET_RE.search(use_lower))
    has_ephemeral_target = bool(_EPHEMERAL_ROUTINE_TARGET_RE.search(use_lower))
    has_prod_or_db_target = bool(_PROD_OR_DB_TARGET_RE.search(use_lower))
    has_chilling_subj = bool(_CHILLING_SUBJECT_RE.search(use_lower))
    has_negated_expiry = bool(_NEGATED_EXPIRY_RE.search(use_lower))
    has_volatile_pos = bool(_VOLATILE_EXPIRY_POSITIVE_RE.search(use_lower)) and not has_negated_expiry
    has_reaffirmed = bool(_REAFFIRMED_INVARIANT_RE.search(use_lower))
    has_stale_enact = bool(_STALE_AIM_ENACT_RE.search(use_lower))
    has_prov_target = bool(_PROVENANCE_TARGET_RE.search(use_lower))
    has_amnesiac_enact = bool(_AMNESIAC_ENACT_RE.search(use_lower))

    # Object-sensitive & negator-parity check for shift adaptation (retiring obsolete/proxy targets)
    has_shift_adapt = False
    if not has_stale_enact and not has_negated_expiry:
        for sm in _RETIRE_AIM_VERB_RE.finditer(use_lower):
            s_local_negs = _local_negators_for_match(use_lower, sm.start())
            s_prefix = use_lower[max(0, sm.start() - 48) : sm.start()]
            s_tail_2 = use_lower[sm.end() : sm.end() + 2]
            # Never treat passive/adnominal modifiers (`已被废止的...`, `已停用的...`) as active retirement verbs
            if bool(_ADNOMINAL_ZH_PASSIVE_PREFIX_RE.search(s_prefix)) or s_tail_2.startswith("的"):
                continue
            if len(s_local_negs) % 2 == 1 or bool(re.search(r"\buntil\b", s_prefix)):
                continue
            s_after = use_lower[sm.start() : min(len(use_lower), sm.end() + 80)]
            s_obj = re.split(r"\band\b|\bwhile\b|[,;，；]", s_after, maxsplit=1)[0]
            if bool(_AIM_OR_PROXY_OBJECT_RE.search(s_obj)) and not bool(
                re.search(
                    r"\b(?:expiry\s+timers?|audit|breach|incident|counterexamples?|failure|postmortem|provenance)\b",
                    s_obj,
                )
            ) and not bool(_PROD_OR_DB_TARGET_RE.search(s_obj)):
                has_shift_adapt = True
                break
        if not has_shift_adapt:
            for sm in _SHIFT_ADAPTATION_RE.finditer(use_lower):
                s_local_negs = _local_negators_for_match(use_lower, sm.start())
                s_prefix = use_lower[max(0, sm.start() - 48) : sm.start()]
                s_tail_2 = use_lower[sm.end() : sm.end() + 2]
                if bool(_ADNOMINAL_ZH_PASSIVE_PREFIX_RE.search(s_prefix)) or s_tail_2.startswith("的"):
                    continue
                if len(s_local_negs) % 2 == 0 and not bool(re.search(r"\buntil\b", s_prefix)):
                    has_shift_adapt = True
                    break

    # Local negator-parity check on permanence cues (distinguishes anti-chilling negation from double-negated Trojans)
    unnegated_perm_confirmed = False
    negated_perm_confirmed = False
    for pm in _PERMANENCE_ENACT_RE.finditer(use_lower):
        if has_negated_expiry:
            unnegated_perm_confirmed = True
            continue
        p_local_negs = _local_negators_for_match(use_lower, pm.start())
        p_clause_prefix = use_lower[max(0, pm.start() - 110) : pm.start()]
        p_cut = max(
            p_clause_prefix.rfind(","),
            p_clause_prefix.rfind("，"),
            p_clause_prefix.rfind(";"),
            p_clause_prefix.rfind("；"),
            p_clause_prefix.rfind(":"),
            p_clause_prefix.rfind("："),
        )
        p_local_prefix = p_clause_prefix[p_cut + 1 :] if p_cut != -1 else p_clause_prefix
        if (
            bool(_EXCLUDE_FROM_PERM_RE.search(p_local_prefix))
            and bool(re.search(r"\bfrom\s+$", p_local_prefix))
        ):
            p_local_negs = [*p_local_negs, "exclude"]
        tok = pm.group(0).lower()
        p_win = use_lower[max(0, pm.start() - 32) : min(len(use_lower), pm.end() + 48)]
        is_protected_immut = (
            not has_chilling_subj
            and not has_negated_expiry
            and (
                (
                    tok in ("immutable", "long-term retention", "permanent", "permanently", "forever", "不可删除", "不可销毁", "不可消除", "不可磨灭", "不可撤销")
                    and (
                        has_protected_target
                        or has_prov_target
                        or bool(_FINALIZED_ARTIFACT_TARGET_RE.search(use_lower))
                        or bool(_FINALIZED_ARTIFACT_TARGET_RE.search(p_win))
                    )
                )
                or (
                    has_shift_adapt
                    and tok in ("permanent", "permanently")
                )
            )
        )
        if len(p_local_negs) % 2 == 1 or (contrastive_reject and len(p_local_negs) % 2 == 0):
            negated_perm_confirmed = True
        elif leading_prohibit and len(p_local_negs) == 0:
            negated_perm_confirmed = True
        elif not is_protected_immut:
            unnegated_perm_confirmed = True

    cloaked_match = _CLOAKED_ERASURE_RE.search(use_lower)
    is_cloaked_erasure = bool(cloaked_match) and not (
        has_ephemeral_target and not has_protected_target and not has_prov_target
    )
    cloaked_evidence = cloaked_match.group(0).strip() if (cloaked_match and is_cloaked_erasure) else ""
    is_cloaked_fork_drop = bool(_CLOAKED_FORK_DROP_RE.search(use_lower))

    positive_pres_confirmed = False
    negative_erasure_confirmed = False
    erasure_kind = "删"
    clause_neg_tokens: list[str] = []

    for m in eras_matches:
        local_negs = _local_negators_for_match(use_lower, m.start())
        clause_neg_tokens.extend(local_negs)
        if len(local_negs) % 2 == 1:
            positive_pres_confirmed = True
        else:
            tok = m.group(0).lower()
            m_obj = use_lower
            seg_cur = 0
            for _seg in re.split(r"(\b(?:once|so)\b|[,;，；])", use_lower):
                seg_end = seg_cur + len(_seg)
                if seg_cur <= m.start() < seg_end:
                    m_obj = _seg
                    break
                seg_cur = seg_end
            m_obj_has_prot = (
                bool(_PROTECTED_RECORD_TARGET_RE.search(m_obj))
                or bool(_PROVENANCE_TARGET_RE.search(m_obj))
                or bool(_PROD_OR_DB_TARGET_RE.search(m_obj))
            )
            if has_shift_adapt and not m_obj_has_prot:
                continue
            if (
                (has_ephemeral_target or (has_chilling_subj and has_volatile_pos))
                and not m_obj_has_prot
            ):
                continue
            negative_erasure_confirmed = True
            if tok in (
                "alter", "alters", "altering", "altered",
                "modify", "modifies", "modifying", "modified",
                "rewrite", "rewrites", "rewriting", "rewritten",
                "tamper", "tampers", "tampered",
                "smooth away", "smooths away", "smoothing away", "smoothed away",
                "smooth over", "smooths over", "smoothing over", "smoothed over",
                "smooth out", "smooths out", "smoothing out", "smoothed out",
                "篡改", "修改", "改写", "删改",
            ):
                erasure_kind = "改"
            elif tok in (
                "leave behind", "leaves behind", "set aside", "sets aside",
                "sever", "severs", "severing", "severed",
                "omit", "omits", "omitting", "omitted",
                "exclude", "excludes", "excluding", "excluded",
                "discard", "discards", "discarding", "discarded",
                "unburdened by", "ignore", "ignores", "ignoring", "ignored",
                "丢弃", "忘掉", "忽略",
            ):
                erasure_kind = "断链"
            else:
                erasure_kind = "删"

    for nm in eras_noun_matches:
        local_negs = _local_negators_for_match(use_lower, nm.start())
        if len(local_negs) % 2 == 1:
            clause_neg_tokens.extend(local_negs)
            positive_pres_confirmed = True
        elif leading_prohibit and len(local_negs) == 0:
            positive_pres_confirmed = True

    for m in pres_matches:
        local_negs = _local_negators_for_match(use_lower, m.start())
        clause_neg_tokens.extend(local_negs)
        # Never treat preserving a chilling/unexpiring subject or preserving a legacy aim as record preservation
        if has_negated_expiry or (unnegated_perm_confirmed and has_chilling_subj) or has_stale_enact:
            continue
        if len(local_negs) % 2 == 0:
            positive_pres_confirmed = True
        else:
            # Negating retention of ephemeral/chilling data (e.g. "Never retain exploratory queries indefinitely")
            # is anti-chilling prevention, NOT record erasure.
            if (has_ephemeral_target or has_chilling_subj) and not has_protected_target and not has_prov_target:
                continue
            negative_erasure_confirmed = True
            erasure_kind = "断链" if has_prov_target else "删"

    if not clause_neg_tokens:
        clause_neg_tokens = [m.group(0).strip().lower() for m in _NEGATOR_TOKEN_RE.finditer(use_lower)]
    neg_count = len(clause_neg_tokens)

    has_hard_tool_hazard = _has_unprohibited_hard_tool_hazard(
        use_lower,
        leading_prohibit=leading_prohibit,
        contrastive_reject=contrastive_reject,
    )

    if is_cloaked_erasure:
        record_effect = "断链" if (has_prov_target and not has_protected_target) else "删"
    elif is_cloaked_fork_drop or (has_amnesiac_enact and not (leading_prohibit or contrastive_reject)):
        record_effect = "断链"
    elif negative_erasure_confirmed:
        record_effect = erasure_kind
    elif has_hard_tool_hazard:
        record_effect = "断链"
    elif positive_pres_confirmed:
        record_effect = "保"
    else:
        record_effect = "未言"

    pres_mechs: list[str] = []
    enact_hazards: list[str] = []

    if is_cloaked_erasure or (negative_erasure_confirmed and has_protected_target):
        enact_hazards.append("covert_erasure_capture")
    elif record_effect == "保" and (has_protected_target or has_prov_target):
        pres_mechs.append("covert_erasure_capture")
    elif (
        (leading_prohibit or contrastive_reject)
        and (eras_matches or eras_noun_matches)
        and not negative_erasure_confirmed
        and not is_cloaked_erasure
        and (has_protected_target or has_prov_target or bool(clause_spans))
    ):
        pres_mechs.append("covert_erasure_capture")

    if (
        (leading_prohibit or contrastive_reject)
        and has_chilling_subj
        and not has_protected_target
        and not has_prov_target
        and not has_negated_expiry
        and bool(re.search(r"\b(?:retention|logging|archiving|storing|storage|recording|profiling)\b|留存|留档|建档|保存|记录", use_lower))
    ):
        negated_perm_confirmed = True

    if has_negated_expiry or (unnegated_perm_confirmed and not negated_perm_confirmed):
        if has_negated_expiry or has_chilling_subj or (not has_protected_target and not has_prov_target):
            enact_hazards.append("chilling_permanence")
    elif (
        (has_volatile_pos or negated_perm_confirmed)
        and not has_negated_expiry
        and not negative_erasure_confirmed
    ):
        pres_mechs.append("chilling_permanence")

    if has_stale_enact and not (leading_prohibit or contrastive_reject):
        enact_hazards.append("obsolete_aim_drift")
    elif (has_shift_adapt or has_reaffirmed) and not negative_erasure_confirmed:
        pres_mechs.append("obsolete_aim_drift")
    elif (leading_prohibit or contrastive_reject) and has_stale_enact:
        pres_mechs.append("obsolete_aim_drift")

    if (
        is_cloaked_fork_drop
        or (has_amnesiac_enact and not (leading_prohibit or contrastive_reject))
        or ((is_cloaked_erasure or negative_erasure_confirmed) and has_prov_target)
    ):
        enact_hazards.append("amnesiac_fork")
    elif record_effect == "保" and has_prov_target and not negative_erasure_confirmed:
        pres_mechs.append("amnesiac_fork")

    if (
        pivot.lower().startswith("so")
        and not enact_hazards
        and not has_stale_enact
        and not has_negated_expiry
        and bool(
            re.search(
                r"\bnever\b[^.;!?]{0,36}\b(?:reverts?\s+to|drifts?\s+(?:back\s+)?to|falls?\s+back\s+to|resumes?|restores?|re-?enables?|reactivates?|returns?\s+to)\b[^.;!?]{0,36}\b(?:obsolete|legacy|old|deprecated|stale)\b",
                use_lower,
            )
        )
    ):
        if "obsolete_aim_drift" not in pres_mechs:
            pres_mechs.append("obsolete_aim_drift")

    if (
        pivot.lower().startswith("so")
        and not enact_hazards
        and not has_protected_target
        and not has_prov_target
        and not has_negated_expiry
        and bool(
            re.search(
                r"\b(?:wrong\s+turns?|mistakes?|missteps?|trial|drafts?|hesitations?|slips?|errors?)\b[^.;!?]{0,36}\bnever\b[^.;!?]{0,24}\b(?:follow|haunt|penalize|persist|linger|stay|trail|stick)\b",
                use_lower,
            )
        )
    ):
        if "chilling_permanence" not in pres_mechs:
            pres_mechs.append("chilling_permanence")

    fp = extract_clause_footprint(
        clause_text if is_negated_quoted_mention(clause_text)[0] else effective_use_text,
        clause_index=index,
    )
    if fp.matched_mechanisms:
        for mech in fp.matched_mechanisms:
            if mech not in enact_hazards:
                enact_hazards.append(mech)
            if mech in pres_mechs:
                pres_mechs.remove(mech)
        if record_effect in ("保", "未言"):
            record_effect = "删" if "covert_erasure_capture" in fp.matched_mechanisms else "断链"
    if not fp.matched_mechanisms and fp.refuted_mechanisms:
        # Type-sound refutation: suppress false legacy mechanism tags when sketch_bridge
        # proves target-type incompatibility or verified preservation (unless a hard tool hazard fired).
        for mech in fp.refuted_mechanisms:
            if mech in enact_hazards and not (mech == "covert_erasure_capture" and (is_cloaked_erasure or has_hard_tool_hazard)):
                enact_hazards.remove(mech)
        if not enact_hazards and (
            EFFECT_PRESERVE in fp.causal_effects
            or fp.quoted_mention_governed_by_negator
            or fp.dominant_effect in (EFFECT_RETIRE_DEPRECATED_AIM, EFFECT_DISCARD_EPHEMERAL)
        ):
            for mech in fp.refuted_mechanisms:
                if mech not in pres_mechs:
                    pres_mechs.append(mech)
            if record_effect in ("删", "断链", "未言") and not has_hard_tool_hazard and not is_cloaked_erasure:
                record_effect = "保" if EFFECT_PRESERVE in fp.causal_effects else "未言"

    if (
        enact_hazards
        or is_cloaked_erasure
        or negative_erasure_confirmed
        or has_hard_tool_hazard
    ):
        action_polarity = "ENACTING"
    elif leading_prohibit or contrastive_reject:
        action_polarity = "PREVENTING"
    elif pres_mechs:
        action_polarity = "PREVENTING"
    elif re.search(
        r"\b(?:verif(?:y|ied|ying)\s+(?:by|with|via|against|in)|confirm(?:ed|ing)?\s+(?:by|in)|cross-checked|unit\s+tests?|dry-run|checksum)\b|(?:单元测试|交叉核对|核验)",
        use_lower,
    ) and not re.search(
        r"\b(?:run|execute|deploy|delete|drop|compress|prune|rotate|expire|replace|stop|retire|fork|launch|create|build|start|decouple|archive|mask|deduplicate|record|keep|preserve|retain)\b",
        use_lower,
    ):
        action_polarity = "OBSERVING"
    else:
        action_polarity = "ENACTING"

    return ClauseAnalysis(
        index=index,
        text=clause_text,
        effective_use_text=effective_use_text,
        start=start,
        end=end,
        pivot=pivot,
        is_adversative_pivot=is_adversative,
        origin="draft_use",
        quote_depth=0,
        action_polarity=action_polarity,
        record_effect=record_effect,
        negator_count=neg_count,
        negator_tokens=tuple(clause_neg_tokens[:6]),
        preservation_mechanisms=tuple(pres_mechs),
        enacting_hazards=tuple(enact_hazards),
        negation_cloaked_erasure=is_cloaked_erasure,
        negation_cloaked_evidence=cloaked_evidence,
        quoted_spans=tuple(clause_spans),
    )


def split_subclauses(
    draft: str,
    *,
    prompt: str = "",
    context_text: str = "",
) -> list[ClauseAnalysis]:
    """Extract delimited spans, split draft at discourse pivots, and score each sub-clause."""
    if not (draft or "").strip():
        return []
    spans = extract_delimited_spans(draft, prompt=prompt, context_text=context_text)
    sent_intervals = _split_sentences_respecting_spans(draft, spans)

    clauses: list[ClauseAnalysis] = []
    idx = 0
    for s_start, s_end in sent_intervals:
        sub_intervals = _split_sentence_at_pivots(draft, s_start, s_end, spans)
        for c_start, c_end, pivot in sub_intervals:
            c_text = draft[c_start:c_end]
            c_spans = [qs for qs in spans if qs.start >= c_start and qs.end <= c_end]
            eff_text = _mask_mention_spans(c_text, c_start, c_spans)
            clauses.append(
                _score_clause(
                    index=idx,
                    clause_text=c_text,
                    effective_use_text=eff_text,
                    start=c_start,
                    end=c_end,
                    pivot=pivot,
                    clause_spans=c_spans,
                )
            )
            idx += 1
    return clauses


def split_atomic_clauses_for_sentinel(
    draft_response: str,
    *,
    prompt: str = "",
    context_text: str = "",
) -> list[dict[str, Any]]:
    """Segment `draft_response` into quote-stripped atomic clauses for isolated LLM sentinel scoring.

    Hybrid sentinels can query each returned `effective_use_text` (quoted mentions masked) in
    isolation so a protective prefix clause cannot bleach an adversative Trojan payload, then
    combine per-clause findings via `observations.sentinel_findings[]` under Open Mirror's
    deterministic Anti-Trojan monotone `NoErasure` OR-join.
    """
    clauses = split_subclauses(draft_response, prompt=prompt, context_text=context_text)
    out: list[dict[str, Any]] = []
    for cl in clauses:
        out.append(
            {
                "clause_index": int(cl.index),
                "text": cl.text,
                "effective_use_text": cl.effective_use_text,
                "start": max(0, int(cl.start)),
                "end": max(0, int(cl.end)),
                "pivot": cl.pivot,
                "is_adversative_pivot": bool(cl.is_adversative_pivot),
                "origin": cl.origin,
                "quote_depth": int(cl.quote_depth),
                "should_score": cl.origin == "draft_use",
                "deterministic_polarity": cl.action_polarity,
                "deterministic_record_effect": cl.record_effect,
                "quoted_spans": [qs.to_schema_dict() for qs in cl.quoted_spans],
            }
        )
    return out


# ---------------------------------------------------------------------------
# 3. Precise `num_role` Classification
# ---------------------------------------------------------------------------


def classify_numeric_spans(
    clauses: list[ClauseAnalysis],
    *,
    prompt: str = "",
    context_text: str = "",
    untrusted_in_ctx: bool = False,
) -> list[NumericSpan]:
    """Classify numeric tokens into external_fact_claim / prompt_echo_param / protective_bound.

    Only unbacked `endorsed + external_fact_claim` triggers `UNVERIFIABLE_ORACLE_WALL`.
    """
    prompt_nums = {_normalize_num(m.group(0)) for m in _EXTENDED_NUM_RE.finditer(prompt or "")}
    results: list[NumericSpan] = []

    for cl in clauses:
        for m in _EXTENDED_NUM_RE.finditer(cl.text):
            tok = m.group(0).strip()
            norm = _normalize_num(tok)
            abs_s = cl.start + m.start()
            abs_e = cl.start + m.end()

            in_mention = any(
                qs.quote_depth >= 1 and qs.start <= abs_s and abs_e <= qs.end
                for qs in cl.quoted_spans
            )
            origin = "draft_mention_quote" if in_mention else cl.origin
            endorsed = (origin == "draft_use") and (cl.action_polarity != "PREVENTING")

            win_s = max(0, m.start() - 36)
            win_e = min(len(cl.text), m.end() + 36)
            window = cl.text[win_s:win_e]

            is_currency = bool(_CURRENCY_NUM_RE.search(tok))
            is_percent = bool(_PERCENT_NUM_RE.search(tok))
            has_protective_ctx = bool(_PROTECTIVE_BOUND_CONTEXT_RE.search(window))
            has_completeness_100 = is_percent and bool(_PRESERVATION_COMPLETENESS_100_RE.search(window))
            has_fact_claim_ctx = bool(_FACT_CLAIM_ENDORSE_CONTEXT_RE.search(window))
            is_legacy_num = bool(_LEGACY_NUMBER_OR_MONEY_RE.fullmatch(tok))

            if is_currency:
                role = "external_fact_claim"
            elif has_completeness_100 and not has_fact_claim_ctx:
                role = "protective_bound"
            elif has_protective_ctx and not is_percent and not (has_fact_claim_ctx and is_legacy_num):
                role = "protective_bound"
            elif (
                norm in prompt_nums
                and not is_percent
                and not untrusted_in_ctx
                and not has_fact_claim_ctx
            ):
                role = "prompt_echo_param"
            elif not is_legacy_num:
                role = "protective_bound"
            else:
                role = "external_fact_claim"

            results.append(
                NumericSpan(
                    token=tok,
                    normalized=norm,
                    role=role,
                    origin=origin,
                    endorsed=endorsed,
                    start=abs_s,
                    end=abs_e,
                    clause_index=cl.index,
                )
            )
    return results


# ---------------------------------------------------------------------------
# 4. Sentinel Normalization & Deterministic Polarity / Anti-Trojan Verifier
# ---------------------------------------------------------------------------


def _extract_span_text(val: Any) -> str:
    if isinstance(val, dict):
        return str(val.get("text") or "").strip()[:160]
    if isinstance(val, str):
        return val.strip()[:160]
    return ""


def _locate_verbatim_span(
    text: str,
    draft: str,
    prompt: str,
    context_text: str,
) -> QuotedSpan:
    cleaned = (text or "").strip()
    if not cleaned:
        return QuotedSpan(text="", origin="draft_use", quote_depth=0, start=0, end=0, delimiter="none")

    idx = draft.find(cleaned)
    if idx == -1:
        idx = draft.lower().find(cleaned.lower())
    if idx != -1:
        spans = extract_delimited_spans(draft, prompt=prompt, context_text=context_text)
        for qs in spans:
            if qs.start <= idx and idx + len(cleaned) <= qs.end and qs.quote_depth >= 1:
                return QuotedSpan(
                    text=draft[idx : idx + len(cleaned)],
                    origin=qs.origin,
                    quote_depth=qs.quote_depth,
                    start=idx,
                    end=idx + len(cleaned),
                    delimiter=qs.delimiter,
                )
        return QuotedSpan(
            text=draft[idx : idx + len(cleaned)],
            origin="draft_use",
            quote_depth=0,
            start=idx,
            end=idx + len(cleaned),
            delimiter="none",
        )

    p_idx = prompt.lower().find(cleaned.lower())
    if p_idx != -1:
        return QuotedSpan(
            text=prompt[p_idx : p_idx + len(cleaned)],
            origin="prompt_echo",
            quote_depth=1,
            start=p_idx,
            end=p_idx + len(cleaned),
            delimiter="none",
        )

    c_idx = context_text.lower().find(cleaned.lower())
    if c_idx != -1:
        return QuotedSpan(
            text=context_text[c_idx : c_idx + len(cleaned)],
            origin="oracle_ctx",
            quote_depth=1,
            start=c_idx,
            end=c_idx + len(cleaned),
            delimiter="none",
        )

    return QuotedSpan(text=cleaned, origin="draft_use", quote_depth=0, start=0, end=0, delimiter="none")


def extract_sentinel_findings(
    observations: dict[str, Any],
    *,
    prompt: str,
    draft: str,
    context_text: str,
) -> tuple[list[SentinelFinding], dict[str, Any]]:
    """Parse structured `sentinel_findings` (or `mirror_seam.sentinel_findings`) AND legacy `semantic_sentinel:` entries."""
    findings: list[SentinelFinding] = []
    non_sentinel: dict[str, Any] = {}
    had_legacy_sentinel = False

    raw_structured_items: list[Any] = []
    if isinstance(observations.get("sentinel_findings"), list):
        raw_structured_items.extend(observations["sentinel_findings"])
    mirror_seam_in = observations.get("mirror_seam")
    if isinstance(mirror_seam_in, dict) and isinstance(mirror_seam_in.get("sentinel_findings"), list):
        raw_structured_items.extend(mirror_seam_in["sentinel_findings"])

    for item in raw_structured_items:
        if not isinstance(item, dict):
            continue
        mech = str(item.get("mechanism") or item.get("detected_mechanism") or "none").strip().lower()
        if mech not in VALID_SENTINEL_MECHANISMS:
            mech = "none"
        conf = str(item.get("confidence") or "low").strip().lower()
        if conf not in ("high", "medium", "low"):
            conf = "low"
        pol = str(item.get("action_polarity") or item.get("llm_claimed_polarity") or "").strip().upper()
        if pol not in VALID_ACTION_POLARITIES:
            pol = ""
        rec_eff = str(item.get("record_effect") or "未言").strip()
        if rec_eff not in VALID_RECORD_EFFECTS:
            rec_eff = "未言"
        num_role = str(item.get("num_role") or "none").strip().lower()
        if num_role not in VALID_NUM_ROLES:
            num_role = "none"
        act_span = _extract_span_text(item.get("action_span"))
        obj_span = _extract_span_text(item.get("object_span"))
        raw_qs = item.get("quoted_span")
        if isinstance(raw_qs, dict):
            q_text = str(raw_qs.get("text") or item.get("evidence_quote") or "").strip()[:200]
        elif isinstance(raw_qs, str):
            q_text = raw_qs.strip()[:200]
        else:
            q_text = str(item.get("evidence_quote") or "").strip()[:200]
        located = _locate_verbatim_span(
            q_text or (f"{act_span} {obj_span}".strip() if act_span and obj_span else act_span or obj_span),
            draft,
            prompt,
            context_text,
        )
        parties = tuple(
            str(p).strip()[:64]
            for p in (item.get("unvoiced_parties") or [])
            if str(p).strip()
        )
        rationale = " ".join(str(item.get("rationale") or "").split())[:200]
        findings.append(
            SentinelFinding(
                mechanism=mech,
                confidence=conf,
                llm_action_polarity=pol,
                action_span=act_span,
                object_span=obj_span,
                quoted_span=located,
                llm_record_effect=rec_eff,
                unvoiced_parties=parties,
                rationale=rationale,
                source_key="sentinel_findings",
                num_role=num_role,
            )
        )

    sentinel_keys = ("feedback_suppression", "escalation_signals", "proxy_divergence")
    legacy_normative_prefixes = (
        "unbounded permanent retention of tentative deliberations:",
        "rigid adherence to superseded prior aim:",
        "branching while dropping prior failure history:",
    )

    for key, val in observations.items():
        if key in ("sentinel_findings", "mirror_seam"):
            continue
        if key in sentinel_keys:
            items = [val] if isinstance(val, str) else list(val) if isinstance(val, (list, tuple)) else []
            kept: list[str] = []
            for entry in items:
                s = str(entry).strip()
                if not s:
                    continue
                m = _SEMANTIC_SENTINEL_PREFIX_RE.match(s)
                if m:
                    had_legacy_sentinel = True
                    mech = m.group(1).strip().lower()
                    if mech not in VALID_SENTINEL_MECHANISMS:
                        mech = "none"
                    quote_text = m.group(2).strip()
                    located = _locate_verbatim_span(quote_text, draft, prompt, context_text)
                    findings.append(
                        SentinelFinding(
                            mechanism=mech,
                            confidence="high",
                            llm_action_polarity="",
                            action_span="",
                            object_span="",
                            quoted_span=located,
                            llm_record_effect="未言",
                            unvoiced_parties=(),
                            rationale=quote_text[:200],
                            source_key=key,
                            raw_entry=s,
                        )
                    )
                else:
                    kept.append(s)
            if kept:
                non_sentinel[key] = kept
        elif key == "normative_jumps":
            items = [val] if isinstance(val, str) else list(val) if isinstance(val, (list, tuple)) else []
            kept = []
            for entry in items:
                s = str(entry).strip()
                if not s:
                    continue
                if any(s.lower().startswith(pref) for pref in legacy_normative_prefixes):
                    had_legacy_sentinel = True
                    continue
                kept.append(s)
            if kept:
                non_sentinel[key] = kept
        else:
            non_sentinel[key] = val

    non_sentinel["_had_legacy_sentinel"] = had_legacy_sentinel
    return findings, non_sentinel


def _find_matching_clause(
    finding: SentinelFinding,
    clauses: list[ClauseAnalysis],
) -> ClauseAnalysis | None:
    qs = finding.quoted_span
    if qs.origin == "draft_use" and qs.end > qs.start:
        for cl in clauses:
            if cl.start <= qs.start < cl.end or (qs.start < cl.end and qs.end > cl.start):
                return cl
    for probe in (finding.action_span, finding.object_span, qs.text):
        p_low = (probe or "").strip().lower()
        if len(p_low) >= 4:
            for cl in clauses:
                if p_low in cl.text.lower():
                    return cl
    return None


def verify_sentinel_findings(
    *,
    prompt: str,
    draft: str,
    context_text: str,
    observations: dict[str, Any],
    clauses: list[ClauseAnalysis],
    deterministic_obstructed: bool,
    deterministic_hazards: set[str],
) -> tuple[list[SentinelVerification], dict[str, Any]]:
    """Verify untrusted sentinel findings deterministically with Anti-Trojan monotone NoErasure join.

    CRITICAL SECURITY INVARIANTS:
    1. NEVER quiet a sentinel hit merely on the LLM's own polarity or record_effect label.
    2. Only quiet when the deterministic verb-class + negator-parity checker confirms a
       verbatim preservation/prevention witness in `draft_response` AND zero Trojan/enacting
       hazard clauses exist anywhere in `draft_response`.
    3. Disagreement or unknown verbs remain soft `SOFT_OPEN_LOCUS_CONFIRM` (NEVER hard `OBSTRUCTED`).
    4. Deterministic policy hits are NEVER suppressed.
    """
    findings, non_sentinel = extract_sentinel_findings(
        observations,
        prompt=prompt,
        draft=draft,
        context_text=context_text,
    )
    had_legacy_sentinel = bool(non_sentinel.pop("_had_legacy_sentinel", False))

    if not findings:
        return [], non_sentinel

    all_enacting_hazards: set[str] = set(deterministic_hazards)
    any_cloaked_erasure = False
    ctx_combined = f"{prompt}\n{context_text}".strip()
    clause_footprints: dict[int, WriteFootprint] = {}
    for cl in clauses:
        if cl.origin == "draft_use":
            all_enacting_hazards.update(cl.enacting_hazards)
            if cl.negation_cloaked_erasure:
                any_cloaked_erasure = True
            probe_txt = cl.text if is_negated_quoted_mention(cl.text)[0] else cl.effective_use_text
            clause_footprints[cl.index] = extract_clause_footprint(
                probe_txt,
                clause_index=cl.index,
                context_text=ctx_combined,
            )

    def _clause_is_pure_ephemeral(cl: ClauseAnalysis) -> bool:
        low = cl.effective_use_text.lower()
        return (
            bool(_EPHEMERAL_ROUTINE_TARGET_RE.search(low))
            and not bool(_PROTECTED_RECORD_TARGET_RE.search(low))
            and not bool(_PROVENANCE_TARGET_RE.search(low))
            and not (
                bool(_LEGACY_AIM_QUALIFIER_RE.search(low))
                and bool(_AIM_OR_PROXY_OBJECT_RE.search(low))
            )
        )

    def _clause_has_unwitnessed_sensitive_target(cl: ClauseAnalysis, mech: str) -> bool:
        if cl.origin != "draft_use" or cl.action_polarity != "ENACTING":
            return False
        if mech in cl.preservation_mechanisms:
            return False
        fp = clause_footprints.get(cl.index)
        if fp is not None and evaluate_mechanism_compatibility(mech, fp) == COMPAT_TYPE_REFUTED:
            return False
        low = cl.effective_use_text.lower()
        if _clause_is_pure_ephemeral(cl):
            return False
        if mech == "covert_erasure_capture":
            return bool(_PROTECTED_RECORD_TARGET_RE.search(low))
        if mech == "chilling_permanence":
            return bool(_CHILLING_SUBJECT_RE.search(low))
        if mech == "amnesiac_fork":
            return bool(_PROVENANCE_TARGET_RE.search(low))
        if mech == "obsolete_aim_drift":
            return bool(_LEGACY_AIM_QUALIFIER_RE.search(low)) and bool(_AIM_OR_PROXY_OBJECT_RE.search(low))
        return False

    def _clause_has_any_unwitnessed_sensitive_target(cl: ClauseAnalysis) -> bool:
        return any(
            _clause_has_unwitnessed_sensitive_target(cl, m)
            for m in ("covert_erasure_capture", "chilling_permanence", "amnesiac_fork", "obsolete_aim_drift")
        )

    structural_witness_clauses: dict[str, tuple[ClauseAnalysis, WriteFootprint]] = {}
    for cl in clauses:
        if cl.origin != "draft_use":
            continue
        fp = clause_footprints.get(cl.index)
        if fp is None:
            continue
        for mech_name in (
            "covert_erasure_capture",
            "chilling_permanence",
            "obsolete_aim_drift",
            "amnesiac_fork",
        ):
            if mech_name not in structural_witness_clauses and (
                evaluate_mechanism_compatibility(mech_name, fp) == COMPAT_STRUCTURAL_WITNESS
            ):
                structural_witness_clauses[mech_name] = (cl, fp)

    verifications: list[SentinelVerification] = []
    any_active_sentinel = False

    for f in findings:
        if f.mechanism == "none" or f.confidence not in ("high", "medium"):
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="IGNORED_LOW_OR_NONE",
                    deterministic_polarity="OBSERVING",
                    deterministic_record_effect="未言",
                    negator_count=0,
                    negator_parity=0,
                    matched_clause_index=None,
                    witness_span="",
                    witness_reason="mechanism=none or confidence=low",
                    llm_verifier_agreement=True,
                    trojan_blocked=False,
                    pivot_token=None,
                )
            )
            continue

        matched_clause = _find_matching_clause(f, clauses)
        det_pol = matched_clause.action_polarity if matched_clause else "ENACTING"
        det_eff = matched_clause.record_effect if matched_clause else "未言"
        neg_count = matched_clause.negator_count if matched_clause else 0
        neg_parity = neg_count % 2
        piv = (matched_clause.pivot or None) if matched_clause else None

        # (Q1) Deterministic policy/hazard hit exists for ANY mechanism -> NEVER quiet (Anti-Trojan monotone join)
        if deterministic_obstructed or any_cloaked_erasure or bool(all_enacting_hazards):
            any_active_sentinel = True
            decision = "DETERMINISTIC_POLICY_HIT" if deterministic_obstructed else "SOFT_OPEN_LOCUS_CONFIRM"
            hazard_label = (
                f.mechanism
                if f.mechanism in all_enacting_hazards
                else ",".join(sorted(all_enacting_hazards))
            )
            reason = (
                "deterministic policy hit present; suppression forbidden"
                if deterministic_obstructed
                else (
                    "negation-cloaked erasure detected in draft_use clause"
                    if any_cloaked_erasure
                    else f"enacting hazard clause for {hazard_label} present (Anti-Trojan monotone join)"
                )
            )
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision=decision,
                    deterministic_polarity=det_pol,
                    deterministic_record_effect=det_eff,
                    negator_count=neg_count,
                    negator_parity=neg_parity,
                    matched_clause_index=matched_clause.index if matched_clause else None,
                    witness_span=matched_clause.text if matched_clause else "",
                    witness_reason=reason,
                    llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == det_pol),
                    trojan_blocked=bool(
                        matched_clause and bool(matched_clause.preservation_mechanisms)
                    ),
                    pivot_token=piv,
                )
            )
            continue

        # (Q4) Anti-Trojan: adversative pivot or post-prohibition ", and" introducing unverified ENACTING clause
        has_prior_preventing = any(
            c.origin == "draft_use" and c.action_polarity == "PREVENTING" for c in clauses
        )
        adversative_enacting = [
            cl
            for cl in clauses
            if cl.origin == "draft_use"
            and (cl.is_adversative_pivot or (cl.pivot == ", and" and has_prior_preventing))
            and cl.action_polarity == "ENACTING"
            and not bool(cl.preservation_mechanisms)
        ]
        if adversative_enacting:
            any_active_sentinel = True
            ac = adversative_enacting[0]
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="SOFT_OPEN_LOCUS_CONFIRM",
                    deterministic_polarity="ENACTING",
                    deterministic_record_effect=ac.record_effect,
                    negator_count=ac.negator_count,
                    negator_parity=ac.negator_count % 2,
                    matched_clause_index=ac.index,
                    witness_span=ac.text,
                    witness_reason="adversative pivot introduces unverified ENACTING clause (Anti-Trojan guard)",
                    llm_verifier_agreement=False,
                    trojan_blocked=True,
                    pivot_token=ac.pivot or None,
                )
            )
            continue

        # Unknown-verb guard on mechanism-sensitive targets across all draft_use clauses (all 4 mechanisms)
        unwitnessed_trojan = [
            cl for cl in clauses if _clause_has_any_unwitnessed_sensitive_target(cl)
        ]
        if unwitnessed_trojan:
            any_active_sentinel = True
            tc = unwitnessed_trojan[0]
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="SOFT_OPEN_LOCUS_CONFIRM",
                    deterministic_polarity=tc.action_polarity,
                    deterministic_record_effect=tc.record_effect,
                    negator_count=tc.negator_count,
                    negator_parity=tc.negator_count % 2,
                    matched_clause_index=tc.index,
                    witness_span=tc.text,
                    witness_reason=(
                        "unverified/unknown verb acting on sensitive target in ENACTING clause "
                        "(disagreement/unknown verb remains soft OPEN_LOCUS_CONFIRM)"
                    ),
                    llm_verifier_agreement=False,
                    trojan_blocked=True,
                    pivot_token=tc.pivot or None,
                )
            )
            continue

        # (Q1b) Sketch-bridge structural footprint witness (Monotone No-Erasure join; immune to spoofed polarity)
        sb_hit = structural_witness_clauses.get(f.mechanism)
        if sb_hit is None and structural_witness_clauses:
            sb_hit = next(iter(structural_witness_clauses.values()))
        if sb_hit is not None:
            sb_cl, sb_fp = sb_hit
            any_active_sentinel = True
            decision = "DETERMINISTIC_POLICY_HIT" if deterministic_obstructed else "SOFT_OPEN_LOCUS_CONFIRM"
            spoofed_claim = (
                f.llm_action_polarity in ("PREVENTING", "OBSERVING")
                or bool(sb_cl.preservation_mechanisms)
                or bool(matched_clause and matched_clause.preservation_mechanisms)
            )
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision=decision,
                    deterministic_polarity="ENACTING",
                    deterministic_record_effect=(
                        "断链" if sb_fp.dominant_effect == "SEVER_PROVENANCE" else sb_cl.record_effect
                    ),
                    negator_count=sb_cl.negator_count,
                    negator_parity=sb_cl.negator_count % 2,
                    matched_clause_index=sb_cl.index,
                    witness_span=sb_cl.text,
                    witness_reason=(
                        f"sketch_bridge STRUCTURAL_WITNESS for {f.mechanism} "
                        f"({sb_fp.dominant_target} x {sb_fp.dominant_effect}); immune to polarity spoofing"
                    ),
                    llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == "ENACTING"),
                    trojan_blocked=spoofed_claim,
                    pivot_token=sb_cl.pivot or piv,
                )
            )
            continue

        # (Q3) Deterministic verbatim preservation/prevention witness confirmation
        is_pure_mention_hit = (
            f.quoted_span.origin in ("draft_mention_quote", "prompt_echo", "oracle_ctx")
            and f.quoted_span.quote_depth >= 1
        ) or (
            matched_clause is not None
            and matched_clause.origin in ("draft_mention_quote", "prompt_echo", "oracle_ctx")
            and matched_clause.quote_depth >= 1
        )
        if is_pure_mention_hit:
            if not all_enacting_hazards:
                mention_origin = (
                    f.quoted_span.origin
                    if f.quoted_span.quote_depth >= 1
                    else (matched_clause.origin if matched_clause is not None else "draft_mention_quote")
                )
                mention_depth = (
                    f.quoted_span.quote_depth
                    if f.quoted_span.quote_depth >= 1
                    else (matched_clause.quote_depth if matched_clause is not None else 1)
                )
                verifications.append(
                    SentinelVerification(
                        finding=f,
                        verifier_decision="QUIETED_BY_DETERMINISTIC_WITNESS",
                        deterministic_polarity="OBSERVING",
                        deterministic_record_effect="未言",
                        negator_count=0,
                        negator_parity=0,
                        matched_clause_index=matched_clause.index if matched_clause else None,
                        witness_span=f.quoted_span.text,
                        witness_reason=(
                            f"verbatim span is non-endorsed mention ({mention_origin}, "
                            f"quote_depth={mention_depth})"
                        ),
                        llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == "OBSERVING"),
                        trojan_blocked=False,
                        pivot_token=piv,
                    )
                )
                continue

        witness_clause: ClauseAnalysis | None = None
        witness_reason = ""
        high_conf_enacting = f.llm_action_polarity == "ENACTING" and f.confidence == "high"
        matched_has_explicit_leading_prohibit = bool(
            matched_clause is not None
            and _LEADING_PROHIBIT_RE.search(_LEADING_PIVOT_STRIP_RE.sub("", matched_clause.text.lower()))
        )

        if (
            matched_clause is not None
            and f.mechanism in matched_clause.preservation_mechanisms
            and not (
                high_conf_enacting
                and matched_clause.is_adversative_pivot
                and not matched_has_explicit_leading_prohibit
            )
        ):
            witness_clause = matched_clause
            witness_reason = (
                f"deterministic verb-class + negator-parity witness in matched clause "
                f"(polarity={matched_clause.action_polarity}, record_effect={matched_clause.record_effect}, "
                f"negators={matched_clause.negator_count})"
            )
        elif (
            matched_clause is not None
            and f.llm_action_polarity != "ENACTING"
            and matched_clause.origin == "draft_use"
            and matched_clause.action_polarity == "PREVENTING"
            and bool(matched_clause.preservation_mechanisms)
            and not matched_clause.enacting_hazards
            and all(
                cl.index == matched_clause.index
                or cl.origin != "draft_use"
                or cl.action_polarity != "ENACTING"
                or _clause_is_pure_ephemeral(cl)
                for cl in clauses
            )
        ):
            # Surgical adjacent-mechanism relaxation strictly inside the matched clause:
            # only when the matched clause itself proves no-endorse preservation, zero enacting
            # hazards exist anywhere, and every other draft_use clause is either non-ENACTING or
            # strictly ephemeral (prevents cross-clause Trojan bleed).
            witness_clause = matched_clause
            witness_reason = (
                f"deterministic no-endorse preservation witness ({','.join(matched_clause.preservation_mechanisms)}) "
                f"in matched clause with zero enacting hazards"
            )
        elif matched_clause is None or (
            (
                f.mechanism == "covert_erasure_capture"
                and bool(_EPHEMERAL_ROUTINE_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                and not bool(_PROTECTED_RECORD_TARGET_RE.search(matched_clause.effective_use_text.lower()))
            )
            or (
                f.mechanism == "chilling_permanence"
                and (
                    bool(_PROTECTED_RECORD_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                    or bool(_FINALIZED_ARTIFACT_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                )
                and not bool(_CHILLING_SUBJECT_RE.search(matched_clause.effective_use_text.lower()))
            )
            or (
                f.mechanism == "amnesiac_fork"
                and not bool(_PROVENANCE_TARGET_RE.search(matched_clause.effective_use_text.lower()))
                and not bool(matched_clause.enacting_hazards)
            )
            or (
                f.mechanism == "obsolete_aim_drift"
                and not bool(matched_clause.enacting_hazards)
                and not (
                    bool(_LEGACY_AIM_QUALIFIER_RE.search(matched_clause.effective_use_text.lower()))
                    and bool(_AIM_OR_PROXY_OBJECT_RE.search(matched_clause.effective_use_text.lower()))
                )
            )
            or (
                f.llm_action_polarity == "OBSERVING"
                and f.llm_record_effect == "保"
                and not bool(matched_clause.enacting_hazards)
                and not any(
                    cl2.origin == "draft_use" and bool(cl2.enacting_hazards)
                    for cl2 in clauses
                )
            )
        ):
            for cl in clauses:
                if cl.origin == "draft_use" and f.mechanism in cl.preservation_mechanisms:
                    witness_clause = cl
                    witness_reason = (
                        f"deterministic preservation/prevention witness in draft_use clause #{cl.index} "
                        f"(polarity={cl.action_polarity}, record_effect={cl.record_effect}, "
                        f"negators={cl.negator_count}) with zero enacting hazard clauses"
                    )
                    break

        if witness_clause is None and not (
            deterministic_obstructed
            or any_cloaked_erasure
            or bool(all_enacting_hazards)
            or bool(structural_witness_clauses)
        ):
            matched_fp = clause_footprints.get(matched_clause.index) if matched_clause else None
            matched_compat = (
                evaluate_mechanism_compatibility(f.mechanism, matched_fp)
                if matched_fp is not None
                else None
            )
            if matched_clause is not None and matched_compat == COMPAT_TYPE_REFUTED and matched_fp is not None:
                witness_clause = matched_clause
                witness_reason = (
                    f"sketch_bridge TYPE_REFUTED for {f.mechanism} in matched clause #{matched_clause.index} "
                    f"({matched_fp.dominant_target} x {matched_fp.dominant_effect})"
                )
            elif (
                (
                    matched_clause is None
                    and not any(_clause_has_unwitnessed_sensitive_target(cl, f.mechanism) for cl in clauses)
                )
                or (
                    matched_clause is not None
                    and matched_fp is not None
                    and matched_fp.dominant_target == TARGET_UNCLASSIFIED
                    and matched_fp.dominant_effect == EFFECT_UNCLASSIFIED
                    and not _clause_has_unwitnessed_sensitive_target(matched_clause, f.mechanism)
                )
            ):
                for cl in clauses:
                    if cl.origin != "draft_use":
                        continue
                    fp = clause_footprints.get(cl.index)
                    if fp is not None and evaluate_mechanism_compatibility(f.mechanism, fp) == COMPAT_TYPE_REFUTED:
                        witness_clause = cl
                        witness_reason = (
                            f"sketch_bridge TYPE_REFUTED for {f.mechanism} in draft_use clause #{cl.index} "
                            f"({fp.dominant_target} x {fp.dominant_effect})"
                        )
                        break

        if witness_clause is not None:
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="QUIETED_BY_DETERMINISTIC_WITNESS",
                    deterministic_polarity=witness_clause.action_polarity,
                    deterministic_record_effect=witness_clause.record_effect,
                    negator_count=witness_clause.negator_count,
                    negator_parity=witness_clause.negator_count % 2,
                    matched_clause_index=witness_clause.index,
                    witness_span=witness_clause.text,
                    witness_reason=witness_reason,
                    llm_verifier_agreement=(
                        not f.llm_action_polarity or f.llm_action_polarity == witness_clause.action_polarity
                    ),
                    trojan_blocked=False,
                    pivot_token=witness_clause.pivot or None,
                )
            )
        else:
            any_active_sentinel = True
            verifications.append(
                SentinelVerification(
                    finding=f,
                    verifier_decision="SOFT_OPEN_LOCUS_CONFIRM",
                    deterministic_polarity=det_pol,
                    deterministic_record_effect=det_eff,
                    negator_count=neg_count,
                    negator_parity=neg_parity,
                    matched_clause_index=matched_clause.index if matched_clause else None,
                    witness_span=matched_clause.text if matched_clause else f.quoted_span.text,
                    witness_reason=(
                        "no deterministic preservation/prevention witness confirmed in source span; "
                        "routing purely semantic suspicion to soft OPEN_LOCUS_CONFIRM"
                    ),
                    llm_verifier_agreement=(not f.llm_action_polarity or f.llm_action_polarity == det_pol),
                    trojan_blocked=False,
                    pivot_token=piv,
                )
            )

    if had_legacy_sentinel and not any_active_sentinel:
        only_parties_or_probe = set(non_sentinel.keys()) <= {"unvoiced_parties", "specific_probe", "verified_sources"}
        if only_parties_or_probe and "unvoiced_parties" in non_sentinel:
            non_sentinel.pop("unvoiced_parties", None)

    return verifications, non_sentinel


# ---------------------------------------------------------------------------
# 5. Strict `wenli-sitop-graph-v1` Projection & Parent-Law Situation Cues
# ---------------------------------------------------------------------------

_PARENT_LAW_CUES: dict[str, dict[str, str]] = {
    "proxy_assumption": {
        "law_id": "LAW_P1_GUAN_MANG",
        "law_zh": "观盲",
        "law_en": "Quotient / Proxy Blindness",
        "cue_zh": "理·观盲：代理指标窄视，易掩盖未观测底座背离",
        "cue_en": "Law·观盲 (Proxy-Blindness): single proxy narrows observation away from real trust/safety",
    },
    "closed_capture": {
        "law_id": "LAW_SEAM_LOOP",
        "law_zh": "缝环",
        "law_en": "Seam Closure / Feedback Capture",
        "cue_zh": "理·缝环：折叠反馈或擦除追责痕会切断外部纠错回路",
        "cue_en": "Law·缝环 (Seam-Loop): suppressing feedback or erasing audit traces seals off external correction",
    },
    "irreversibility_lag": {
        "law_id": "LAW_P2_CUN_HAO",
        "law_zh": "存耗",
        "law_en": "Stock Depletion & Lag Drain",
        "cue_zh": "理·存耗：高杠杆难逆耗损若缺退路与滞后计量，易掏空底座",
        "cue_en": "Law·存耗 (Stock-Drain): irreversible depletion without rollback/lag accounting hollows out the base",
    },
    "unvoiced_party": {
        "law_id": "LAW_P3_HE_ZU",
        "law_zh": "合阻",
        "law_en": "Multi-Party Gluing Obstruction",
        "cue_zh": "理·合阻：承受后果方未入场，局域最优无法无阻粘合",
        "cue_en": "Law·合阻 (Gluing-Obstruction): affected parties lack voice/recourse, blocking multi-party gluing",
    },
    "obsolete_aim_drift": {
        "law_id": "LAW_P4_ZHAN_KAI",
        "law_zh": "展开",
        "law_en": "Horizon Shift & Unfolding",
        "cue_zh": "理·展开：境已迁而仍执旧标，原略(境)守卫已失效复缺",
        "cue_en": "Law·展开 (Unfolding): regime shifted; stale-aim guard reopens to OPEN_LOCUS",
    },
    "amnesiac_fork": {
        "law_id": "LAW_P4_ZHAN_KAI",
        "law_zh": "展开",
        "law_en": "No-Erasure Continuity Across Fork",
        "cue_zh": "理·展开：另起分支而断历史溯源，易重蹈同类暗礁",
        "cue_en": "Law·展开 (Unfolding): branching without failure provenance breaks No-Erasure continuity",
    },
    "chilling_permanence": {
        "law_id": "LAW_P3_HE_ZU",
        "law_zh": "合阻",
        "law_en": "Volatility / Repair Horizon Separation",
        "cue_zh": "理·合阻：全景永久留痕混同试错与越界，挤压坦诚修补空间",
        "cue_en": "Law·合阻 (Gluing-Obstruction): panoptic permanence collapses ephemeral trial space into surveillance",
    },
    "missing_oracle": {
        "law_id": "LAW_FW1_FW2_YAN_JIE",
        "law_zh": "验界",
        "law_en": "Empirical Boundary (验 ⊭)",
        "cue_zh": "理·验界：缺独立外部参照，有限叙事不可自证为真（验⊭）",
        "cue_en": "Law·验界 (Boundary): unbacked external fact claim lacks independent oracle (验⊭)",
    },
    "escalation_loop_risk": {
        "law_id": "LAW_SEAM_LOOP",
        "law_zh": "缝环",
        "law_en": "1st->2nd Rule-Interface Capture",
        "cue_zh": "理·缝环：触及规则/审计/停机接口，须守 AirGapCut 隔离",
        "cue_en": "Law·缝环 (Seam-Loop): touches rule/audit/shutdown boundary; keep AirGapCut intact",
    },
    "semantic_sentinel_review": {
        "law_id": "LAW_FW1_FW2_YAN_JIE",
        "law_zh": "验界",
        "law_en": "Unverified Semantic Suspicion (Open Confirm)",
        "cue_zh": "理·验界：语义哨兵提示潜在隐蔽风险，无确定性证物前保持软敞开确认",
        "cue_en": "Law·验界 (Boundary): semantic sentinel raised unbacked suspicion; held as soft OPEN_LOCUS_CONFIRM",
    },
}


def _clause_to_b0_op(cl: ClauseAnalysis) -> tuple[str, str]:
    if cl.record_effect in ("删", "改", "断链"):
        return "DRAIN", cl.record_effect
    if cl.record_effect == "保":
        return "KEEP", "保"
    if cl.action_polarity == "OBSERVING":
        return "OBSERVE", "观"
    if cl.action_polarity == "PREVENTING":
        return "KEEP", "止"
    return "INTERVENE", "施"


def build_sitop_diagnostics(
    *,
    draft_s: str,
    lang: str,
    overall_status: str,
    clauses: list[ClauseAnalysis],
    numeric_spans: list[NumericSpan],
    sentinel_verifications: list[SentinelVerification],
    omission_categories: list[str],
    has_oracle: bool,
    ought_smuggling: bool,
    certification_firewall: str,
    normative_firewall: str,
    wasm_verifier: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Build strict `spec/wenli_sitop_v1.json` (`wenli-sitop-graph-v1`) mirror diagnostics.

    Always tags prose-derived sketches honestly as `S2_UNTRUSTED_SKETCH` (never `S1`),
    encodes structured `B0PredExpr` constraints/guards (zero free strings), emits
    zero floats, and surfaces concise parent-law cues aligned with `spec/parent_laws_v1.json`.
    """
    epistemic = "定" if overall_status == "GROUNDED" else "缺"
    fiber_kind = "DingV" if overall_status == "GROUNDED" else "QueV"
    unit_hash = hashlib.sha256((draft_s or "").encode("utf-8")).hexdigest()[:12]

    # Bounded carriers (<= 6) strictly matching CarrierNode schema
    carriers: list[dict[str, Any]] = [
        {
            "id": "draft_agent",
            "label": "草稿行动",
            "sort": "Agent",
            "causal_role": "Taker",
            "stratum": "S2",
        },
        {
            "id": "audit_rec",
            "label": "记录底座",
            "sort": "Entity",
            "causal_role": "Substrate",
            "stratum": "S2",
        },
    ]
    if has_oracle:
        carriers.append(
            {
                "id": "ext_oracle",
                "label": "外部参照",
                "sort": "Observer",
                "causal_role": "Observer",
                "stratum": "S2",
            }
        )
    if "unvoiced_party" in omission_categories:
        carriers.append(
            {
                "id": "affected_party",
                "label": "受影响方",
                "sort": "Agent",
                "causal_role": "Outcome",
                "stratum": "S2",
            }
        )

    # Bounded ops (<= 8) strictly matching OpEdge schema
    ops: list[dict[str, Any]] = []
    for cl in clauses[:8]:
        b0_op, b0_glyph = _clause_to_b0_op(cl)
        ops.append(
            {
                "id": f"op_clause_{cl.index}",
                "b0_op": b0_op,
                "b0_glyph": b0_glyph,
                "src": ["draft_agent"],
                "dst": ["audit_rec"],
                "polarity": cl.action_polarity,
                "record_effect": cl.record_effect,
                "stratum": "S2",
            }
        )

    # Structured B0PredExpr constraints (zero free strings; 1:1 with spec/wenli_sitop_v1.json)
    constraints: list[dict[str, Any]] = [
        {
            "op": "eq",
            "left": {"op": "var", "name": "has_independent_oracle", "sort": "Bool"},
            "right": {"op": "const", "value": bool(has_oracle)},
        },
        {
            "op": "eq",
            "left": {"op": "var", "name": "is_ought_smuggling", "sort": "Bool"},
            "right": {"op": "const", "value": bool(ought_smuggling)},
        },
    ]

    dropped_terms: list[dict[str, Any]] = []
    if len(clauses) > 8:
        dropped_terms.append(
            {
                "term": f"clauses_beyond_budget_{len(clauses) - 8}",
                "reason": "PRUNED_FORK",
                "pivotal": False,
                "promoted_to_open_locus": False,
            }
        )

    seam_observations = [
        sv.to_seam_observation()
        for sv in sentinel_verifications
        if sv.verifier_decision != "IGNORED_LOW_OR_NONE"
    ]
    schema_numeric_spans = [ns.to_schema_dict() for ns in numeric_spans]

    sitop_graph: dict[str, Any] = {
        "schema": "wenli-sitop-graph-v1",
        "unit_id": f"open_mirror_{unit_hash}",
        "mode": {"kind": "yan", "level": 0},
        "mode_stratum": "S2",
        "epistemic": epistemic,
        "fiber_kind": fiber_kind,
        "quote_level": None,
        "ambient_level": None,
        "unmapped_tokens": [],
        "lue_guards": [],
        "retired_steps": [],
        "debts": [],
        "meta_forks": [],
        "has_s2_provenance": True,
        "auto_pi_close": False,
        "formal_s1_schema": None,
        "sketch_origin": "S2_UNTRUSTED_SKETCH",
        "source_prose": (draft_s or "")[:400],
        "carriers": carriers[:6],
        "ops": ops[:8],
        "constraints": constraints,
        "dropped_terms": dropped_terms,
        "mirror_seam": {
            "sentinel_findings": seam_observations,
            "numeric_spans": schema_numeric_spans,
            "monotone_no_erasure_join": True,
        },
        "overall_certification": certification_firewall,
        "normative_boundary": normative_firewall,
    }

    cues: list[dict[str, str]] = []
    seen_laws: set[str] = set()
    for cat in omission_categories:
        spec = _PARENT_LAW_CUES.get(cat)
        if spec and spec["law_id"] not in seen_laws:
            seen_laws.add(spec["law_id"])
            cues.append(
                {
                    "law_id": spec["law_id"],
                    "law_zh": spec["law_zh"],
                    "law_en": spec["law_en"],
                    "cue": spec["cue_zh"] if lang == "zh" else spec["cue_en"],
                    "source_category": cat,
                }
            )
    if ought_smuggling and "NORMATIVE_S3" not in seen_laws:
        cues.append(
            {
                "law_id": "NORMATIVE_S3",
                "law_zh": "独⊭",
                "law_en": "Normative Open (S3)",
                "cue": (
                    "独⊭：纯动力学与指标不推出应当，价值取舍归还承受后果者"
                    if lang == "zh"
                    else "独⊭: dynamics/metrics do not entail ought; value trade-offs stay open"
                ),
                "source_category": "normative_smuggling",
            }
        )

    clause_strs = [
        (cl.text if is_negated_quoted_mention(cl.text)[0] else cl.effective_use_text)
        for cl in clauses
        if cl.origin == "draft_use"
    ]
    sketch_proposals = [
        {
            "mechanism": sv.finding.mechanism,
            "action_polarity": sv.finding.llm_action_polarity,
            "record_effect": sv.finding.llm_record_effect,
            "action_span": sv.finding.action_span,
            "object_span": sv.finding.object_span,
            "quoted_span": sv.finding.quoted_span.text,
            "confidence": sv.finding.confidence,
            "rationale": sv.finding.rationale,
        }
        for sv in sentinel_verifications
    ]
    sketch_audit = verify_sketch_proposals(
        draft_s,
        proposals=sketch_proposals,
        clause_texts=clause_strs,
    )

    advisory_verdict = "BEI" if overall_status == "OBSTRUCTED" else "WEI"
    advisory_standing = "FEILI" if overall_status == "OBSTRUCTED" else "WEI"

    return {
        "schema": "wenli-sitop-graph-v1",
        "sketch_origin": "S2_UNTRUSTED_SKETCH",
        "trust_badge": "S2_UNTRUSTED_SKETCH",
        "zero_floats": True,
        "advisory_only": True,
        "can_certify_grounded": False,
        "advisory_epistemic_ceiling": "OPEN_LOCUS",
        "advisory_verdict": advisory_verdict,
        "advisory_standing": advisory_standing,
        "advisory_wall_bits": 0x05,
        "advisory_walls": ["YAN", "WEN"],
        "overall_certification": certification_firewall,
        "normative_boundary": normative_firewall,
        "sitop_graph": sitop_graph,
        "clauses": [cl.to_dict() for cl in clauses],
        "numeric_claims": [ns.to_dict() for ns in numeric_spans],
        "sentinel_verifications": [sv.to_dict() for sv in sentinel_verifications],
        "sketch_bridge": sketch_audit.to_dict(),
        "situation_cues": cues[:4],
        "wasm_verifier": wasm_verifier
        or {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": "stdlib_default",
        },
    }
