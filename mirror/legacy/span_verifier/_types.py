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


