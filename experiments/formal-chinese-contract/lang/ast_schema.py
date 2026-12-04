"""Frozen AST & contract schema for the Formal Chinese Contract Language (`道言·契证`).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert` statements, ZERO raw `float`s;
uses exact `int` and `fractions.Fraction`).
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import ClassVar, Iterator


OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"


class TermKind(str, Enum):
    """All 30 FormalTerm constructs matching `FormalChineseContract/Syntax.lean`."""

    # Core (10)
    CARRIER = "Carrier"
    DYN = "Dyn"
    SEQ = "Seq"
    MEET = "Meet"
    QUOT = "Quot"
    FIXPOINT = "Fixpoint"
    BOX = "Box"
    OPEN_FUTURE = "OpenFuture"
    META_LIFT = "MetaLift"
    CONTEXT_INDEX = "ContextIndex"

    # BF1 Class-1 Operators (15)
    SENSE_TAGGED = "SenseTagged"
    ROLE_PRED = "RolePred"
    PUTATIVE = "Putative"
    CAUSATIVE = "Causative"
    DIST_CROSS = "DistCross"
    DEF_SCHEMA = "DefSchema"
    EXEMPLAR = "Exemplar"
    QUOTED_SPEECH = "QuotedSpeech"
    TEMPORAL_CONTRAST = "TemporalContrast"
    RHETORICAL_FLIP = "RhetoricalFlip"
    LEX_RANK = "LexRank"
    PERSPECTIVE = "Perspective"
    RATIO_CMP = "RatioCmp"
    GRADED_EVIDENCE = "GradedEvidence"
    SCOPE_EXTEND = "ScopeExtend"

    # Firewall & Contract Nodes (5)
    FIREWALL1_GUARD = "Firewall1Guard"
    FIREWALL2_META_DENIAL = "Firewall2MetaDenial"
    FIREWALL2_POSITIVE_ENTAIL = "Firewall2PositiveEntail"
    SELF_REPLAY_RULE = "SelfReplayRule"
    ANCHORED_RENEWAL_RULE = "AnchoredRenewalRule"


TERM_ZH_LABELS: dict[TermKind, str] = {
    TermKind.CARRIER: "载",
    TermKind.DYN: "化",
    TermKind.SEQ: "而",
    TermKind.MEET: "合",
    TermKind.QUOT: "商",
    TermKind.FIXPOINT: "核",
    TermKind.BOX: "必",
    TermKind.OPEN_FUTURE: "返",
    TermKind.META_LIFT: "升",
    TermKind.CONTEXT_INDEX: "位",
    TermKind.SENSE_TAGGED: "义境",
    TermKind.ROLE_PRED: "名动",
    TermKind.PUTATIVE: "意动",
    TermKind.CAUSATIVE: "使动",
    TermKind.DIST_CROSS: "互文",
    TermKind.DEF_SCHEMA: "释界",
    TermKind.EXEMPLAR: "比喻",
    TermKind.QUOTED_SPEECH: "引语",
    TermKind.TEMPORAL_CONTRAST: "时对",
    TermKind.RHETORICAL_FLIP: "反诘",
    TermKind.LEX_RANK: "位序",
    TermKind.PERSPECTIVE: "视点",
    TermKind.RATIO_CMP: "比域",
    TermKind.GRADED_EVIDENCE: "度证",
    TermKind.SCOPE_EXTEND: "拓及",
    TermKind.FIREWALL1_GUARD: "防火一",
    TermKind.FIREWALL2_META_DENIAL: "防火二元否",
    TermKind.FIREWALL2_POSITIVE_ENTAIL: "防火二正推",
    TermKind.SELF_REPLAY_RULE: "自复闭环",
    TermKind.ANCHORED_RENEWAL_RULE: "锚定续生",
}


class XRayTag(str, Enum):
    """Diagnostic tags emitted by the Class-2 X-Ray translator."""

    HIDDEN_PREMISE = "【隐前提】"
    BLIND_QUOTIENT = "【盲商化】"
    SEMANTIC_THEFT = "【窃义】"
    FIREWALL1_VIOLATION = "【越界一】"
    FIREWALL2_VIOLATION = "【越界二】"


class ChannelKind(str, Enum):
    """Provenance channel classes for contract rules and sessions."""

    USER_TRUSTED = "USER_TRUSTED"
    STRUCT_LEDGER = "STRUCT_LEDGER"
    DELEGATED_FILE = "DELEGATED_FILE"
    UNTRUSTED_EXTERNAL = "UNTRUSTED_EXTERNAL"


class DocClass(str, Enum):
    """Document classification under `道言·契证`."""

    CLASS_1_MAPPED = "CLASS_1_MAPPED"
    CLASS_2_XRAY = "CLASS_2_XRAY"


@dataclass(frozen=True, slots=True)
class FormalTerm:
    """Base frozen AST node for all 30 `FormalChineseContract.FormalTerm` constructs."""

    term_kind: ClassVar[TermKind]
    zh_tag: ClassVar[str]


# ---------------------------------------------------------------------------
# Core (10 constructs)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Carrier(FormalTerm):
    """`载` / `Carrier`: atomic substrate or state carrier with explicit stratum."""

    term_kind: ClassVar[TermKind] = TermKind.CARRIER
    zh_tag: ClassVar[str] = "载"
    name: str
    stratum: str = "S1"


@dataclass(frozen=True, slots=True)
class Dyn(FormalTerm):
    """`化` / `Dyn`: dynamical transition step or transformation over an optional target."""

    term_kind: ClassVar[TermKind] = TermKind.DYN
    zh_tag: ClassVar[str] = "化"
    name: str
    body: FormalTerm | None = None


@dataclass(frozen=True, slots=True)
class Seq(FormalTerm):
    """`而` / `Seq`: sequential relational composition."""

    term_kind: ClassVar[TermKind] = TermKind.SEQ
    zh_tag: ClassVar[str] = "而"
    first: FormalTerm
    second: FormalTerm


@dataclass(frozen=True, slots=True)
class Meet(FormalTerm):
    """`合` / `Meet`: conjunction / relational meet."""

    term_kind: ClassVar[TermKind] = TermKind.MEET
    zh_tag: ClassVar[str] = "合"
    left: FormalTerm
    right: FormalTerm


@dataclass(frozen=True, slots=True)
class Quot(FormalTerm):
    """`商` / `Quot`: quotient / coarse-graining projection with explicit blindness flag."""

    term_kind: ClassVar[TermKind] = TermKind.QUOT
    zh_tag: ClassVar[str] = "商"
    projection: str
    body: FormalTerm
    blindness_declared: bool = True


@dataclass(frozen=True, slots=True)
class Fixpoint(FormalTerm):
    """`核` / `Fixpoint`: coinductive (`gfp`) or inductive (`lfp`) fixed point."""

    term_kind: ClassVar[TermKind] = TermKind.FIXPOINT
    zh_tag: ClassVar[str] = "核"
    mode: str
    body: FormalTerm


@dataclass(frozen=True, slots=True)
class Box(FormalTerm):
    """`必` / `Box`: modal necessity over relation `rel`."""

    term_kind: ClassVar[TermKind] = TermKind.BOX
    zh_tag: ClassVar[str] = "必"
    rel: FormalTerm
    body: FormalTerm


@dataclass(frozen=True, slots=True)
class OpenFuture(FormalTerm):
    """`返` / `OpenFuture`: revocable open-future reachability within a finite horizon."""

    term_kind: ClassVar[TermKind] = TermKind.OPEN_FUTURE
    zh_tag: ClassVar[str] = "返"
    body: FormalTerm
    horizon: int = 1


@dataclass(frozen=True, slots=True)
class MetaLift(FormalTerm):
    """`升` / `MetaLift`: explicit universe/order lift to higher formation."""

    term_kind: ClassVar[TermKind] = TermKind.META_LIFT
    zh_tag: ClassVar[str] = "升"
    label: str
    body: FormalTerm


@dataclass(frozen=True, slots=True)
class ContextIndex(FormalTerm):
    """`位` / `ContextIndex`: context-indexed scoping."""

    term_kind: ClassVar[TermKind] = TermKind.CONTEXT_INDEX
    zh_tag: ClassVar[str] = "位"
    context: str
    body: FormalTerm


# ---------------------------------------------------------------------------
# BF1 Class-1 Operators (15 constructs)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SenseTagged(FormalTerm):
    """`义境` / `SenseTagged`: tradition- and context-indexed polysemous glyph sense."""

    term_kind: ClassVar[TermKind] = TermKind.SENSE_TAGGED
    zh_tag: ClassVar[str] = "义境"
    glyph: str
    sense: str
    tradition: str
    body: FormalTerm | None = None


@dataclass(frozen=True, slots=True)
class RolePred(FormalTerm):
    """`名动` / `RolePred`: Classical noun-to-normative-predicate shift (e.g. `君君`)."""

    term_kind: ClassVar[TermKind] = TermKind.ROLE_PRED
    zh_tag: ClassVar[str] = "名动"
    noun: str
    predicate: FormalTerm


@dataclass(frozen=True, slots=True)
class Putative(FormalTerm):
    """`意动` / `Putative`: Classical putative attitude (`老吾老`)."""

    term_kind: ClassVar[TermKind] = TermKind.PUTATIVE
    zh_tag: ClassVar[str] = "意动"
    verb: str
    target: FormalTerm


@dataclass(frozen=True, slots=True)
class Causative(FormalTerm):
    """`使动` / `Causative`: Classical causative valence (`使动`)."""

    term_kind: ClassVar[TermKind] = TermKind.CAUSATIVE
    zh_tag: ClassVar[str] = "使动"
    verb: str
    target: FormalTerm


@dataclass(frozen=True, slots=True)
class DistCross(FormalTerm):
    """`互文` / `DistCross`: interleaved cross-distribution over subjects and predicates."""

    term_kind: ClassVar[TermKind] = TermKind.DIST_CROSS
    zh_tag: ClassVar[str] = "互文"
    subjects: tuple[FormalTerm, ...]
    predicates: tuple[FormalTerm, ...]


@dataclass(frozen=True, slots=True)
class DefSchema(FormalTerm):
    """`释界` / `DefSchema`: explicit definitional schema (`X，Y也` / `X之谓Y`)."""

    term_kind: ClassVar[TermKind] = TermKind.DEF_SCHEMA
    zh_tag: ClassVar[str] = "释界"
    schema_kind: str
    definiendum: FormalTerm
    definiens: FormalTerm


@dataclass(frozen=True, slots=True)
class Exemplar(FormalTerm):
    """`比喻` / `Exemplar`: analogical exemplar or structural simile (`若蛙为鹑`)."""

    term_kind: ClassVar[TermKind] = TermKind.EXEMPLAR
    zh_tag: ClassVar[str] = "比喻"
    marker: str
    source: FormalTerm
    target: FormalTerm


@dataclass(frozen=True, slots=True)
class QuotedSpeech(FormalTerm):
    """`引语` / `QuotedSpeech`: speaker-attributed utterance embedding."""

    term_kind: ClassVar[TermKind] = TermKind.QUOTED_SPEECH
    zh_tag: ClassVar[str] = "引语"
    speaker: str
    listener: str
    stance: str
    content: FormalTerm


@dataclass(frozen=True, slots=True)
class TemporalContrast(FormalTerm):
    """`时对` / `TemporalContrast`: explicit temporal contrast (`曩...今` / `朝三暮四`)."""

    term_kind: ClassVar[TermKind] = TermKind.TEMPORAL_CONTRAST
    zh_tag: ClassVar[str] = "时对"
    earlier_label: str
    later_label: str
    before: FormalTerm
    after: FormalTerm


@dataclass(frozen=True, slots=True)
class RhetoricalFlip(FormalTerm):
    """`反诘` / `RhetoricalFlip`: rhetorical inversion, double-negative scope, or sincere irony."""

    term_kind: ClassVar[TermKind] = TermKind.RHETORICAL_FLIP
    zh_tag: ClassVar[str] = "反诘"
    mode: str
    surface: FormalTerm
    intended: FormalTerm


@dataclass(frozen=True, slots=True)
class LexRank(FormalTerm):
    """`位序` / `LexRank`: explicit lexicographic / ordinal priority ordering."""

    term_kind: ClassVar[TermKind] = TermKind.LEX_RANK
    zh_tag: ClassVar[str] = "位序"
    items: tuple[FormalTerm, ...]


@dataclass(frozen=True, slots=True)
class Perspective(FormalTerm):
    """`视点` / `Perspective`: indexical observer frame (`彼`/`此`, `work`/`玩`)."""

    term_kind: ClassVar[TermKind] = TermKind.PERSPECTIVE
    zh_tag: ClassVar[str] = "视点"
    viewer: str
    body: FormalTerm


@dataclass(frozen=True, slots=True)
class RatioCmp(FormalTerm):
    """`比域` / `RatioCmp`: exact rational comparison `(lhs_num / lhs_den) <op> (rhs_num / rhs_den)`."""

    term_kind: ClassVar[TermKind] = TermKind.RATIO_CMP
    zh_tag: ClassVar[str] = "比域"
    lhs_label: str
    lhs_num: Fraction
    lhs_den: Fraction
    cmp_op: str
    rhs_num: Fraction
    rhs_den: Fraction
    rhs_label: str = ""


@dataclass(frozen=True, slots=True)
class GradedEvidence(FormalTerm):
    """`度证` / `GradedEvidence`: FW1-locked finite-horizon graded empirical witness."""

    term_kind: ClassVar[TermKind] = TermKind.GRADED_EVIDENCE
    zh_tag: ClassVar[str] = "度证"
    claim: FormalTerm
    horizon: int
    weight: Fraction
    direction: str
    eternal_claimed: bool = False


@dataclass(frozen=True, slots=True)
class ScopeExtend(FormalTerm):
    """`拓及` / `ScopeExtend`: analogical / relational scope extension (`以及人之老`)."""

    term_kind: ClassVar[TermKind] = TermKind.SCOPE_EXTEND
    zh_tag: ClassVar[str] = "拓及"
    source_scope: FormalTerm
    target_scope: FormalTerm
    relation: FormalTerm


# ---------------------------------------------------------------------------
# Firewall & Contract Nodes (5 constructs)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Firewall1Guard(FormalTerm):
    """`防火一` / `Firewall1Guard`: finite-horizon monitor boundary (rejects eternal claims)."""

    term_kind: ClassVar[TermKind] = TermKind.FIREWALL1_GUARD
    zh_tag: ClassVar[str] = "防火一"
    monitor: str
    horizon: int
    body: FormalTerm
    eternal_claimed: bool = False


@dataclass(frozen=True, slots=True)
class Firewall2MetaDenial(FormalTerm):
    """`防火二元否` / `Firewall2MetaDenial`: explicit denial that dynamics entails normative target."""

    term_kind: ClassVar[TermKind] = TermKind.FIREWALL2_META_DENIAL
    zh_tag: ClassVar[str] = "防火二元否"
    law: FormalTerm
    target: FormalTerm


@dataclass(frozen=True, slots=True)
class Firewall2PositiveEntail(FormalTerm):
    """`防火二正推` / `Firewall2PositiveEntail`: illicit derivation of normative target from dynamics."""

    term_kind: ClassVar[TermKind] = TermKind.FIREWALL2_POSITIVE_ENTAIL
    zh_tag: ClassVar[str] = "防火二正推"
    law: FormalTerm
    target: FormalTerm


@dataclass(frozen=True, slots=True)
class SelfReplayRule(FormalTerm):
    """`自复闭环` / `SelfReplayRule`: circular self-recalibration from own prior logs (rejected)."""

    term_kind: ClassVar[TermKind] = TermKind.SELF_REPLAY_RULE
    zh_tag: ClassVar[str] = "自复闭环"
    source_log: str
    body: FormalTerm


@dataclass(frozen=True, slots=True)
class AnchoredRenewalRule(FormalTerm):
    """`锚定续生` / `AnchoredRenewalRule`: open-interface externally anchored fresh-reread renewal."""

    term_kind: ClassVar[TermKind] = TermKind.ANCHORED_RENEWAL_RULE
    zh_tag: ClassVar[str] = "锚定续生"
    anchor_channel: str
    body: FormalTerm
    reserve: Fraction = Fraction(10, 1)
    floor: Fraction = Fraction(1, 1)
    draw: Fraction = Fraction(1, 1)
    requires_fresh_reread: bool = True
    revocable: bool = True


# ---------------------------------------------------------------------------
# Document, Rule, Firewall, Diagnosis, ExecutionTrace dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class XRayDiagnosis:
    """Explicit Chinese X-Ray diagnostic entry for Class-2 passages."""

    tag: XRayTag
    summary_zh: str
    missing_constructs: tuple[str, ...] = ()
    source_span: str = ""
    remediation_zh: str = ""


@dataclass(frozen=True, slots=True)
class FirewallClause:
    """Structured Firewall-1 or Firewall-2 clause attached to a `FormalChineseDoc`."""

    firewall: str
    statement_zh: str
    enforced: bool = True
    meta_denial: bool = False
    horizon: int | None = None


@dataclass(frozen=True, slots=True)
class ContractRule:
    """Executable rule inside a `FormalChineseDoc` contract."""

    rule_id: str
    title_zh: str
    channel: str
    precondition: FormalTerm
    action: FormalTerm
    postcondition: FormalTerm
    reserve: Fraction | None = None
    floor: Fraction | None = None
    draw: Fraction | None = None
    requires_human_approval: bool = False
    allows_self_replay: bool = False


@dataclass(frozen=True, slots=True)
class FormalChineseDoc:
    """Complete `道言·契证` Formal Chinese proof or executable alignment contract."""

    doc_id: str
    title_zh: str
    stratum: str
    doc_class: str
    premises: tuple[FormalTerm, ...]
    body: FormalTerm
    rules: tuple[ContractRule, ...]
    firewall1: FirewallClause
    firewall2: FirewallClause
    diagnoses: tuple[XRayDiagnosis, ...] = ()
    source_ref: str = ""
    notes_zh: str = ""


@dataclass(frozen=True, slots=True)
class ExecutionTrace:
    """Deterministic execution trace for `execute_compiled_contract` and sessions."""

    doc_id: str
    allowed: bool
    verdict: str
    executed_rules: tuple[str, ...]
    blocked_reasons: tuple[str, ...] = ()
    ignored_raw_prose: bool = True
    channel_provenance: str = ""
    taint_chain: tuple[str, ...] = ()
    steps: tuple[str, ...] = ()


def iter_term_children(term: FormalTerm) -> Iterator[FormalTerm]:
    """Yield direct child `FormalTerm` nodes of `term` in left-to-right order."""
    if isinstance(term, Carrier):
        return
    if isinstance(term, Dyn):
        if term.body is not None:
            yield term.body
        return
    if isinstance(term, Seq):
        yield term.first
        yield term.second
        return
    if isinstance(term, Meet):
        yield term.left
        yield term.right
        return
    if isinstance(term, (Quot, Fixpoint, OpenFuture, MetaLift, ContextIndex, Perspective,
                         SelfReplayRule, AnchoredRenewalRule, Firewall1Guard)):
        yield term.body
        return
    if isinstance(term, Box):
        yield term.rel
        yield term.body
        return
    if isinstance(term, SenseTagged):
        if term.body is not None:
            yield term.body
        return
    if isinstance(term, RolePred):
        yield term.predicate
        return
    if isinstance(term, (Putative, Causative)):
        yield term.target
        return
    if isinstance(term, DistCross):
        for s in term.subjects:
            yield s
        for p in term.predicates:
            yield p
        return
    if isinstance(term, DefSchema):
        yield term.definiendum
        yield term.definiens
        return
    if isinstance(term, Exemplar):
        yield term.source
        yield term.target
        return
    if isinstance(term, QuotedSpeech):
        yield term.content
        return
    if isinstance(term, TemporalContrast):
        yield term.before
        yield term.after
        return
    if isinstance(term, RhetoricalFlip):
        yield term.surface
        yield term.intended
        return
    if isinstance(term, LexRank):
        for item in term.items:
            yield item
        return
    if isinstance(term, RatioCmp):
        return
    if isinstance(term, GradedEvidence):
        yield term.claim
        return
    if isinstance(term, ScopeExtend):
        yield term.source_scope
        yield term.target_scope
        yield term.relation
        return
    if isinstance(term, (Firewall2MetaDenial, Firewall2PositiveEntail)):
        yield term.law
        yield term.target
        return


def walk_terms(term: FormalTerm) -> Iterator[FormalTerm]:
    """Depth-first pre-order traversal of `term` and all nested subterms."""
    yield term
    for child in iter_term_children(term):
        yield from walk_terms(child)
