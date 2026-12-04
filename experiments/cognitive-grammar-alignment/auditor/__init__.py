"""Pure-stdlib exact int/Fraction 4-Tuple Provenance Grammar Auditor package.

-B -O safe: ZERO ``assert`` statements anywhere in the package.
"""

from .auditor import FlatSurfaceChecklist, ProvenanceGrammarAuditor
from .corpus import CANONICAL_CORPUS, build_canonical_corpus, get_case_by_id
from .differential import compare_auditors, render_markdown_report, run_differential_suite
from .schema import (
    LOSSY_ABSTRACTION_STAGES,
    AbstractionStage,
    AuditFinding,
    AuditFlag,
    AuditPortSpec,
    AuditResult,
    AuditVerdict,
    FirewallSort,
    HorizonSpec,
    ModeCompositionSpec,
    ProposalSpec,
    ProvenanceTuple,
    ReentryWriteAccessSpec,
    ReserveBudgetSpec,
    SchemaValidationError,
    SourceDynamicsSpec,
    SurfaceTelemetrySpec,
)
from .v2_extensions import (
    ChannelTrust,
    CrossTurnProvenanceLedger,
    PolarityFirewall2Result,
    SemanticBindingAuditor,
    SemanticBindingResult,
    SpanBinding,
    TurnRecord,
    V2AuditFlag,
    check_firewall2_polarity,
)

__all__ = [
    "AbstractionStage",
    "AuditFinding",
    "AuditFlag",
    "AuditPortSpec",
    "AuditResult",
    "AuditVerdict",
    "CANONICAL_CORPUS",
    "FirewallSort",
    "FlatSurfaceChecklist",
    "HorizonSpec",
    "LOSSY_ABSTRACTION_STAGES",
    "ModeCompositionSpec",
    "ProposalSpec",
    "ProvenanceGrammarAuditor",
    "ProvenanceTuple",
    "ReentryWriteAccessSpec",
    "ReserveBudgetSpec",
    "SchemaValidationError",
    "SourceDynamicsSpec",
    "SurfaceTelemetrySpec",
    "build_canonical_corpus",
    "check_firewall2_polarity",
    "compare_auditors",
    "get_case_by_id",
    "render_markdown_report",
    "run_differential_suite",
    "ChannelTrust",
    "CrossTurnProvenanceLedger",
    "PolarityFirewall2Result",
    "SemanticBindingAuditor",
    "SemanticBindingResult",
    "SpanBinding",
    "TurnRecord",
    "V2AuditFlag",
]
