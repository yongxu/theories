"""Compositional Situation-Refinement & Tri-Partition Engine (`WFB1` Phase 1A shim).

Thin compatibility facade re-exporting the production implementation in
``daoli.semantic_compiler.refinement`` with zero logic duplication.

Safety invariants:
- Pure Python 3.11+ stdlib only.
- Safe under ``python3 -B -O -W error`` (zero bare ``assert`` statements,
  zero ``float`` literals).
- Preserves Dual Non-Entailment (``验 ⊭`` -> ``NEVER_CERTIFIED_BY_FINITE_LOGS``)
  and Rule 2 radical honesty (``unmapped_yet = ["如"]``, never dead character).
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.dont_write_bytecode = True

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli.semantic_compiler.refinement import (  # noqa: E402, F401
    BUILTIN_CORE_GLYPHS,
    BUILTIN_GLYPH_FRAMES,
    DEFAULT_BASIS_TABLE_PATH,
    DEFAULT_FW2_NORMATIVE_GLYPHS,
    DEFAULT_IDIOM_DRIFT_COMPOUNDS,
    DEFAULT_UNMAPPED_YET_GLYPHS,
    OVERALL_CERTIFICATION,
    TRAD_TO_SIMP_MAP,
    BasisTable,
    ClauseSpec,
    ComposedExpression,
    ExpressionFate,
    FiberAnalysis,
    FiberStatus,
    FieldConstraint,
    GuidanceInput,
    GuidanceKind,
    GuidanceResolutionReport,
    NeedsGuidanceSlot,
    OmissionRecord,
    PartitionBucket,
    PartitionItem,
    ScopeGuard,
    SituationCondition,
    SituationModel,
    SituationWorld,
    TriPartitionResult,
    analyze_sem_expr_tri_partition,
    analyze_tri_partition,
    inspect_sem_expr_underspecification,
    load_default_basis_table,
    normalize_classical_text,
    parse_wen_expression,
    resolve_guidance,
    validate_and_load_basis_table,
)

__all__ = [
    "BUILTIN_CORE_GLYPHS",
    "BUILTIN_GLYPH_FRAMES",
    "BasisTable",
    "ClauseSpec",
    "ComposedExpression",
    "DEFAULT_BASIS_TABLE_PATH",
    "DEFAULT_FW2_NORMATIVE_GLYPHS",
    "DEFAULT_IDIOM_DRIFT_COMPOUNDS",
    "DEFAULT_UNMAPPED_YET_GLYPHS",
    "ExpressionFate",
    "FiberAnalysis",
    "FiberStatus",
    "FieldConstraint",
    "GuidanceInput",
    "GuidanceKind",
    "GuidanceResolutionReport",
    "NeedsGuidanceSlot",
    "OVERALL_CERTIFICATION",
    "OmissionRecord",
    "PartitionBucket",
    "PartitionItem",
    "ScopeGuard",
    "SituationCondition",
    "SituationModel",
    "SituationWorld",
    "TRAD_TO_SIMP_MAP",
    "TriPartitionResult",
    "analyze_sem_expr_tri_partition",
    "analyze_tri_partition",
    "inspect_sem_expr_underspecification",
    "load_default_basis_table",
    "normalize_classical_text",
    "parse_wen_expression",
    "resolve_guidance",
    "validate_and_load_basis_table",
]
