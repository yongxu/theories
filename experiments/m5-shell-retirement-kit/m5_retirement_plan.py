#!/usr/bin/env python3
"""M5 19-Shell Atomic Retirement Kit (`EXACT_LEAN=0`, pure stdlib, `-O`-safe).

Builds a deterministic, audit-ready machine-readable migration manifest and
tempdir dry-run simulator for retiring all 19 `compat-alias` forwarding shells
(`ObservationalFidelity`, `FiniteProbKrylov`, `PassThrough`, and the 16
`LayerJoins.*` shells) the instant `UFOLD1` lands at Solo `-j 1` Slot 7.

Strictly read-only against the live repository checkout (`EXACT_LEAN=0`: ZERO
`lean`/`lake` calls, ZERO `.lake` copies, ZERO edits outside
`experiments/m5-shell-retirement-kit/`).
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
from typing import Any

LEAN_REL_ROOT = Path("experiments/integrated-correction/general-framework/generative-basis/lean")
DEFAULT_MANIFEST_REL = Path("experiments/m5-shell-retirement-kit/results/m5_retirement_manifest.json")
FREEZE_SPEC_REL = Path("_process/FOUNDATION-FREEZE-v1.json")
FREEZE_TEST_REL = Path("tools/research/tests/test_foundation_freeze.py")
ZH_EDITIONS_REL = Path("_process/navigation/zh-editions.json")
SUBTRACTION_REPORT_REL = Path("experiments/rule9-subtraction-audit/results/subtraction_report.json")

SHELL_DIRS: tuple[str, ...] = (
    "observational-fidelity",
    "finite-prob-krylov",
    "pass-through",
    "layer-joins",
)

SHELL_LAKE_LIBS: tuple[str, ...] = (
    "FiniteProbKrylov",
    "ObservationalFidelity",
    "LayerJoins",
    "PassThrough",
)

SHELL_DIR_PATH_RE = re.compile(
    r"(?:(?:observational-fidelity|finite-prob-krylov|pass-through|layer-joins)/|"
    r"\bLayerJoins/[A-Za-z0-9_]+\.lean\b|"
    r"\bPassThrough/[A-Za-z0-9_]+\.lean\b|"
    r"""['"](?:observational-fidelity|finite-prob-krylov|pass-through|layer-joins)['"])"""
)

LEAN_SHELL_IMPORT_RE = re.compile(
    r"^\s*import\s+(?:ObservationalFidelity|FiniteProbKrylov|PassThrough(?:\.\w+)?|LayerJoins(?:\.\w+)?)\b"
)

CORE_LAKE_LIBS = frozenset({
    "GenerativeCore",
    "RelationalRenewal",
    "InquirySufficiency",
    "ScientificInquiryNecessity",
    "SupportNecessity",
    "BecomingKernel",
    "BecomingSpine",
    "Becoming",
})

FROZEN_LEGACY_RECEIPT_DIRS = frozenset({
    "acquired-perspective",
    "becoming-spec-check",
    "conditional",
    "deeper",
    "encounter-entry",
    "inquiry-root",
    "learning",
    "naturalism",
    "systems-complexity",
    "universal-ethics",
})

NON_PACKAGE_LEAN_DIRS = frozenset({
    "becoming-spec",
    "periphery-mathlib-pin",
})

LAYER_RANK: dict[str, int] = {
    "L0-kernel": 0,
    "L1-discrete": 1,
    "L0-universal": 2,
    "L2-continuous": 3,
    "L3-operator": 4,
    "L1-L3-constructive": 5,
    "bridges-domain": 6,
    "bridges-legacy": 7,
}


@dataclass(frozen=True)
class CanonicalMapping:
    """Canonical mother target for one compat-alias shell module."""

    shell_module: str
    shell_source: str
    shell_checker: str
    shell_receipt: str
    canonical_import: str
    canonical_source: str
    canonical_checker: str
    canonical_receipt: str
    preserved_namespaces: tuple[str, ...]


SHELL_CANONICAL_MAP: tuple[CanonicalMapping, ...] = (
    CanonicalMapping(
        shell_module="FiniteProbKrylov",
        shell_source="finite-prob-krylov/FiniteProbKrylov.lean",
        shell_checker="finite-prob-krylov/check_finite_prob_krylov.py",
        shell_receipt="finite-prob-krylov/finite-prob-krylov-verification.json",
        canonical_import="ProbabilityCore.FiniteProbKrylov",
        canonical_source="probability-core/ProbabilityCore/FiniteProbKrylov.lean",
        canonical_checker="probability-core/check_probability_core.py",
        canonical_receipt="probability-core/probability-core-verification.json",
        preserved_namespaces=("FiniteProb", "FiniteKrylov", "ProbabilityCore"),
    ),
    CanonicalMapping(
        shell_module="ObservationalFidelity",
        shell_source="observational-fidelity/ObservationalFidelity.lean",
        shell_checker="observational-fidelity/check_observational_fidelity.py",
        shell_receipt="observational-fidelity/observational-fidelity-verification.json",
        canonical_import="ObservationalChannels.ObservationalFidelity",
        canonical_source="observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        canonical_checker="observational-channels/check_observational_channels.py",
        canonical_receipt="observational-channels/observational-channels-verification.json",
        preserved_namespaces=("ObservationalFidelity",),
    ),
    CanonicalMapping(
        shell_module="PassThrough",
        shell_source="pass-through/PassThrough.lean",
        shell_checker="pass-through/check_pass_through.py",
        shell_receipt="pass-through/pass-through-verification.json",
        canonical_import="RealDynamics.OperationalDichotomy",
        canonical_source="real-dynamics/RealDynamics/OperationalDichotomy.lean",
        canonical_checker="real-dynamics/check_real_dynamics.py",
        canonical_receipt="real-dynamics/real-dynamics-verification.json",
        preserved_namespaces=("PassThrough",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.SureSafety",
        shell_source="layer-joins/LayerJoins/SureSafety.lean",
        shell_checker="layer-joins/check_sure_safety.py",
        shell_receipt="layer-joins/sure-safety-verification.json",
        canonical_import="ObservationalChannels.SureSafety",
        canonical_source="observational-channels/ObservationalChannels/SureSafety.lean",
        canonical_checker="observational-channels/check_observational_channels.py",
        canonical_receipt="observational-channels/observational-channels-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.SharpCompatibility",
        shell_source="layer-joins/LayerJoins/SharpCompatibility.lean",
        shell_checker="layer-joins/check_sharp_compatibility.py",
        shell_receipt="layer-joins/sharp-compatibility-verification.json",
        canonical_import="QuantumOperatorLayer.SharpCompatibility",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/SharpCompatibility.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.ContextJoin",
        shell_source="layer-joins/LayerJoins/ContextJoin.lean",
        shell_checker="layer-joins/check_context_join.py",
        shell_receipt="layer-joins/context-join-verification.json",
        canonical_import="QuantumOperatorLayer.ContextJoin",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/ContextJoin.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.DiagonalImage",
        shell_source="layer-joins/LayerJoins/DiagonalImage.lean",
        shell_checker="layer-joins/check_diagonal_image.py",
        shell_receipt="layer-joins/diagonal-image-verification.json",
        canonical_import="QuantumOperatorLayer.DiagonalImage",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/DiagonalImage.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.ClassicalFamilies",
        shell_source="layer-joins/LayerJoins/ClassicalFamilies.lean",
        shell_checker="layer-joins/check_classical_families.py",
        shell_receipt="layer-joins/classical-families-verification.json",
        canonical_import="QuantumOperatorLayer.ClassicalFamilies",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/ClassicalFamilies.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.PairwiseTables",
        shell_source="layer-joins/LayerJoins/PairwiseTables.lean",
        shell_checker="layer-joins/check_pairwise_tables.py",
        shell_receipt="layer-joins/pairwise-tables-verification.json",
        canonical_import="OperationalSpace.Cones.PairwiseTables",
        canonical_source="operational-space/OperationalSpace/Cones/PairwiseTables.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.GeneratedCones",
        shell_source="layer-joins/LayerJoins/GeneratedCones.lean",
        shell_checker="layer-joins/check_generated_cones.py",
        shell_receipt="layer-joins/generated-cones-verification.json",
        canonical_import="OperationalSpace.Cones.GeneratedCones",
        canonical_source="operational-space/OperationalSpace/Cones/GeneratedCones.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.FiniteSeparation",
        shell_source="layer-joins/LayerJoins/FiniteSeparation.lean",
        shell_checker="layer-joins/check_finite_separation.py",
        shell_receipt="layer-joins/finite-separation-verification.json",
        canonical_import="OperationalSpace.Cones.FiniteSeparation",
        canonical_source="operational-space/OperationalSpace/Cones/FiniteSeparation.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.FinitelyGeneratedCones",
        shell_source="layer-joins/LayerJoins/FinitelyGeneratedCones.lean",
        shell_checker="layer-joins/check_finitely_generated_cones.py",
        shell_receipt="layer-joins/finitely-generated-cones-verification.json",
        canonical_import="OperationalSpace.Cones.FinitelyGeneratedCones",
        canonical_source="operational-space/OperationalSpace/Cones/FinitelyGeneratedCones.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.DualClosed",
        shell_source="layer-joins/LayerJoins/DualClosed.lean",
        shell_checker="layer-joins/check_dual_closed.py",
        shell_receipt="layer-joins/dual-closed-verification.json",
        canonical_import="OperationalSpace.Cones.DualClosed",
        canonical_source="operational-space/OperationalSpace/Cones/DualClosed.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.ClosedCones",
        shell_source="layer-joins/LayerJoins/ClosedCones.lean",
        shell_checker="layer-joins/check_closed_cones.py",
        shell_receipt="layer-joins/closed-cones-verification.json",
        canonical_import="OperationalSpace.Cones.ClosedCones",
        canonical_source="operational-space/OperationalSpace/Cones/ClosedCones.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.DiscCone",
        shell_source="layer-joins/LayerJoins/DiscCone.lean",
        shell_checker="layer-joins/check_disc_cone.py",
        shell_receipt="layer-joins/disc-cone-verification.json",
        canonical_import="OperationalSpace.Cones.DiscCone",
        canonical_source="operational-space/OperationalSpace/Cones/DiscCone.lean",
        canonical_checker="operational-space/check_operational_space.py",
        canonical_receipt="operational-space/operational-space-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.QuantumCone",
        shell_source="layer-joins/LayerJoins/QuantumCone.lean",
        shell_checker="layer-joins/check_quantum_cone.py",
        shell_receipt="layer-joins/quantum-cone-verification.json",
        canonical_import="QuantumOperatorLayer.QuantumCone",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/QuantumCone.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.PauliCompatibility",
        shell_source="layer-joins/LayerJoins/PauliCompatibility.lean",
        shell_checker="layer-joins/check_pauli_compatibility.py",
        shell_receipt="layer-joins/pauli-compatibility-verification.json",
        canonical_import="QuantumOperatorLayer.PauliCompatibility",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/PauliCompatibility.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.Dephasing",
        shell_source="layer-joins/LayerJoins/Dephasing.lean",
        shell_checker="layer-joins/check_dephasing.py",
        shell_receipt="layer-joins/dephasing-verification.json",
        canonical_import="QuantumOperatorLayer.Dephasing",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
    CanonicalMapping(
        shell_module="LayerJoins.GlobalTables",
        shell_source="layer-joins/LayerJoins/GlobalTables.lean",
        shell_checker="layer-joins/check_global_tables.py",
        shell_receipt="layer-joins/global-tables-verification.json",
        canonical_import="QuantumOperatorLayer.GlobalTables",
        canonical_source="quantum-operator-layer/QuantumOperatorLayer/GlobalTables.lean",
        canonical_checker="quantum-operator-layer/check_quantum_operator_layer.py",
        canonical_receipt="quantum-operator-layer/quantum-operator-layer-verification.json",
        preserved_namespaces=("LayerJoins",),
    ),
)

# Additional non-manifest shell wrappers/sub-shells deleted inside the 4 shell directories
EXTRA_SHELL_LEAN_REWRITES: dict[str, str] = {
    "layer-joins/LayerJoins.lean": "quantum-operator-layer/QuantumOperatorLayer.lean",
    "pass-through/PassThrough/OperationalDichotomy.lean": "real-dynamics/RealDynamics/OperationalDichotomy.lean",
    "pass-through/PassThrough/WaldChernoffBridge.lean": "constructive-synthesis/ConstructiveSynthesis/PassThroughWaldBridge.lean",
    "pass-through/PassThrough/ContinualWeightFlow.lean": "constructive-synthesis/ConstructiveSynthesis/ContinualWeightFlowBridge.lean",
    "pass-through/test_pass_through_tampers.py": "real-dynamics/check_real_dynamics.py",
    "test_pass_through_tampers.py": "check_real_dynamics.py",
    "LayerJoins/Dephasing.lean": "QuantumOperatorLayer/Dephasing.lean",
    "`layer-joins/`": "`quantum-operator-layer/`",
}

UFOLD1_CALLER_REWIRES: tuple[tuple[str, str, str], ...] = (
    (
        "crypto-closure/CryptoClosure/ComputationalIndistinguishability.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "crypto-closure/CryptoClosure/ThresholdAndAPSBridge.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "polytime-oversight/PolyTimeOversight/AsymptoticIndistinguishability.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "polytime-oversight/PolyTimeOversight/OversightBlindnessAndDelegation.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "probability-closure/ProbabilityClosure/CausalSCM.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "probability-closure/ProbabilityClosure/DriftCoupling.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "probability-closure/ProbabilityClosure/SequentialDetection.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "quantitative-transfer/QuantitativeTransfer.lean",
        "import ObservationalFidelity",
        "import ObservationalChannels.ObservationalFidelity",
    ),
    (
        "daoli-l2/DaoliL2HostBridge.lean",
        "import FiniteProbKrylov",
        "import ProbabilityCore.FiniteProbKrylov",
    ),
    (
        "endogenous-discovery/EndogenousDiscovery/DistributionalWall.lean",
        "import FiniteProbKrylov",
        "import ProbabilityCore.FiniteProbKrylov",
    ),
    (
        "survival-distinguishability/SurvivalDistinguishability.lean",
        "import FiniteProbKrylov",
        "import ProbabilityCore.FiniteProbKrylov",
    ),
)

AFFECTED_RECORD_FILES: tuple[str, ...] = (
    "theories/becoming/results/records/dephasing-image-and-effect-compatibility.json",
    "theories/becoming/results/records/every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root.json",
    "theories/becoming/results/records/finite-probability-and-krylov-foundation.json",
    "theories/becoming/results/records/joins-between-the-layers.json",
    "theories/becoming/results/records/observational-fidelity-and-multi-regime-error.json",
    "theories/becoming/results/records/one-picture-across-contexts.json",
    "theories/becoming/results/records/pairwise-tables-and-independent-generating-points.json",
)

AFFECTED_PAPER_FILES: tuple[str, ...] = (
    "papers/beyond-prestated-frames/companion/DOSSIER-FORMAL-S1-PT-FS.md",
    "papers/beyond-prestated-frames/companion/REFEREE-GUIDE.md",
    "papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md",
    "papers/knowing-from-within/companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md",
    "papers/knowing-from-within/companion/DOSSIER-FORMAL.md",
    "papers/knowing-from-within/companion/REFEREE-GUIDE.md",
    "papers/knowing-from-within/paper1-immanent-modeling-and-monitors.md",
)

HC1_DEFERRED_FRONT_DOCS: tuple[str, ...] = (
    "theories/becoming/ALIGNMENT-FOUNDATION.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
    "theories/becoming/KERNEL.md",
    "theories/becoming/KERNEL.zh.md",
)

NON_FRONT_AUTHORED_DOCS: tuple[str, ...] = (
    "theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md",
    "theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md",
    "theories/becoming/topics/FLAGSHIP-SPINE-GUIDE.md",
    "theories/becoming/topics/FLAGSHIP-SPINE-GUIDE.zh.md",
    "theories/becoming/review/ALIGNMENT-ADDENDUM-2026-11.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/README.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/README.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/PAPER-ATTACK.md",
)

AFFECTED_AUTHORED_DOCS: tuple[str, ...] = (
    *HC1_DEFERRED_FRONT_DOCS,
    *NON_FRONT_AUTHORED_DOCS,
)

PROSE_AND_COUNT_UPDATE_DOCS: tuple[dict[str, str], ...] = (
    {
        "path": "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
        "token": "LayerJoins",
        "reason": "Stale pre-M5 periphery total count, PassThrough, and 16 LayerJoins.* listing in Step 2 auditor checklist.",
    },
    {
        "path": "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
        "token": "LayerJoins",
        "reason": "Chinese mirror of HUMAN-AUDIT-GUIDE.md Step 2 periphery total count, PassThrough, and 16 LayerJoins.* listing (tracked in zh-editions.json).",
    },
    {
        "path": "theories/becoming/topics/CANONICAL-MAP.md",
        "token": "LayerJoins",
        "reason": "Stale pre-M5 Tier-B module count and PassThrough/FiniteProbKrylov/16 LayerJoins.* summary at L150.",
    },
    {
        "path": "theories/becoming/topics/CANONICAL-MAP.zh.md",
        "token": "LayerJoins",
        "reason": "Chinese mirror of CANONICAL-MAP.md Tier-B summary at L150 (tracked in zh-editions.json).",
    },
)

PRESERVED_NEGATIVE_FIXTURES: tuple[dict[str, str], ...] = (
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/test_endogenous_discovery_tampers.py",
        "token": "import ObservationalFidelity",
        "reason": "L1 negative tamper fixture asserting L1 rejects L2 imports (UFOLD1 Trap #4: keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/check_probability_closure.py",
        "token": '"ObservationalFidelity"',
        "reason": "L1_FORBIDDEN_IMPORTS denylist blocking both ObservationalFidelity and ObservationalChannels (UFOLD1 Trap #4: keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/check_alignment_frontiers.py",
        "token": '"ObservationalFidelity", "FiniteProbKrylov"',
        "reason": "Active anti-compat-alias guard banning shell imports in AlignmentFrontiers (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/info-theory-closure/check_info_theory_closure.py",
        "token": '"ObservationalFidelity"',
        "reason": "L1 negative forbidden-import denylist (keep intact).",
    },
    {
        "path": "tools/research/tests/test_universal_kernel_tampers.py",
        "token": '"import ObservationalFidelity"',
        "reason": "Downward-inversion negative test asserting L0-universal base excludes L2 imports (keep intact).",
    },
    {
        "path": "tools/research/daoli_glyph_dag.py",
        "token": '"PassThrough"',
        "reason": "FORBIDDEN_CORE_IMPORTS negative denylist preventing Init-only core from importing Mathlib shells (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/check_scale_renormalization.py",
        "token": '"LayerJoins"',
        "reason": "L1_FORBIDDEN_IMPORTS denylist preventing L1 core from importing LayerJoins (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/frontier-b/check_frontier_b.py",
        "token": '"PassThrough"',
        "reason": "L1 forbidden-import denylist preventing zero-axiom FrontierB core from importing PassThrough (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/open-frontier/check_open_frontier.py",
        "token": '"PassThrough"',
        "reason": "ISOLATION_RULES zero_axiom_forbidden_prefixes denylist (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/symbolic-flow/check_symbolic_flow.py",
        "token": '"ObservationalFidelity"',
        "reason": "L1 zero-axiom forbidden-import denylist (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/check_transition_escape.py",
        "token": '"ObservationalFidelity"',
        "reason": "FORBIDDEN_L1_PREFIXES denylist (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/check_human_ai_colearning.py",
        "token": '"ObservationalFidelity"',
        "reason": "FORBIDDEN_ZERO_AXIOM_PREFIXES denylist (keep intact).",
    },
    {
        "path": "experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/test_tier1_unified_spine_tampers.py",
        "token": '"import ObservationalFidelity", "import FiniteProbKrylov"',
        "reason": "Retired compatibility shell negative tamper guard in Tier1UnifiedSpine (keep intact).",
    },
)


def find_repo_root(start: Path | None = None) -> Path:
    """Resolve repository root relative to this script without hardcoded home paths."""
    base = (start or Path(__file__)).resolve()
    for candidate in (base, *base.parents):
        if (candidate / LEAN_REL_ROOT / "periphery-manifest.json").is_file():
            return candidate
    raise RuntimeError("Could not locate repository root containing periphery-manifest.json")


def _strip_lean_comments(text: str) -> str:
    """Remove Lean block and line comments for declaration scanning."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _build_path_rewrite_table() -> dict[str, str]:
    """Return exact lean-relative old->new path rewrites for all 19 shells + wrappers."""
    table: dict[str, str] = {}
    for item in SHELL_CANONICAL_MAP:
        table[item.shell_source] = item.canonical_source
        table[item.shell_checker] = item.canonical_checker
        table[item.shell_receipt] = item.canonical_receipt
    table.update(EXTRA_SHELL_LEAN_REWRITES)
    return table


def _parse_lake_libs(text: str) -> list[tuple[str, str]]:
    """Return (name, srcDir) pairs for every [[lean_lib]] block in lakefile.toml."""
    libs: list[tuple[str, str]] = []
    for block in text.split("[[lean_lib]]")[1:]:
        name_m = re.search(r'(?m)^name\s*=\s*"([^"]+)"', block)
        src_m = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', block)
        if name_m and src_m:
            libs.append((name_m.group(1), src_m.group(1)))
    return libs


def _remove_lake_lib_blocks(text: str, lib_names: set[str]) -> str:
    """Remove named [[lean_lib]] blocks cleanly from lakefile.toml."""
    parts = text.split("[[lean_lib]]")
    kept = [parts[0]]
    removed: list[str] = []
    for block in parts[1:]:
        name_m = re.search(r'(?m)^name\s*=\s*"([^"]+)"', block)
        if name_m and name_m.group(1) in lib_names:
            removed.append(name_m.group(1))
            continue
        kept.append("[[lean_lib]]" + block)
    if set(removed) != lib_names:
        raise RuntimeError(
            f"Expected to remove lake_libs {sorted(lib_names)}, actually removed {sorted(removed)}"
        )
    out = "".join(kept)
    out = re.sub(r"\n{3,}", "\n\n", out)
    return out


def _rewrite_lean_path(path_str: str, rewrite_table: dict[str, str]) -> str:
    """Rewrite a repo-relative or lean-relative shell path to its canonical mother path."""
    lean_prefix = LEAN_REL_ROOT.as_posix() + "/"
    if path_str.startswith(lean_prefix):
        sub = path_str[len(lean_prefix) :]
        if sub in rewrite_table:
            return lean_prefix + rewrite_table[sub]
    if path_str in rewrite_table:
        return rewrite_table[path_str]
    return path_str


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _canonicalize_record_dict(
    data: dict[str, Any],
    rewrite_table: dict[str, str],
    repo_root: Path | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Canonicalize shell paths and drop redundant shell proof_bindings/references in one record.

    Crucially, if a shell `references[]` entry maps to a canonical path that ALREADY
    appears anywhere in `references[]` (before or after), the redundant shell entry
    is dropped so the genuine canonical entry (with real `declarations` and `sha256`)
    is preserved intact. For rewritten shell entries with no pre-existing canonical
    peer (e.g. canonical checkers), `sha256` is refreshed from disk when `repo_root`
    is provided.
    """
    rec = json.loads(json.dumps(data))
    rewritten_fields: list[dict[str, str]] = []
    dropped_bindings: list[str] = []
    dropped_references: list[str] = []
    lean_prefix = LEAN_REL_ROOT.as_posix() + "/"

    def is_shell_lean_path(val: str) -> bool:
        if val.startswith(lean_prefix):
            sub = val[len(lean_prefix) :]
            return any(sub.startswith(d + "/") for d in SHELL_DIRS)
        return any(val.startswith(d + "/") for d in SHELL_DIRS)

    if isinstance(rec.get("canonical_source"), str):
        old_cs = rec["canonical_source"]
        new_cs = _rewrite_lean_path(old_cs, rewrite_table)
        if new_cs != old_cs:
            rec["canonical_source"] = new_cs
            rewritten_fields.append({"field": "canonical_source", "old": old_cs, "new": new_cs})

    for idx, ce in enumerate(rec.get("counterexamples") or []):
        if isinstance(ce, dict) and isinstance(ce.get("path"), str):
            old_p = ce["path"]
            new_p = _rewrite_lean_path(old_p, rewrite_table)
            if new_p != old_p:
                ce["path"] = new_p
                rewritten_fields.append({"field": f"counterexamples[{idx}].path", "old": old_p, "new": new_p})

    for idx, dep in enumerate(rec.get("dependencies") or []):
        if isinstance(dep, dict):
            iface = dep.get("interface")
            if isinstance(iface, dict) and isinstance(iface.get("evidence"), str):
                old_ev = iface["evidence"]
                new_ev = _rewrite_lean_path(old_ev, rewrite_table)
                if new_ev != old_ev:
                    iface["evidence"] = new_ev
                    rewritten_fields.append(
                        {"field": f"dependencies[{idx}].interface.evidence", "old": old_ev, "new": new_ev}
                    )

    if isinstance(rec.get("references"), list):
        existing_canonical_paths = {
            ref["path"]
            for ref in rec["references"]
            if isinstance(ref, dict)
            and isinstance(ref.get("path"), str)
            and not is_shell_lean_path(ref["path"])
        }
        new_refs: list[Any] = []
        seen_paths: set[str] = set()
        for idx, ref in enumerate(rec["references"]):
            if isinstance(ref, dict) and isinstance(ref.get("path"), str):
                old_p = ref["path"]
                new_p = _rewrite_lean_path(old_p, rewrite_table)
                if new_p != old_p:
                    if new_p in existing_canonical_paths:
                        dropped_references.append(old_p)
                        continue
                    if new_p in seen_paths:
                        dropped_references.append(old_p)
                        continue
                    rewritten_fields.append({"field": f"references[{idx}].path", "old": old_p, "new": new_p})
                    ref = dict(ref)
                    ref["path"] = new_p
                    if repo_root is not None and isinstance(ref.get("sha256"), str):
                        disk_fp = repo_root / new_p
                        if disk_fp.is_file():
                            ref["sha256"] = _sha256_file(disk_fp)
                if ref["path"] in seen_paths:
                    continue
                seen_paths.add(ref["path"])
            new_refs.append(ref)
        rec["references"] = new_refs

    if isinstance(rec.get("proof_bindings"), list):
        kept_bindings: list[Any] = []
        for pb in rec["proof_bindings"]:
            src = pb.get("source", "") if isinstance(pb, dict) else ""
            rcpt = pb.get("receipt", "") if isinstance(pb, dict) else ""
            if is_shell_lean_path(src) or is_shell_lean_path(rcpt):
                dropped_bindings.append(src)
                continue
            kept_bindings.append(pb)
        if not kept_bindings:
            raise RuntimeError(
                f"Record {rec.get('id')} would have 0 proof_bindings left after dropping shell bindings"
            )
        rec["proof_bindings"] = kept_bindings

    summary = {
        "id": rec.get("id"),
        "rewritten_field_count": len(rewritten_fields),
        "dropped_shell_references_count": len(dropped_references),
        "dropped_shell_proof_bindings_count": len(dropped_bindings),
        "retained_canonical_proof_bindings_count": len(rec.get("proof_bindings") or []),
        "rewritten_fields": rewritten_fields,
        "dropped_shell_references": dropped_references,
        "dropped_shell_proof_bindings": dropped_bindings,
    }
    return rec, summary


def _rewrite_markdown_or_text_shell_paths(text: str, rewrite_table: dict[str, str]) -> str:
    """Replace shell file paths in markdown/text files with canonical mother paths."""
    out = text
    # Sort longest-first so sub-paths (e.g. pass-through/PassThrough/...) rewrite before shorter prefixes
    for old_rel in sorted(rewrite_table, key=len, reverse=True):
        new_rel = rewrite_table[old_rel]
        out = out.replace(old_rel, new_rel)
    return out


def _audit_live_shells(repo_root: Path) -> dict[str, Any]:
    """Read-only verification of all 19 live compat-alias shells, manifests, ratchets, and refs."""
    lean_root = repo_root / LEAN_REL_ROOT
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
    arch = json.loads((lean_root / "lean-architecture.json").read_text(encoding="utf-8"))
    lake_text = (lean_root / "lakefile.toml").read_text(encoding="utf-8")
    freeze = json.loads((repo_root / FREEZE_SPEC_REL).read_text(encoding="utf-8"))
    sub_report = json.loads((repo_root / SUBTRACTION_REPORT_REL).read_text(encoding="utf-8"))

    modules = manifest.get("modules") or []
    compat_entries = [m for m in modules if m.get("role") == "compat-alias"]
    active_entries = [m for m in modules if m.get("role") != "compat-alias"]

    by_mod = {m["module"]: m for m in compat_entries}
    expected_mods = {item.shell_module for item in SHELL_CANONICAL_MAP}
    if set(by_mod) != expected_mods:
        raise RuntimeError(
            f"Live compat-alias shells mismatch: found={sorted(by_mod)}, expected={sorted(expected_mods)}"
        )

    shell_details: list[dict[str, Any]] = []
    for item in SHELL_CANONICAL_MAP:
        entry = by_mod[item.shell_module]
        if entry["source"] != item.shell_source:
            raise RuntimeError(f"Source mismatch for {item.shell_module}: {entry['source']} != {item.shell_source}")
        if entry["checker"] != item.shell_checker:
            raise RuntimeError(f"Checker mismatch for {item.shell_module}: {entry['checker']} != {item.shell_checker}")
        if entry["receipt"] != item.shell_receipt:
            raise RuntimeError(f"Receipt mismatch for {item.shell_module}: {entry['receipt']} != {item.shell_receipt}")

        shell_file = lean_root / item.shell_source
        canon_file = lean_root / item.canonical_source
        canon_rcpt = lean_root / item.canonical_receipt
        canon_chk = lean_root / item.canonical_checker
        for label, p in (
            ("shell source", shell_file),
            ("canonical source", canon_file),
            ("canonical receipt", canon_rcpt),
            ("canonical checker", canon_chk),
        ):
            if not p.is_file():
                raise RuntimeError(f"Missing {label} for {item.shell_module}: {p.relative_to(repo_root).as_posix()}")

        stripped = _strip_lean_comments(shell_file.read_text(encoding="utf-8"))
        decls = re.findall(
            r"^\s*(?:theorem|lemma|def|structure|inductive|class|abbrev)\b",
            stripped,
            re.MULTILINE,
        )
        if decls:
            raise RuntimeError(f"Shell {item.shell_module} has {len(decls)} declarations; expected 0")

        shell_details.append({
            "module": item.shell_module,
            "layer": entry["layer"],
            "package": entry["package"],
            "mathlib": entry.get("mathlib"),
            "record": entry.get("record"),
            "shell_source": (LEAN_REL_ROOT / item.shell_source).as_posix(),
            "shell_checker": (LEAN_REL_ROOT / item.shell_checker).as_posix(),
            "shell_receipt": (LEAN_REL_ROOT / item.shell_receipt).as_posix(),
            "canonical_import": item.canonical_import,
            "canonical_source": (LEAN_REL_ROOT / item.canonical_source).as_posix(),
            "canonical_checker": (LEAN_REL_ROOT / item.canonical_checker).as_posix(),
            "canonical_receipt": (LEAN_REL_ROOT / item.canonical_receipt).as_posix(),
            "shell_declaration_count": 0,
            "preserved_namespaces": list(item.preserved_namespaces),
        })

    # Inventory every file to be deleted across the 4 shell directories
    deleted_files: list[str] = []
    deleted_lean_files: list[str] = []
    deleted_by_dir: dict[str, dict[str, int]] = {}
    for d in SHELL_DIRS:
        dir_path = lean_root / d
        if not dir_path.is_dir():
            raise RuntimeError(f"Expected shell directory missing: {d}")
        d_files = sorted(f for f in dir_path.rglob("*") if f.is_file())
        d_lean = [f for f in d_files if f.suffix == ".lean"]
        deleted_by_dir[d] = {
            "total_files": len(d_files),
            "lean_files": len(d_lean),
            "checker_files": sum(1 for f in d_files if f.name.startswith("check_") and f.suffix == ".py"),
            "receipt_files": sum(1 for f in d_files if f.name.endswith("-verification.json")),
        }
        for f in d_files:
            rel = f.relative_to(repo_root).as_posix()
            deleted_files.append(rel)
            if f.suffix == ".lean":
                deleted_lean_files.append(rel)

    # Scan live Lean imports across non-shell active packages
    live_lean_callers: list[dict[str, Any]] = []
    for lean_file in sorted(lean_root.rglob("*.lean")):
        if any(p in {".lake", "history", "__pycache__", "becoming-checks", "periphery-mathlib-pin"} or p.endswith("-runs") for p in lean_file.parts):
            continue
        rel = lean_file.relative_to(lean_root).as_posix()
        top = rel.split("/", 1)[0]
        if top in SHELL_DIRS:
            continue
        for lineno, line in enumerate(lean_file.read_text(encoding="utf-8").splitlines(), 1):
            if LEAN_SHELL_IMPORT_RE.match(line):
                live_lean_callers.append({
                    "lean_rel_path": rel,
                    "repo_rel_path": (LEAN_REL_ROOT / rel).as_posix(),
                    "line": lineno,
                    "import_line": line.strip(),
                })

    expected_caller_files = sorted(c[0] for c in UFOLD1_CALLER_REWIRES)
    found_caller_files = sorted(c["lean_rel_path"] for c in live_lean_callers)
    if found_caller_files == expected_caller_files:
        ufold1_mode = "pre_ufold1"
    elif not found_caller_files:
        ufold1_mode = "post_ufold1"
    else:
        raise RuntimeError(
            "Live Lean shell callers must be either 0 (post_ufold1) or exact UFOLD1 pre-rewire "
            f"inventory ({len(expected_caller_files)} lines); found={found_caller_files}"
        )

    ed_chk_live = (lean_root / "endogenous-discovery/check_endogenous_discovery.py").read_text(encoding="utf-8")
    ed_checker_rewired_live = '"ProbabilityCore.FiniteProbKrylov"' in ed_chk_live and '"FiniteProbKrylov"' not in ed_chk_live

    # Audit all live records in theories/becoming/results/records/*.json
    rec_dir = repo_root / "theories/becoming/results/records"
    all_record_jsons = sorted(rec_dir.glob("*.json"))
    rewrite_table = _build_path_rewrite_table()
    records_with_shell_paths: list[dict[str, Any]] = []
    records_prose_or_ns_only: list[str] = []
    shell_mod_re = re.compile(r"\b(?:ObservationalFidelity|FiniteProbKrylov|PassThrough|LayerJoins)\b")

    for rpath in all_record_jsons:
        txt = rpath.read_text(encoding="utf-8")
        rel = rpath.relative_to(repo_root).as_posix()
        if SHELL_DIR_PATH_RE.search(txt):
            data = json.loads(txt)
            _canon_rec, rec_summary = _canonicalize_record_dict(data, rewrite_table)
            rec_summary["path"] = rel
            records_with_shell_paths.append(rec_summary)
        elif shell_mod_re.search(txt):
            records_prose_or_ns_only.append(rel)

    found_rec_paths = tuple(sorted(r["path"] for r in records_with_shell_paths))
    if found_rec_paths != AFFECTED_RECORD_FILES:
        raise RuntimeError(
            f"Shell-path record inventory mismatch: found={found_rec_paths}, expected={AFFECTED_RECORD_FILES}"
        )

    # Audit ratchets from live test_anti_drift_gates.py
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from tools.research.tests import test_anti_drift_gates as adg  # noqa: E402

    shell_dir_prefixes = tuple(d + "/" for d in SHELL_DIRS)
    adm_cards = adg.GRANDFATHERED_ADMISSION_CARD_MODULES
    adm_intersection = sorted(adm_cards & expected_mods)

    ratchets_live = {
        "GRANDFATHERED_ADMISSION_CARD_MODULES": {
            "historical_subtraction_report_count": int(
                sub_report["summary"]["grandfathered_ratchets"]["GRANDFATHERED_ADMISSION_CARD_MODULES"]
            ),
            "already_ratcheted_in_commit": "108672aeae",
            "live_count_before_m5": len(adm_cards),
            "intersection_with_19_shells": adm_intersection,
            "live_count_after_m5": len(adm_cards) - len(adm_intersection),
            "note": (
                "Commit 108672aeae already excluded role=='compat-alias' from Gate 4 and cleared "
                "all 16 LayerJoins.* entries (38 -> 22). Live intersection with the 19 shells is 0."
            ),
        },
        "GRANDFATHERED_UNDERSCORE_PREMISES": {
            "live_count": len(adg.GRANDFATHERED_UNDERSCORE_PREMISES),
            "shell_dir_hits": [x for x in sorted(adg.GRANDFATHERED_UNDERSCORE_PREMISES) if x[0].startswith(shell_dir_prefixes)],
        },
        "GRANDFATHERED_EMPTY_FIREWALL2": {
            "live_count": len(adg.GRANDFATHERED_EMPTY_FIREWALL2),
            "shell_dir_hits": [x for x in sorted(adg.GRANDFATHERED_EMPTY_FIREWALL2) if x[0].startswith(shell_dir_prefixes)],
        },
        "GRANDFATHERED_TUPLE_CONJUNCTIONS": {
            "live_count": len(adg.GRANDFATHERED_TUPLE_CONJUNCTIONS),
            "shell_dir_hits": [x for x in sorted(adg.GRANDFATHERED_TUPLE_CONJUNCTIONS) if x[0].startswith(shell_dir_prefixes)],
        },
        "GRANDFATHERED_FIREWALL_THEOREMS": {
            "live_count": len(adg.GRANDFATHERED_FIREWALL_THEOREMS),
            "shell_dir_hits": [x for x in sorted(adg.GRANDFATHERED_FIREWALL_THEOREMS) if x[0].startswith(shell_dir_prefixes)],
        },
    }

    # Check papers, authored docs, zh-editions, and preserved negative fixtures
    paper_audits: list[dict[str, Any]] = []
    for rel in AFFECTED_PAPER_FILES:
        fp = repo_root / rel
        if not fp.is_file():
            raise RuntimeError(f"Expected paper file missing: {rel}")
        lines = fp.read_text(encoding="utf-8").splitlines()
        hit_lines = [i + 1 for i, ln in enumerate(lines) if SHELL_DIR_PATH_RE.search(ln)]
        if not hit_lines:
            raise RuntimeError(f"Expected shell path hits missing in paper file: {rel}")
        paper_audits.append({
            "path": rel,
            "shell_path_line_numbers": hit_lines,
            "shell_path_line_count": len(hit_lines),
            "action": "rewrite_shell_paths_to_canonical_mothers",
        })

    # Confirm CITATION-MANIFEST.json files already have 0 shell paths
    citation_manifest_checks: list[dict[str, Any]] = []
    for cm_rel in (
        "papers/beyond-prestated-frames/companion/CITATION-MANIFEST.json",
        "papers/knowing-from-within/companion/CITATION-MANIFEST.json",
    ):
        cm_txt = (repo_root / cm_rel).read_text(encoding="utf-8")
        cm_hits = sorted(set(SHELL_DIR_PATH_RE.findall(cm_txt)))
        citation_manifest_checks.append({
            "path": cm_rel,
            "shell_path_hits": cm_hits,
            "already_canonical": len(cm_hits) == 0,
        })

    zh_editions = json.loads((repo_root / ZH_EDITIONS_REL).read_text(encoding="utf-8"))
    tracked_zh = set((zh_editions.get("editions") or {}).keys())
    authored_doc_audits: list[dict[str, Any]] = []
    for rel in AFFECTED_AUTHORED_DOCS:
        fp = repo_root / rel
        if not fp.is_file():
            raise RuntimeError(f"Expected authored doc missing: {rel}")
        lines = fp.read_text(encoding="utf-8").splitlines()
        hit_lines = [i + 1 for i, ln in enumerate(lines) if SHELL_DIR_PATH_RE.search(ln)]
        if not hit_lines:
            raise RuntimeError(f"Expected shell path hits missing in authored doc: {rel}")
        authored_doc_audits.append({
            "path": rel,
            "shell_path_line_numbers": hit_lines,
            "shell_path_line_count": len(hit_lines),
            "tracked_in_zh_editions": rel in tracked_zh,
            "action": "rewrite_shell_paths_and_active_counts",
        })

    prose_doc_audits: list[dict[str, Any]] = []
    for item in PROSE_AND_COUNT_UPDATE_DOCS:
        rel = item["path"]
        fp = repo_root / rel
        if not fp.is_file():
            raise RuntimeError(f"Expected prose/count doc missing: {rel}")
        lines = fp.read_text(encoding="utf-8").splitlines()
        hit_lines = [i + 1 for i, ln in enumerate(lines) if item["token"] in ln]
        if not hit_lines:
            raise RuntimeError(f"Expected prose token {item['token']!r} missing in {rel}")
        prose_doc_audits.append({
            "path": rel,
            "token": item["token"],
            "hit_line_numbers": hit_lines,
            "tracked_in_zh_editions": rel in tracked_zh,
            "action": "update_stale_pre_m5_shell_counts_and_lists",
            "reason": item["reason"],
        })

    preserved_checks: list[dict[str, Any]] = []
    for fix in PRESERVED_NEGATIVE_FIXTURES:
        fp = repo_root / fix["path"]
        if not fp.is_file():
            raise RuntimeError(f"Missing preserved negative fixture file: {fix['path']}")
        txt = fp.read_text(encoding="utf-8")
        if fix["token"] not in txt:
            raise RuntimeError(f"Expected preserved negative token {fix['token']!r} not found in {fix['path']}")
        preserved_checks.append({
            "path": fix["path"],
            "token": fix["token"],
            "verified_present": True,
            "action": "preserve_intact_negative_guard",
            "reason": fix["reason"],
        })

    lake_libs = _parse_lake_libs(lake_text)
    live_layers_before = dict(sorted(Counter(m["layer"] for m in modules).items()))
    live_layers_after = dict(sorted(Counter(m["layer"] for m in active_entries).items()))
    live_mathlib_before = sum(1 for m in modules if m.get("mathlib") is True)
    live_mathlib_after = sum(1 for m in active_entries if m.get("mathlib") is True)
    live_non_mathlib = len(modules) - live_mathlib_before

    freeze_tier_b = next(
        b["tier_b"] for b in freeze["freeze_bar"] if b.get("id") == "bar_3_three_tier_contracts"
    )

    ft_live_txt = (repo_root / FREEZE_TEST_REL).read_text(encoding="utf-8")
    ft_floor_match = re.search(r"self\.assertGreaterEqual\(live_total,\s*(\d+)\)", ft_live_txt)
    freeze_test_floor_before = int(ft_floor_match.group(1)) if ft_floor_match else int(freeze_tier_b["expected_entries"])

    zh_refresh = sorted(
        {a["path"] for a in authored_doc_audits if a["tracked_in_zh_editions"]}
        | {p["path"] for p in prose_doc_audits if p["tracked_in_zh_editions"]}
    )

    return {
        "ufold1_mode": ufold1_mode,
        "ed_checker_rewired_live": ed_checker_rewired_live,
        "lake_libs_before": len(lake_libs),
        "lake_libs_after": len(lake_libs) - len(SHELL_LAKE_LIBS),
        "manifest_before": len(modules),
        "manifest_after": len(active_entries),
        "compat_alias_before": len(compat_entries),
        "compat_alias_after": 0,
        "mathlib_before": live_mathlib_before,
        "mathlib_after": live_mathlib_after,
        "non_mathlib_before": live_non_mathlib,
        "non_mathlib_after": live_non_mathlib,
        "layers_before": live_layers_before,
        "layers_after": live_layers_after,
        "historical_subtraction_report_before": int(sub_report["summary"]["manifest_module_count"]),
        "historical_subtraction_report_after": int(sub_report["summary"]["active_non_shell_count"]),
        "freeze_tier_b_before": freeze_tier_b,
        "freeze_test_floor_before": freeze_test_floor_before,
        "arch_compat_alias_before": {
            lname: list(linfo.get("compat_alias_modules") or [])
            for lname, linfo in arch["layers"].items()
            if linfo.get("compat_alias_modules")
        },
        "shells": shell_details,
        "deleted_by_dir": deleted_by_dir,
        "deleted_lean_files": deleted_lean_files,
        "deleted_files": deleted_files,
        "live_lean_callers": live_lean_callers,
        "total_live_records_scanned": len(all_record_jsons),
        "records_with_shell_paths": records_with_shell_paths,
        "records_prose_or_ns_only": sorted(records_prose_or_ns_only),
        "ratchets_live": ratchets_live,
        "paper_audits": paper_audits,
        "citation_manifest_checks": citation_manifest_checks,
        "authored_doc_audits": authored_doc_audits,
        "prose_doc_audits": prose_doc_audits,
        "zh_editions_refresh_targets": zh_refresh,
        "preserved_negative_fixtures": preserved_checks,
    }


def _check_tempdir_manifest_sync_and_dag(tmp_lean_root: Path) -> dict[str, Any]:
    """Run full 4-way manifest sync, active-dir coverage, reverse-import, and Tarjan SCC checks."""
    lake_libs = _parse_lake_libs((tmp_lean_root / "lakefile.toml").read_text(encoding="utf-8"))
    arch = json.loads((tmp_lean_root / "lean-architecture.json").read_text(encoding="utf-8"))
    manifest = json.loads((tmp_lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))

    # 1. Check lakefile libs are registered in architecture & periphery-manifest
    arch_libs: set[str] = set()
    for linfo in arch["layers"].values():
        arch_libs.update(linfo.get("lake_libs") or [])
    manifest_src_dirs = {
        e["source"].split("/", 1)[0]
        for e in manifest["modules"]
        if "/" in e.get("source", "")
    }

    missing_from_arch: list[str] = []
    missing_from_manifest: list[str] = []
    orphan_shell_libs: list[str] = []
    for lib_name, src_dir in lake_libs:
        if lib_name in SHELL_LAKE_LIBS or src_dir in SHELL_DIRS:
            orphan_shell_libs.append(f"{lib_name} ({src_dir})")
        if src_dir.startswith("..") or lib_name == "BecomingSpine":
            continue
        if lib_name not in arch_libs:
            missing_from_arch.append(f"{lib_name} ({src_dir})")
        if lib_name not in CORE_LAKE_LIBS:
            top_dir = src_dir.split("/", 1)[0]
            if top_dir not in manifest_src_dirs:
                missing_from_manifest.append(f"{lib_name} ({src_dir})")

    # 2. Check active verified dirs under tmp_lean_root are registered
    lake_top_dirs = {
        src_dir.split("/", 1)[0]
        for _, src_dir in lake_libs
        if not src_dir.startswith("..")
    }
    unregistered_lake: list[str] = []
    unregistered_manifest: list[str] = []
    for entry in sorted(tmp_lean_root.iterdir()):
        if not entry.is_dir():
            continue
        name = entry.name
        if name in {".lake", "history", "becoming"} or name in FROZEN_LEGACY_RECEIPT_DIRS:
            continue
        has_verif = bool(list(entry.glob("*verification.json")))
        has_lean = any(entry.rglob("*.lean"))
        if not has_verif and (not has_lean or name in NON_PACKAGE_LEAN_DIRS):
            continue
        if name not in lake_top_dirs:
            unregistered_lake.append(name)
        if name not in manifest_src_dirs:
            unregistered_manifest.append(name)

    # 3. Check every manifest entry matches architecture layers & files exist
    layers = arch["layers"]
    seen_mods: set[str] = set()
    manifest_errors: list[str] = []
    for entry in manifest["modules"]:
        mod = entry["module"]
        if mod in seen_mods:
            manifest_errors.append(f"duplicate module: {mod}")
        seen_mods.add(mod)
        if entry.get("role") == "compat-alias":
            manifest_errors.append(f"compat-alias shell still present: {mod}")
        layer = entry["layer"]
        if layer not in layers:
            manifest_errors.append(f"{mod}: unknown layer {layer}")
        elif mod not in set(layers[layer].get("modules") or []):
            manifest_errors.append(f"{mod}: missing from lean-architecture.json layer {layer}")
        for field in ("source", "receipt", "checker"):
            rel = entry.get(field)
            if not isinstance(rel, str) or not (tmp_lean_root / rel).is_file():
                manifest_errors.append(f"{mod}: missing {field} {rel!r}")

    # Check zero orphan modules in lean-architecture.json
    arch_orphan_shells: list[str] = []
    shell_mod_set = {item.shell_module for item in SHELL_CANONICAL_MAP}
    for lname, linfo in layers.items():
        for lib in linfo.get("lake_libs") or []:
            if lib in SHELL_LAKE_LIBS:
                arch_orphan_shells.append(f"{lname}.lake_libs:{lib}")
        for mod in linfo.get("modules") or []:
            if mod in shell_mod_set:
                arch_orphan_shells.append(f"{lname}.modules:{mod}")
        for mod in linfo.get("compat_alias_modules") or []:
            arch_orphan_shells.append(f"{lname}.compat_alias_modules:{mod}")

    # 4. Check reverse cross-layer imports and Tarjan SCC cycles
    lib_to_layer: dict[str, str] = {}
    for lname, info in layers.items():
        if lname not in LAYER_RANK:
            continue
        for lib in info.get("lake_libs") or []:
            if lib not in lib_to_layer or LAYER_RANK[lname] < LAYER_RANK[lib_to_layer[lib]]:
                lib_to_layer[lib] = lname
    kernel_mods = set(arch.get("kernel_modules") or [])
    mod_to_lib: dict[str, str] = {}
    mod_to_layer: dict[str, str] = {}
    files: list[tuple[str, str, str, Path]] = []
    legacy_flat = {".", "deeper", "inquiry-root", "inquiry-root/sufficiency", "conditional", "conditional/renewal"}

    for lib_name, src_dir in lake_libs:
        if lib_name in {"BecomingSpine", "BecomingKernel", "FallibleInquiry"} or src_dir.startswith(".."):
            continue
        sdir = (tmp_lean_root / src_dir).resolve()
        if not sdir.is_dir():
            continue
        if src_dir in legacy_flat:
            fp = sdir / (lib_name + ".lean")
            if fp.is_file():
                mod_to_lib[lib_name] = lib_name
                mod_to_layer[lib_name] = lib_to_layer[lib_name]
                files.append((lib_name, lib_to_layer[lib_name], lib_name, fp))
            continue
        for fp in sorted(sdir.rglob("*.lean")):
            if any(p in {".lake", "history", "__pycache__"} or p.endswith("-runs") for p in fp.parts):
                continue
            mod = ".".join(fp.relative_to(sdir).with_suffix("").parts)
            eff_lib = "BecomingKernel" if mod in kernel_mods else lib_name
            eff_layer = "L0-kernel" if mod in kernel_mods else lib_to_layer[lib_name]
            mod_to_lib[mod] = eff_lib
            mod_to_layer[mod] = eff_layer
            files.append((eff_lib, eff_layer, mod, fp))

    adj: dict[str, set[str]] = {}
    reverse_edges: list[str] = []
    leftover_shell_imports: list[str] = []
    for lib_name, layer, mod, fp in files:
        adj.setdefault(lib_name, set())
        for lineno, line in enumerate(fp.read_text(encoding="utf-8").splitlines(), 1):
            if LEAN_SHELL_IMPORT_RE.match(line):
                leftover_shell_imports.append(f"{fp.relative_to(tmp_lean_root).as_posix()}:{lineno}")
            m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
            if not m:
                continue
            imp = m.group(1)
            if imp in mod_to_lib:
                dst_lib = mod_to_lib[imp]
                dst_layer = mod_to_layer[imp]
                if dst_lib != lib_name:
                    adj[lib_name].add(dst_lib)
                if (
                    layer != "bridges-legacy"
                    and dst_layer != "bridges-legacy"
                    and LAYER_RANK[dst_layer] > LAYER_RANK[layer]
                ):
                    reverse_edges.append(f"{lib_name}:{mod}({layer})->{dst_lib}:{imp}({dst_layer})")

    index = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[list[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index
        indices[v] = lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp: list[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1:
                sccs.append(sorted(comp))

    for node in sorted(adj):
        if node not in indices:
            strongconnect(node)

    return {
        "lake_libs_count": len(lake_libs),
        "manifest_modules_count": len(manifest["modules"]),
        "orphan_shell_libs_in_lakefile": orphan_shell_libs,
        "orphan_shell_entries_in_architecture": arch_orphan_shells,
        "missing_from_arch": missing_from_arch,
        "missing_from_manifest": missing_from_manifest,
        "unregistered_lake_dirs": unregistered_lake,
        "unregistered_manifest_dirs": unregistered_manifest,
        "manifest_errors": manifest_errors,
        "scanned_active_lean_files": len(files),
        "leftover_lean_shell_imports": leftover_shell_imports,
        "reverse_cross_layer_edges": reverse_edges,
        "package_scc_cycles": sccs,
    }


def _copy_rel_file(src_root: Path, dst_root: Path, rel: str) -> None:
    src = src_root / rel
    dst = dst_root / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)


def detect_retirement_mode(repo_root: Path) -> str:
    """Detect whether the 4 shell dirs are still present (`pre_m5`) or retired (`post_m5_shells_retired`)."""
    lean_root = repo_root / LEAN_REL_ROOT
    present = [d for d in SHELL_DIRS if (lean_root / d).exists()]
    if not present:
        return "post_m5_shells_retired"
    if len(present) == len(SHELL_DIRS):
        return "pre_m5"
    raise RuntimeError(f"Partial M5 shell directory state detected: present={present}")


def verify_post_m5_state(repo_root: Path) -> dict[str, Any]:
    """Verify all post-M5 invariants directly (read-only, EXACT_LEAN=0, ZERO .lake copies)."""
    lean_root = repo_root / LEAN_REL_ROOT
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
    arch = json.loads((lean_root / "lean-architecture.json").read_text(encoding="utf-8"))
    freeze = json.loads((repo_root / FREEZE_SPEC_REL).read_text(encoding="utf-8"))
    zh_editions = json.loads((repo_root / ZH_EDITIONS_REL).read_text(encoding="utf-8"))
    tracked_zh = set((zh_editions.get("editions") or {}).keys())

    deleted_dirs_remaining = [d for d in SHELL_DIRS if (lean_root / d).exists()]

    # Verify all 19 canonical mother targets exist on disk
    canonical_target_errors: list[str] = []
    retired_shells_summary: list[dict[str, Any]] = []
    for item in SHELL_CANONICAL_MAP:
        for label, rel in (
            ("canonical_source", item.canonical_source),
            ("canonical_checker", item.canonical_checker),
            ("canonical_receipt", item.canonical_receipt),
        ):
            if not (lean_root / rel).is_file():
                canonical_target_errors.append(f"{item.shell_module}: missing {label} {rel}")
        retired_shells_summary.append({
            "module": item.shell_module,
            "retired_shell_source": (LEAN_REL_ROOT / item.shell_source).as_posix(),
            "retired_shell_checker": (LEAN_REL_ROOT / item.shell_checker).as_posix(),
            "retired_shell_receipt": (LEAN_REL_ROOT / item.shell_receipt).as_posix(),
            "canonical_import": item.canonical_import,
            "canonical_source": (LEAN_REL_ROOT / item.canonical_source).as_posix(),
            "canonical_checker": (LEAN_REL_ROOT / item.canonical_checker).as_posix(),
            "canonical_receipt": (LEAN_REL_ROOT / item.canonical_receipt).as_posix(),
            "preserved_namespaces": list(item.preserved_namespaces),
        })

    # 3-way manifest sync + DAG + active Lean shell import scan (read-only on lean_root)
    sync_report = _check_tempdir_manifest_sync_and_dag(lean_root)

    modules = manifest.get("modules") or []
    compat_remaining = [m["module"] for m in modules if m.get("role") == "compat-alias"]
    active_total = len(modules)
    active_mathlib = sum(1 for m in modules if m.get("mathlib") is True)
    active_non_mathlib = active_total - active_mathlib
    active_layers = dict(sorted(Counter(m["layer"] for m in modules).items()))
    arch_compat_remaining = {
        lname: list(linfo.get("compat_alias_modules") or [])
        for lname, linfo in arch["layers"].items()
        if linfo.get("compat_alias_modules")
    }

    # Gate 4 admission card ratchet check
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from tools.research.tests import test_anti_drift_gates as adg  # noqa: E402

    missing_cards = adg.find_missing_admission_cards(lean_root)
    invalid_compat = adg.find_invalid_compat_alias_modules(lean_root)
    new_card_offenders = sorted(missing_cards - adg.GRANDFATHERED_ADMISSION_CARD_MODULES)
    stale_card_entries = sorted(adg.GRANDFATHERED_ADMISSION_CARD_MODULES - missing_cards)

    # Dynamic FOUNDATION-FREEZE-v1.json check
    tier_b_cfg = next(
        b["tier_b"] for b in freeze["freeze_bar"] if b.get("id") == "bar_3_three_tier_contracts"
    )
    count_mode = tier_b_cfg.get("count_mode", "at_least")
    manifest_mod_names = {m["module"] for m in modules}
    required_mothers = list(tier_b_cfg.get("required_mother_modules") or [])
    missing_required_mothers = [m for m in required_mothers if m not in manifest_mod_names]
    if count_mode == "dynamic":
        freeze_floor_ok = (active_total > 0 and not missing_required_mothers and not compat_remaining)
    else:
        freeze_floor_ok = (
            active_total >= int(tier_b_cfg["expected_entries"])
            and active_mathlib >= int(tier_b_cfg["expected_mathlib_entries"])
            and active_non_mathlib >= int(tier_b_cfg["expected_non_mathlib_entries"])
            and all(active_layers.get(k, 0) >= int(v) for k, v in (tier_b_cfg.get("expected_layers") or {}).items())
            and not missing_required_mothers
        )

    # Verify 0 shell paths in ALL live records/*.json and intact canonical bindings on the 7 canonicalized records
    rec_dir = repo_root / "theories/becoming/results/records"
    all_record_jsons = sorted(rec_dir.glob("*.json"))
    leftover_record_shell_paths: list[str] = []
    for rpath in all_record_jsons:
        if SHELL_DIR_PATH_RE.search(rpath.read_text(encoding="utf-8")):
            leftover_record_shell_paths.append(rpath.relative_to(repo_root).as_posix())

    record_binding_errors: list[str] = []
    for rel in AFFECTED_RECORD_FILES:
        rpath = repo_root / rel
        if not rpath.is_file():
            record_binding_errors.append(f"{rel}: missing record file")
            continue
        rec = json.loads(rpath.read_text(encoding="utf-8"))
        cs = rec.get("canonical_source")
        if isinstance(cs, str) and cs.startswith(LEAN_REL_ROOT.as_posix()) and not (repo_root / cs).is_file():
            record_binding_errors.append(f"{rel}: missing canonical_source {cs}")
        refs_by_path = {
            ref["path"]: ref
            for ref in (rec.get("references") or [])
            if isinstance(ref, dict) and isinstance(ref.get("path"), str)
        }
        for ref_path, ref_obj in refs_by_path.items():
            disk_fp = repo_root / ref_path
            if not disk_fp.is_file():
                record_binding_errors.append(f"{rel}: missing reference file {ref_path}")
                continue
            pinned_sha = ref_obj.get("sha256")
            # Enforce exact byte sha256 on Lean sources, checkers, and receipts (Markdown notes may track section hashes)
            if (
                ref_path.startswith(LEAN_REL_ROOT.as_posix() + "/")
                and isinstance(pinned_sha, str)
                and pinned_sha
            ):
                live_sha = _sha256_file(disk_fp)
                if live_sha != pinned_sha:
                    record_binding_errors.append(
                        f"{rel}: reference sha256 drift on {ref_path} (pinned={pinned_sha[:12]} live={live_sha[:12]})"
                    )
        pbs = rec.get("proof_bindings") or []
        if not pbs:
            record_binding_errors.append(f"{rel}: 0 proof_bindings retained")
        for pb in pbs:
            for key in ("source", "receipt"):
                p_val = pb.get(key)
                if not isinstance(p_val, str) or not (repo_root / p_val).is_file():
                    record_binding_errors.append(f"{rel}: missing proof_binding.{key} {p_val}")
                    continue
                if p_val not in refs_by_path:
                    record_binding_errors.append(f"{rel}: proof_binding.{key} missing from references[] {p_val}")
                    continue
                if key == "source":
                    decls = refs_by_path[p_val].get("declarations") or []
                    if not decls:
                        record_binding_errors.append(f"{rel}: proof_binding.source has empty declarations[] in references[] {p_val}")

    # Verify 0 shell paths in all 7 affected paper files and both CITATION-MANIFEST.json files
    leftover_paper_shell_paths: list[str] = []
    for rel in AFFECTED_PAPER_FILES:
        fp = repo_root / rel
        if not fp.is_file() or SHELL_DIR_PATH_RE.search(fp.read_text(encoding="utf-8")):
            leftover_paper_shell_paths.append(rel)

    citation_manifest_checks: list[dict[str, Any]] = []
    for cm_rel in (
        "papers/beyond-prestated-frames/companion/CITATION-MANIFEST.json",
        "papers/knowing-from-within/companion/CITATION-MANIFEST.json",
    ):
        cm_hits = sorted(set(SHELL_DIR_PATH_RE.findall((repo_root / cm_rel).read_text(encoding="utf-8"))))
        citation_manifest_checks.append({
            "path": cm_rel,
            "shell_path_hits": cm_hits,
            "already_canonical": len(cm_hits) == 0,
        })

    # Verify 0 shell paths in all 8 non-front authored docs
    leftover_doc_shell_paths: list[str] = []
    for rel in NON_FRONT_AUTHORED_DOCS:
        fp = repo_root / rel
        if not fp.is_file() or SHELL_DIR_PATH_RE.search(fp.read_text(encoding="utf-8")):
            leftover_doc_shell_paths.append(rel)

    # Audit HC1-deferred EN/ZH front files & CS4-slimmed KERNEL.{md,zh.md} (informational; HC1 owns train-time updates)
    hc1_deferred_front_audit: list[dict[str, Any]] = []
    for rel in HC1_DEFERRED_FRONT_DOCS:
        fp = repo_root / rel
        lines = fp.read_text(encoding="utf-8").splitlines()
        hit_lines = [i + 1 for i, ln in enumerate(lines) if SHELL_DIR_PATH_RE.search(ln)]
        hc1_deferred_front_audit.append({
            "path": rel,
            "tracked_in_zh_editions": rel in tracked_zh,
            "shell_path_line_numbers": hit_lines,
            "status": "already_clean_post_cs4" if not hit_lines else "deferred_to_hc1_train_time",
        })
    for item in PROSE_AND_COUNT_UPDATE_DOCS:
        rel = item["path"]
        fp = repo_root / rel
        lines = fp.read_text(encoding="utf-8").splitlines()
        hit_lines = [i + 1 for i, ln in enumerate(lines) if item["token"] in ln]
        hc1_deferred_front_audit.append({
            "path": rel,
            "tracked_in_zh_editions": rel in tracked_zh,
            "token": item["token"],
            "hit_line_numbers": hit_lines,
            "status": "already_clean" if not hit_lines else "deferred_to_hc1_train_time",
        })

    # Verify 0 shell paths in M5-updated checkers, harnesses, Wall-3 algebra, and CGD artifacts
    updated_script_targets: tuple[str, ...] = (
        (LEAN_REL_ROOT / "crypto-closure/check_crypto_closure.py").as_posix(),
        (LEAN_REL_ROOT / "endogenous-discovery/check_endogenous_discovery.py").as_posix(),
        (LEAN_REL_ROOT / "probability-closure/test_probability_closure_tampers.py").as_posix(),
        "experiments/cognitive-grammar-dissection/mathlib_host_bridge.py",
        "experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py",
        "experiments/cognitive-grammar-dissection/host_bridge_receipt.json",
        "experiments/cognitive-grammar-dissection/full_set_125_dissection.json",
        "experiments/cognitive-grammar-dissection/full_set_125_v4_dissection.json",
        "experiments/continuous-ontology-lab/check_continuous_ontology_lab.py",
        "experiments/wall3-fixed-point/wall3_glyph_algebra.json",
    )
    leftover_script_shell_paths: list[str] = []
    for check_rel in updated_script_targets:
        fp = repo_root / check_rel
        if not fp.is_file():
            leftover_script_shell_paths.append(f"{check_rel} (missing)")
            continue
        txt = fp.read_text(encoding="utf-8")
        if SHELL_DIR_PATH_RE.search(txt):
            leftover_script_shell_paths.append(check_rel)
        if check_rel.endswith("test_probability_closure_tampers.py") and r"AUDIT_IMPORT\tObservationalFidelity" in txt:
            leftover_script_shell_paths.append(f"{check_rel} (legacy AUDIT_IMPORT mock)")

    # Verify ALL 13 preserved L1 negative tamper/denylist fixtures remain intact
    preserved_checks: list[dict[str, Any]] = []
    preserved_missing: list[str] = []
    for fix in PRESERVED_NEGATIVE_FIXTURES:
        fp = repo_root / fix["path"]
        ok = fp.is_file() and fix["token"] in fp.read_text(encoding="utf-8")
        if not ok:
            preserved_missing.append(fix["path"])
        preserved_checks.append({
            "path": fix["path"],
            "token": fix["token"],
            "verified_present": ok,
            "action": "preserve_intact_negative_guard",
            "reason": fix["reason"],
        })

    all_clean = (
        not deleted_dirs_remaining
        and not canonical_target_errors
        and not compat_remaining
        and not arch_compat_remaining
        and not leftover_record_shell_paths
        and not record_binding_errors
        and not leftover_paper_shell_paths
        and all(cm["already_canonical"] for cm in citation_manifest_checks)
        and not leftover_doc_shell_paths
        and not leftover_script_shell_paths
        and not preserved_missing
        and not sync_report["orphan_shell_libs_in_lakefile"]
        and not sync_report["orphan_shell_entries_in_architecture"]
        and not sync_report["missing_from_arch"]
        and not sync_report["missing_from_manifest"]
        and not sync_report["unregistered_lake_dirs"]
        and not sync_report["unregistered_manifest_dirs"]
        and not sync_report["manifest_errors"]
        and not sync_report["leftover_lean_shell_imports"]
        and not sync_report["reverse_cross_layer_edges"]
        and not sync_report["package_scc_cycles"]
        and not new_card_offenders
        and not stale_card_entries
        and not invalid_compat
        and freeze_floor_ok
    )

    result: dict[str, Any] = {
        "mode": "post_m5_shells_retired",
        "exact_lean_invocations": 0,
        "dot_lake_copied": False,
        "repo_working_tree_untouched": True,
        "deleted_shell_dirs_remaining": deleted_dirs_remaining,
        "canonical_mother_target_errors": canonical_target_errors,
        "compat_alias_entries_remaining": compat_remaining,
        "arch_compat_alias_remaining": arch_compat_remaining,
        "total_live_records_scanned": len(all_record_jsons),
        "leftover_record_shell_paths": leftover_record_shell_paths,
        "record_binding_errors": record_binding_errors,
        "leftover_paper_shell_paths": leftover_paper_shell_paths,
        "citation_manifests_checked": citation_manifest_checks,
        "leftover_non_front_doc_shell_paths": leftover_doc_shell_paths,
        "hc1_deferred_front_audit": hc1_deferred_front_audit,
        "leftover_script_shell_paths": leftover_script_shell_paths,
        "preserved_negative_fixtures_count": len(PRESERVED_NEGATIVE_FIXTURES) - len(preserved_missing),
        "preserved_negative_fixtures_missing": preserved_missing,
        "l1_negative_tamper_fixtures_preserved": not preserved_missing,
        "preserved_negative_fixtures": preserved_checks,
        "retired_shells": retired_shells_summary,
        "manifest_sync": sync_report,
        "gate4_admission_cards": {
            "missing_count": len(missing_cards),
            "grandfathered_count": len(adg.GRANDFATHERED_ADMISSION_CARD_MODULES),
            "new_offenders": new_card_offenders,
            "stale_entries": stale_card_entries,
            "invalid_compat_alias_modules": invalid_compat,
            "passed": (not new_card_offenders and not stale_card_entries and not invalid_compat),
        },
        "foundation_freeze_tier_b": {
            "count_mode": count_mode,
            "active_total": active_total,
            "active_mathlib": active_mathlib,
            "active_non_mathlib": active_non_mathlib,
            "active_layers": active_layers,
            "missing_required_mother_modules": missing_required_mothers,
            "floor_ok": freeze_floor_ok,
        },
        "all_invariants_passed": all_clean,
    }
    if not all_clean:
        raise RuntimeError(f"Post-M5 verification failed invariant checks: {json.dumps(result, indent=2)}")
    return result


def run_tempdir_dry_run(
    repo_root: Path, *, simulate_post_ufold1_input: bool = False
) -> dict[str, Any]:
    """Verify M5 retirement invariants (post-M5 direct read-only verification, or pre-M5 tempdir simulation).

    In `post_m5_shells_retired` mode (all 4 shell directories already deleted), runs
    `verify_post_m5_state(repo_root)` directly (ZERO `.lake` copies, ZERO `lean`/`lake`
    invocations, ZERO live checkout mutations).
    """
    if detect_retirement_mode(repo_root) == "post_m5_shells_retired":
        return verify_post_m5_state(repo_root)
    lean_root = repo_root / LEAN_REL_ROOT
    rewrite_table = _build_path_rewrite_table()

    with tempfile.TemporaryDirectory(prefix="m5_shell_retire_sim_") as tmp:
        tmp_root = Path(tmp)
        tmp_lean = tmp_root / LEAN_REL_ROOT
        tmp_lean.mkdir(parents=True, exist_ok=True)

        # 1. Copy root manifests & freeze files
        for rel in (
            (LEAN_REL_ROOT / "lakefile.toml").as_posix(),
            (LEAN_REL_ROOT / "periphery-manifest.json").as_posix(),
            (LEAN_REL_ROOT / "lean-architecture.json").as_posix(),
            (LEAN_REL_ROOT / "lean-toolchain").as_posix(),
            FREEZE_SPEC_REL.as_posix(),
            FREEZE_TEST_REL.as_posix(),
        ):
            _copy_rel_file(repo_root, tmp_root, rel)

        # 2. Copy the 4 shell directories completely so deletion is genuinely exercised
        staged_shell_files = 0
        for d in SHELL_DIRS:
            for src_file in sorted((lean_root / d).rglob("*")):
                if src_file.is_file():
                    _copy_rel_file(repo_root, tmp_root, src_file.relative_to(repo_root).as_posix())
                    staged_shell_files += 1

        # 3. Copy active manifest entries (source, receipt, checker) + active lakefile .lean files (NO .lake!)
        manifest_orig = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
        for entry in manifest_orig["modules"]:
            if entry.get("role") == "compat-alias":
                continue
            for field in ("source", "receipt", "checker"):
                rel = entry[field]
                _copy_rel_file(lean_root, tmp_lean, rel)

        lake_libs_orig = _parse_lake_libs((lean_root / "lakefile.toml").read_text(encoding="utf-8"))
        legacy_flat = {".", "deeper", "inquiry-root", "inquiry-root/sufficiency", "conditional", "conditional/renewal"}
        staged_lean_files = 0
        for lib_name, src_dir in lake_libs_orig:
            if lib_name in {"BecomingSpine", "BecomingKernel", "FallibleInquiry"} or src_dir.startswith(".."):
                continue
            if src_dir in SHELL_DIRS:
                continue
            sdir = lean_root / src_dir
            if not sdir.is_dir():
                continue
            if src_dir in legacy_flat:
                fp = sdir / (lib_name + ".lean")
                if fp.is_file():
                    _copy_rel_file(lean_root, tmp_lean, fp.relative_to(lean_root).as_posix())
                    staged_lean_files += 1
                continue
            for fp in sorted(sdir.rglob("*.lean")):
                if any(p in {".lake", "history", "__pycache__", "becoming-checks"} or p.endswith("-runs") for p in fp.parts):
                    continue
                _copy_rel_file(lean_root, tmp_lean, fp.relative_to(lean_root).as_posix())
                staged_lean_files += 1

        # 4. Copy affected records, papers, authored docs, checkers, and experiment scripts
        extra_targets: tuple[str, ...] = (
            *AFFECTED_RECORD_FILES,
            *AFFECTED_PAPER_FILES,
            *AFFECTED_AUTHORED_DOCS,
            *(fix["path"] for fix in PRESERVED_NEGATIVE_FIXTURES),
            (LEAN_REL_ROOT / "crypto-closure/check_crypto_closure.py").as_posix(),
            (LEAN_REL_ROOT / "endogenous-discovery/check_endogenous_discovery.py").as_posix(),
            (LEAN_REL_ROOT / "probability-closure/test_probability_closure_tampers.py").as_posix(),
            "experiments/cognitive-grammar-dissection/mathlib_host_bridge.py",
            "experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py",
            "experiments/continuous-ontology-lab/check_continuous_ontology_lab.py",
            "experiments/external-review-kit/tier1_rewire_plan.py",
            "experiments/wall3-fixed-point/wall3_glyph_algebra.json",
        )
        for rel in dict.fromkeys(extra_targets):
            _copy_rel_file(repo_root, tmp_root, rel)

        # Optional test harness toggle: pre-apply UFOLD1 Slot 7 onto tempdir inputs
        # before Phase 0 so unit tests can exercise the exact post_ufold1 code path.
        if simulate_post_ufold1_input:
            for rel_lean, old_imp, new_imp in UFOLD1_CALLER_REWIRES:
                fp = tmp_lean / rel_lean
                txt = fp.read_text(encoding="utf-8")
                pattern = re.compile(rf"(?m)^(\s*){re.escape(old_imp)}(\s*)$")
                new_txt, _ = pattern.subn(rf"\1{new_imp}\2", txt)
                fp.write_text(new_txt, encoding="utf-8")
            ed_pre = tmp_lean / "endogenous-discovery/check_endogenous_discovery.py"
            ed_pre.write_text(
                ed_pre.read_text(encoding="utf-8").replace(
                    '"FiniteProbKrylov"', '"ProbabilityCore.FiniteProbKrylov"'
                ),
                encoding="utf-8",
            )

        # --- PHASE 0: Simulate UFOLD1 Slot 7 prerequisite rewires if pre_ufold1 (no-op if post_ufold1) ---
        ufold1_rewires_applied = 0
        ufold1_already_rewired = 0
        for rel_lean, old_imp, new_imp in UFOLD1_CALLER_REWIRES:
            fp = tmp_lean / rel_lean
            txt = fp.read_text(encoding="utf-8")
            old_pat = re.compile(rf"(?m)^(\s*){re.escape(old_imp)}(\s*)$")
            new_pat = re.compile(rf"(?m)^(\s*){re.escape(new_imp)}(\s*)$")
            if old_pat.search(txt):
                new_txt, count = old_pat.subn(rf"\1{new_imp}\2", txt)
                if count != 1:
                    raise RuntimeError(f"Tempdir UFOLD1 rewire expected 1 match in {rel_lean}, got {count}")
                fp.write_text(new_txt, encoding="utf-8")
                ufold1_rewires_applied += count
            elif new_pat.search(txt):
                ufold1_already_rewired += 1
            else:
                raise RuntimeError(
                    f"Tempdir UFOLD1 check found neither `{old_imp}` nor `{new_imp}` in {rel_lean}"
                )

        if ufold1_rewires_applied == len(UFOLD1_CALLER_REWIRES) and ufold1_already_rewired == 0:
            detected_ufold1_mode = "pre_ufold1"
        elif ufold1_rewires_applied == 0 and ufold1_already_rewired == len(UFOLD1_CALLER_REWIRES):
            detected_ufold1_mode = "post_ufold1"
        else:
            raise RuntimeError(
                f"Mixed/partial UFOLD1 state in tempdir: applied={ufold1_rewires_applied}, already={ufold1_already_rewired}"
            )

        ed_chk = tmp_lean / "endogenous-discovery/check_endogenous_discovery.py"
        ed_txt = ed_chk.read_text(encoding="utf-8")
        if '"FiniteProbKrylov"' in ed_txt:
            ed_chk.write_text(
                ed_txt.replace('"FiniteProbKrylov"', '"ProbabilityCore.FiniteProbKrylov"'),
                encoding="utf-8",
            )
            ed_checker_rewired_in_sim = True
        elif '"ProbabilityCore.FiniteProbKrylov"' in ed_txt:
            ed_checker_rewired_in_sim = False
        else:
            raise RuntimeError(
                "Expected either FiniteProbKrylov or ProbabilityCore.FiniteProbKrylov in endogenous-discovery/check_endogenous_discovery.py"
            )

        # --- PHASE 1: Apply Atomic M5 19-Shell Retirement Patch inside tempdir ---
        # 1a. Delete all 4 shell directories (65 files including 23 .lean files & LayerJoins.lean umbrella)
        for d in SHELL_DIRS:
            shutil.rmtree(tmp_lean / d)

        # 1b. Update lakefile.toml
        lake_path = tmp_lean / "lakefile.toml"
        lake_path.write_text(
            _remove_lake_lib_blocks(lake_path.read_text(encoding="utf-8"), set(SHELL_LAKE_LIBS)),
            encoding="utf-8",
        )

        # 1c. Update periphery-manifest.json
        pm_path = tmp_lean / "periphery-manifest.json"
        pm_data = json.loads(pm_path.read_text(encoding="utf-8"))
        pm_data["modules"] = [m for m in pm_data["modules"] if m.get("role") != "compat-alias"]
        pm_path.write_text(json.dumps(pm_data, indent=2) + "\n", encoding="utf-8")

        # 1d. Update lean-architecture.json
        arch_path = tmp_lean / "lean-architecture.json"
        arch_data = json.loads(arch_path.read_text(encoding="utf-8"))
        shell_mod_set = {item.shell_module for item in SHELL_CANONICAL_MAP}
        for linfo in arch_data["layers"].values():
            if "lake_libs" in linfo:
                linfo["lake_libs"] = [x for x in linfo["lake_libs"] if x not in SHELL_LAKE_LIBS]
            if "modules" in linfo:
                linfo["modules"] = [x for x in linfo["modules"] if x not in shell_mod_set]
            if "compat_alias_modules" in linfo:
                linfo["compat_alias_modules"] = []
        arch_path.write_text(json.dumps(arch_data, indent=2) + "\n", encoding="utf-8")

        # 1e. Update FOUNDATION-FREEZE-v1.json & test_foundation_freeze.py
        active_mods = pm_data["modules"]
        active_total = len(active_mods)
        active_mathlib = sum(1 for m in active_mods if m.get("mathlib") is True)
        active_non_mathlib = active_total - active_mathlib
        active_layers = dict(sorted(Counter(m["layer"] for m in active_mods).items()))

        freeze_path = tmp_root / FREEZE_SPEC_REL
        freeze_data = json.loads(freeze_path.read_text(encoding="utf-8"))
        for bar in freeze_data["freeze_bar"]:
            if bar.get("id") == "bar_3_three_tier_contracts":
                bar["tier_b"]["expected_entries"] = active_total
                bar["tier_b"]["expected_mathlib_entries"] = active_mathlib
                bar["tier_b"]["expected_non_mathlib_entries"] = active_non_mathlib
                bar["tier_b"]["expected_layers"] = active_layers
        freeze_path.write_text(json.dumps(freeze_data, indent=2) + "\n", encoding="utf-8")

        ft_path = tmp_root / FREEZE_TEST_REL
        ft_txt = ft_path.read_text(encoding="utf-8")
        ft_new, ft_count = re.subn(
            r"self\.assertGreaterEqual\(live_total,\s*\d+\)",
            f"self.assertGreaterEqual(live_total, {active_total})",
            ft_txt,
        )
        if ft_count != 1:
            raise RuntimeError(
                f"Expected exactly 1 floor check `self.assertGreaterEqual(live_total, N)` in test_foundation_freeze.py, got {ft_count}"
            )
        ft_path.write_text(ft_new, encoding="utf-8")

        # 1f. Canonicalize all 7 record JSONs
        record_binding_errors: list[str] = []
        leftover_record_shell_paths: list[str] = []
        for rel in AFFECTED_RECORD_FILES:
            rpath = tmp_root / rel
            orig = json.loads(rpath.read_text(encoding="utf-8"))
            canon, _ = _canonicalize_record_dict(orig, rewrite_table, repo_root=tmp_root)
            serialized = json.dumps(canon, indent=2, ensure_ascii=False) + "\n"
            rpath.write_text(serialized, encoding="utf-8")
            if SHELL_DIR_PATH_RE.search(serialized):
                leftover_record_shell_paths.append(rel)
            # Verify canonical_source and all retained proof_bindings exist in tmp_root
            cs = canon.get("canonical_source")
            if isinstance(cs, str) and cs.startswith(LEAN_REL_ROOT.as_posix()) and not (tmp_root / cs).is_file():
                record_binding_errors.append(f"{rel}: missing canonical_source {cs}")
            for pb in canon.get("proof_bindings") or []:
                for key in ("source", "receipt"):
                    p_val = pb.get(key)
                    if isinstance(p_val, str) and not (tmp_root / p_val).is_file():
                        record_binding_errors.append(f"{rel}: missing proof_binding.{key} {p_val}")

        # 1g. Patch papers and authored docs
        leftover_paper_shell_paths: list[str] = []
        for rel in AFFECTED_PAPER_FILES:
            fp = tmp_root / rel
            updated = _rewrite_markdown_or_text_shell_paths(fp.read_text(encoding="utf-8"), rewrite_table)
            fp.write_text(updated, encoding="utf-8")
            if SHELL_DIR_PATH_RE.search(updated):
                leftover_paper_shell_paths.append(rel)

        leftover_doc_shell_paths: list[str] = []
        for rel in AFFECTED_AUTHORED_DOCS:
            fp = tmp_root / rel
            updated = _rewrite_markdown_or_text_shell_paths(fp.read_text(encoding="utf-8"), rewrite_table)
            fp.write_text(updated, encoding="utf-8")
            if SHELL_DIR_PATH_RE.search(updated):
                leftover_doc_shell_paths.append(rel)

        # 1h. Patch checkers & experiment scripts (UFOLD1 traps + cognitive-grammar-dissection + wall3)
        cc_chk = tmp_lean / "crypto-closure/check_crypto_closure.py"
        cc_txt = cc_chk.read_text(encoding="utf-8")
        cc_txt = cc_txt.replace("    'observational-fidelity/ObservationalFidelity.lean',\n", "")
        cc_txt = cc_txt.replace(", 'layer-joins/LayerJoins'", "")
        cc_chk.write_text(cc_txt, encoding="utf-8")

        pc_tamp = tmp_lean / "probability-closure/test_probability_closure_tampers.py"
        pc_txt = pc_tamp.read_text(encoding="utf-8").replace(
            "AUDIT_IMPORT\\tObservationalFidelity",
            "AUDIT_IMPORT\\tObservationalChannels.ObservationalFidelity",
        )
        pc_tamp.write_text(pc_txt, encoding="utf-8")

        for exp_rel in (
            "experiments/cognitive-grammar-dissection/mathlib_host_bridge.py",
            "experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py",
            "experiments/wall3-fixed-point/wall3_glyph_algebra.json",
        ):
            efp = tmp_root / exp_rel
            efp.write_text(
                _rewrite_markdown_or_text_shell_paths(efp.read_text(encoding="utf-8"), rewrite_table),
                encoding="utf-8",
            )

        # Patch continuous-ontology-lab checker (drop deleted pass-through dir mapping -> real-dynamics)
        col_fp = tmp_root / "experiments/continuous-ontology-lab/check_continuous_ontology_lab.py"
        col_txt = col_fp.read_text(encoding="utf-8")
        if '"PassThrough": LEAN_ROOT / "pass-through"' not in col_txt:
            raise RuntimeError("Expected PassThrough dir mapping in check_continuous_ontology_lab.py")
        col_fp.write_text(
            col_txt.replace(
                '"PassThrough": LEAN_ROOT / "pass-through"',
                '"RealDynamics": LEAN_ROOT / "real-dynamics"',
            ),
            encoding="utf-8",
        )

        # Mark tier1_rewire_plan.py retired in tempdir simulation
        t1_fp = tmp_root / "experiments/external-review-kit/tier1_rewire_plan.py"
        t1_fp.write_text(
            '"""Archived post-M5: all 19 compat-alias shells retired; Tier-1 callers rewired in UFOLD1 Slot 7."""\n'
            'STATUS = "shells_retired_in_m5"\n',
            encoding="utf-8",
        )

        leftover_script_shell_paths: list[str] = []
        for check_rel in (
            (LEAN_REL_ROOT / "crypto-closure/check_crypto_closure.py").as_posix(),
            "experiments/cognitive-grammar-dissection/mathlib_host_bridge.py",
            "experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py",
            "experiments/continuous-ontology-lab/check_continuous_ontology_lab.py",
            "experiments/external-review-kit/tier1_rewire_plan.py",
            "experiments/wall3-fixed-point/wall3_glyph_algebra.json",
        ):
            if SHELL_DIR_PATH_RE.search((tmp_root / check_rel).read_text(encoding="utf-8")):
                leftover_script_shell_paths.append(check_rel)

        # Verify ALL 12 preserved L1 negative tamper/denylist fixtures remain intact
        preserved_missing: list[str] = []
        for fix in PRESERVED_NEGATIVE_FIXTURES:
            txt = (tmp_root / fix["path"]).read_text(encoding="utf-8")
            if fix["token"] not in txt:
                preserved_missing.append(fix["path"])

        # --- PHASE 2: Run full manifest sync, DAG, Gate 4, and Freeze checks on tmp_lean ---
        sync_report = _check_tempdir_manifest_sync_and_dag(tmp_lean)

        if str(repo_root) not in sys.path:
            sys.path.insert(0, str(repo_root))
        from tools.research.tests import test_anti_drift_gates as adg  # noqa: E402

        missing_cards = adg.find_missing_admission_cards(tmp_lean)
        invalid_compat = adg.find_invalid_compat_alias_modules(tmp_lean)
        new_card_offenders = sorted(missing_cards - adg.GRANDFATHERED_ADMISSION_CARD_MODULES)
        stale_card_entries = sorted(adg.GRANDFATHERED_ADMISSION_CARD_MODULES - missing_cards)

        # Verify Foundation Freeze Tier-B floor invariants on mutated tempdir
        tier_b_cfg = next(
            b["tier_b"] for b in freeze_data["freeze_bar"] if b.get("id") == "bar_3_three_tier_contracts"
        )
        freeze_floor_ok = (
            active_total >= tier_b_cfg["expected_entries"]
            and active_mathlib >= tier_b_cfg["expected_mathlib_entries"]
            and active_non_mathlib >= tier_b_cfg["expected_non_mathlib_entries"]
            and all(
                active_layers.get(k, 0) >= v
                for k, v in tier_b_cfg["expected_layers"].items()
            )
        )

        deleted_dirs_remaining = [d for d in SHELL_DIRS if (tmp_lean / d).exists()]

        result = {
            "mode": "isolated_tempdir_atomic_simulation",
            "exact_lean_invocations": 0,
            "dot_lake_copied": False,
            "repo_working_tree_untouched": True,
            "staged_shell_files_deleted": staged_shell_files,
            "staged_active_lean_files": staged_lean_files,
            "ufold1_mode": detected_ufold1_mode,
            "ufold1_rewires_applied": ufold1_rewires_applied,
            "ufold1_already_rewired": ufold1_already_rewired,
            "ed_checker_rewired_in_sim": ed_checker_rewired_in_sim,
            "deleted_shell_dirs_remaining": deleted_dirs_remaining,
            "leftover_record_shell_paths": leftover_record_shell_paths,
            "record_binding_errors": record_binding_errors,
            "leftover_paper_shell_paths": leftover_paper_shell_paths,
            "leftover_doc_shell_paths": leftover_doc_shell_paths,
            "leftover_script_shell_paths": leftover_script_shell_paths,
            "preserved_negative_fixtures_count": len(PRESERVED_NEGATIVE_FIXTURES) - len(preserved_missing),
            "preserved_negative_fixtures_missing": preserved_missing,
            "l1_negative_tamper_fixtures_preserved": not preserved_missing,
            "manifest_sync": sync_report,
            "gate4_admission_cards": {
                "missing_count": len(missing_cards),
                "grandfathered_count": len(adg.GRANDFATHERED_ADMISSION_CARD_MODULES),
                "new_offenders": new_card_offenders,
                "stale_entries": stale_card_entries,
                "invalid_compat_alias_modules": invalid_compat,
                "passed": (not new_card_offenders and not stale_card_entries and not invalid_compat),
            },
            "foundation_freeze_tier_b": {
                "active_total": active_total,
                "active_mathlib": active_mathlib,
                "active_non_mathlib": active_non_mathlib,
                "active_layers": active_layers,
                "floor_ok": freeze_floor_ok,
            },
        }

        all_clean = (
            not deleted_dirs_remaining
            and not leftover_record_shell_paths
            and not record_binding_errors
            and not leftover_paper_shell_paths
            and not leftover_doc_shell_paths
            and not leftover_script_shell_paths
            and result["l1_negative_tamper_fixtures_preserved"]
            and not sync_report["orphan_shell_libs_in_lakefile"]
            and not sync_report["orphan_shell_entries_in_architecture"]
            and not sync_report["missing_from_arch"]
            and not sync_report["missing_from_manifest"]
            and not sync_report["unregistered_lake_dirs"]
            and not sync_report["unregistered_manifest_dirs"]
            and not sync_report["manifest_errors"]
            and not sync_report["leftover_lean_shell_imports"]
            and not sync_report["reverse_cross_layer_edges"]
            and not sync_report["package_scc_cycles"]
            and result["gate4_admission_cards"]["passed"]
            and freeze_floor_ok
        )
        result["all_invariants_passed"] = all_clean
        if not all_clean:
            raise RuntimeError(f"M5 tempdir dry-run failed invariant checks: {json.dumps(result, indent=2)}")
        return result


def build_retirement_manifest(repo_root: Path, run_dry_run: bool = True) -> dict[str, Any]:
    """Assemble the complete, deterministic M5 19-shell atomic retirement manifest."""
    if detect_retirement_mode(repo_root) == "post_m5_shells_retired":
        post_check = verify_post_m5_state(repo_root)
        sub_report = json.loads((repo_root / SUBTRACTION_REPORT_REL).read_text(encoding="utf-8"))
        fb = post_check["foundation_freeze_tier_b"]
        sync = post_check["manifest_sync"]
        payload: dict[str, Any] = {
            "schema_version": 2,
            "kit_name": "M5_19_Shell_Atomic_Retirement_Kit",
            "mode": "post_m5_shells_retired",
            "status": "executed_m5_shells_retired",
            "all_invariants_passed": post_check["all_invariants_passed"],
            "audit_mode": "EXACT_LEAN=0_static_stdlib",
            "rule2_note": "All 19 verified 0-declaration compat-alias forwarding shells were retired in M5 (Rule 4); zero-hit unmapped modules remain untouched as unmapped_yet per Rule 2.",
            "retired_shell_summary": {
                "shell_directories_deleted": [(LEAN_REL_ROOT / d).as_posix() + "/" for d in SHELL_DIRS],
                "shell_lake_libs_removed": list(SHELL_LAKE_LIBS),
                "shell_modules_retired_count": len(SHELL_CANONICAL_MAP),
                "deleted_shell_dirs_remaining": post_check["deleted_shell_dirs_remaining"],
                "retired_shells": post_check["retired_shells"],
            },
            "live_post_m5_state": {
                "active_periphery_modules": fb["active_total"],
                "active_mathlib_modules": fb["active_mathlib"],
                "active_non_mathlib_modules": fb["active_non_mathlib"],
                "compat_alias_modules_remaining": len(post_check["compat_alias_entries_remaining"]),
                "lakefile_lean_libs": sync["lake_libs_count"],
                "active_layers": fb["active_layers"],
                "foundation_freeze_count_mode": fb["count_mode"],
                "foundation_freeze_floor_ok": fb["floor_ok"],
                "historical_subtraction_report_baseline": {
                    "before": int(sub_report["summary"]["manifest_module_count"]),
                    "after": int(sub_report["summary"]["active_non_shell_count"]),
                    "delta": int(sub_report["summary"]["active_non_shell_count"]) - int(sub_report["summary"]["manifest_module_count"]),
                },
            },
            "canonicalized_targets": {
                "total_live_records_scanned": post_check["total_live_records_scanned"],
                "canonicalized_records_count": len(AFFECTED_RECORD_FILES),
                "canonicalized_records": list(AFFECTED_RECORD_FILES),
                "affected_papers_count": len(AFFECTED_PAPER_FILES),
                "affected_papers": list(AFFECTED_PAPER_FILES),
                "non_front_authored_docs_count": len(NON_FRONT_AUTHORED_DOCS),
                "non_front_authored_docs": list(NON_FRONT_AUTHORED_DOCS),
                "hc1_deferred_front_audit": post_check["hc1_deferred_front_audit"],
            },
            "preserved_negative_fixtures": post_check["preserved_negative_fixtures"],
            "post_m5_verification": post_check,
        }
        serialized = json.dumps(payload, indent=2, ensure_ascii=False)
        forbidden_home = "/" + "Users/"
        if forbidden_home in serialized:
            raise RuntimeError("Forbidden machine-home path literal detected in serialized M5 retirement manifest")
        return payload

    audit = _audit_live_shells(repo_root)
    dry_run = run_tempdir_dry_run(repo_root) if run_dry_run else None

    tool_and_experiment_updates = [
        {
            "path": (LEAN_REL_ROOT / "crypto-closure/check_crypto_closure.py").as_posix(),
            "category": "lean_package_checker_trap",
            "action": "remove_retired_shell_paths_from_FROZEN",
            "details": "Drop 'observational-fidelity/ObservationalFidelity.lean' (L70) and 'layer-joins/LayerJoins' (L72) from FROZEN.",
        },
        {
            "path": (LEAN_REL_ROOT / "probability-closure/test_probability_closure_tampers.py").as_posix(),
            "category": "lean_package_tamper_mock",
            "action": "update_mock_import_line",
            "details": "Update mock string 'AUDIT_IMPORT\\tObservationalFidelity' -> 'AUDIT_IMPORT\\tObservationalChannels.ObservationalFidelity' (L143).",
        },
        {
            "path": "experiments/external-review-kit/tier1_rewire_plan.py",
            "category": "experiment_audit_script_trap",
            "action": "update_to_shells_retired_mode_or_archive",
            "details": "_scan_shell_metadata raises RuntimeError when ObservationalFidelity.lean or FiniteProbKrylov.lean is deleted; update alongside test_tier1_rewire_plan.py (UFOLD1 Trap #3).",
        },
        {
            "path": "experiments/external-review-kit/test_tier1_rewire_plan.py",
            "category": "experiment_audit_test_trap",
            "action": "update_alongside_tier1_rewire_plan",
            "details": "Switch live shell existence test to verify post-M5 shells_retired status and 0 remaining shell imports.",
        },
        {
            "path": "experiments/cognitive-grammar-dissection/mathlib_host_bridge.py",
            "category": "experiment_host_bridge_receipt_pin",
            "action": "repoint_receipt_paths_to_canonical_mothers",
            "details": "Update layer-joins/{pauli-compatibility,dephasing}-verification.json -> quantum-operator-layer/quantum-operator-layer-verification.json and pass-through/pass-through-verification.json -> real-dynamics/real-dynamics-verification.json.",
        },
        {
            "path": "experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py",
            "category": "experiment_host_bridge_test",
            "action": "repoint_tamper_source_path",
            "details": "Update L99 layer-joins/LayerJoins/PauliCompatibility.lean -> quantum-operator-layer/QuantumOperatorLayer/PauliCompatibility.lean.",
        },
        {
            "path": "experiments/cognitive-grammar-dissection/full_set_125_v4_dissection.json",
            "category": "experiment_host_bridge_artifact",
            "action": "regenerate_or_repoint_receipt_paths",
            "details": "Refresh alongside full_set_125_dissection.json and host_bridge_receipt.json after mathlib_host_bridge.py repoint.",
        },
        {
            "path": "experiments/continuous-ontology-lab/check_continuous_ontology_lab.py",
            "category": "experiment_lab_checker_dir_map",
            "action": "repoint_retired_passthrough_dir_mapping",
            "details": 'Replace L79 `"PassThrough": LEAN_ROOT / "pass-through"` with `"RealDynamics": LEAN_ROOT / "real-dynamics"` (dir deleted in M5).',
        },
        {
            "path": "experiments/wall3-fixed-point/wall3_glyph_algebra.json",
            "category": "wall3_prc10_coordinated",
            "action": "repoint_domain_module_with_hc1_prc10",
            "details": "Coordinate with PRC10/HC1: update L1338 'layer-joins/LayerJoins/Dephasing.lean' -> 'quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean' and run verify_wall3_fixed_point.py --write-census on lakefile.toml change (HC1 Gate #6).",
        },
        {
            "path": "tools/research/tests/test_foundation_freeze.py",
            "category": "repo_gate_test",
            "action": f"update_tier_b_floor_from_{audit['freeze_test_floor_before']}_to_{audit['manifest_after']}",
            "details": (
                f"Update L341 self.assertGreaterEqual(live_total, {audit['freeze_test_floor_before']}) -> "
                f"{audit['manifest_after']} in lockstep with _process/FOUNDATION-FREEZE-v1.json."
            ),
        },
        {
            "path": "tools/research/architecture_map.py",
            "category": "diagram_prose_optional",
            "action": "optional_label_refresh",
            "details": "No shell file paths; optional SVG label cleanup from FiniteProbKrylov/ObservationalFidelity to ProbabilityCore/ObservationalChannels.",
        },
        {
            "path": "tools/research/daoli_glyph_dag.py",
            "category": "diagram_prose_optional",
            "action": "keep_L473_denylist_optional_L1945_label",
            "details": "Keep L473 FORBIDDEN_CORE_IMPORTS intact; optional L1945 Mermaid label cleanup removing LayerJoins.",
        },
    ]

    hc1_coupled_gates = [
        {
            "gate": "HC1-1_foundation_freeze_tier_b_floor",
            "status": "patch_required_atomically",
            "detail": (
                f"_process/FOUNDATION-FREEZE-v1.json bar_3.tier_b has count_mode='at_least' floor "
                f"{audit['freeze_tier_b_before']['expected_entries']} total / "
                f"{audit['freeze_tier_b_before']['expected_mathlib_entries']} Mathlib; retiring 19 shells "
                f"moves live HEAD {audit['manifest_before']} -> {audit['manifest_after']} total and "
                f"{audit['mathlib_before']} -> {audit['mathlib_after']} Mathlib. Update FOUNDATION-FREEZE-v1.json "
                f"+ test_foundation_freeze.py:341 atomically."
            ),
        },
        {
            "gate": "HC1-2_atomic_four_way_manifest_removal",
            "status": "verified_in_tempdir_dry_run",
            "detail": "Remove 4 [[lean_lib]] blocks from lakefile.toml, 19 compat-alias entries from periphery-manifest.json, and 4 lake_libs + 19 modules + compat_alias_modules from lean-architecture.json in one atomic commit.",
        },
        {
            "gate": "HC1-3_grandfathered_admission_card_ratchet",
            "status": "already_cleared_zero_stale",
            "detail": (
                "GRANDFATHERED_ADMISSION_CARD_MODULES was already ratcheted 38 -> 22 in commit 108672aeae "
                "when role=='compat-alias' was excluded from Gate 4; intersection with the 19 shells is 0, "
                "so live ratchet holds cleanly at 22 -> 22 with 0 stale entries."
            ),
        },
        {
            "gate": "HC1-4_live_records_strict_fresh",
            "status": f"patch_required_for_{len(audit['records_with_shell_paths'])}_of_{audit['total_live_records_scanned']}_records",
            "detail": (
                f"Scanned all {audit['total_live_records_scanned']} live records: exactly {len(audit['records_with_shell_paths'])} "
                f"cite shell .lean/checker/receipt paths (and already carry canonical mother proof_bindings side-by-side); "
                f"{len(audit['records_prose_or_ns_only'])} additional records mention preserved Lean namespaces/prose only and require no path migration."
            ),
        },
        {
            "gate": "HC1-5_en_zh_fronts_and_zh_editions",
            "status": "patch_required_plus_zh_fronts_refresh",
            "detail": (
                f"Update {len(audit['authored_doc_audits'])} shell-path authored docs + {len(audit['prose_doc_audits'])} stale count/prose fronts "
                f"(HUMAN-AUDIT-GUIDE & CANONICAL-MAP EN/ZH); run tools/research/zh_fronts.py --revised on "
                f"{', '.join(audit['zh_editions_refresh_targets'])} to refresh _process/navigation/zh-editions.json."
            ),
        },
        {
            "gate": "HC1-6_wall3_census_refresh",
            "status": "coordinate_with_hc1_prc10",
            "detail": (
                f"Because lakefile.toml changes ({audit['lake_libs_before']} -> {audit['lake_libs_after']} libs), "
                f"HC1 runs verify_wall3_fixed_point.py --write-census at train time (PRC10 owns experiments/wall3-fixed-point/)."
            ),
        },
    ]

    ufold1_traps = [
        {
            "trap": "UFOLD1-1_crypto_closure_FROZEN",
            "path": (LEAN_REL_ROOT / "crypto-closure/check_crypto_closure.py").as_posix(),
            "resolution": "Drop both 'observational-fidelity/ObservationalFidelity.lean' (L70) and 'layer-joins/LayerJoins' (L72) from FROZEN.",
        },
        {
            "trap": "UFOLD1-2_layer_joins_umbrella_wrapper",
            "path": (LEAN_REL_ROOT / "layer-joins/LayerJoins.lean").as_posix(),
            "resolution": "Deleted atomically as part of removing layer-joins/ (all 17 .lean files + 16 checkers + 16 receipts + README + lean-toolchain = 51 files).",
        },
        {
            "trap": "UFOLD1-3_tier1_rewire_plan_disk_assertion",
            "path": "experiments/external-review-kit/tier1_rewire_plan.py",
            "resolution": "Update _scan_shell_metadata & test_tier1_rewire_plan.py to post-M5 shells_retired archival state before deleting shell files.",
        },
        {
            "trap": "UFOLD1-4_preserve_l1_negative_tamper_fixtures",
            "paths": [p["path"] for p in PRESERVED_NEGATIVE_FIXTURES],
            "resolution": f"Keep all {len(PRESERVED_NEGATIVE_FIXTURES)} L1 negative tamper/denylist fixtures intact; never delete negative guards.",
        },
    ]

    zh_targets_cli = " ".join(audit["zh_editions_refresh_targets"])
    post_cutover_commands = [
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest tools.research.tests.test_lean_manifest_sync tools.research.tests.test_anti_drift_gates tools.research.tests.test_foundation_freeze -v",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --check-stale --check-tampers",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/check_foundation_freeze.py",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research render",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research check --strict-fresh",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research links",
        f"PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/zh_fronts.py --revised {zh_targets_cli}",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wall3-fixed-point/verify_wall3_fixed_point.py --write-census",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py experiments/external-review-kit/test_tier1_rewire_plan.py -v",
    ]

    manifest_payload: dict[str, Any] = {
        "schema_version": 1,
        "kit_name": "M5_19_Shell_Atomic_Retirement_Kit",
        "status": "ready_after_ufold1_slot7",
        "ufold1_mode_detected": audit["ufold1_mode"],
        "audit_mode": "EXACT_LEAN=0_static_stdlib",
        "rule2_note": "All 19 targets are verified 0-declaration compat-alias forwarding shells explicitly subsumed by canonical mother modules (Rule 4); zero-hit unmapped modules remain untouched as unmapped_yet per Rule 2.",
        "prerequisite": {
            "row": "UFOLD1",
            "slot": "Solo -j 1 Slot 7",
            "detected_mode": audit["ufold1_mode"],
            "caller_packages_rewired": 7,
            "lean_import_lines_rewired": len(UFOLD1_CALLER_REWIRES),
            "live_lean_callers_remaining": len(audit["live_lean_callers"]),
            "checker_allowlist_rewired": (LEAN_REL_ROOT / "endogenous-discovery/check_endogenous_discovery.py").as_posix(),
            "ed_checker_already_rewired_live": audit["ed_checker_rewired_live"],
            "rewires": [
                {
                    "path": (LEAN_REL_ROOT / p).as_posix(),
                    "old_import": old_i,
                    "new_import": new_i,
                }
                for p, old_i, new_i in UFOLD1_CALLER_REWIRES
            ],
        },
        "manifest_delta": {
            "live_head_periphery_modules": {
                "before": audit["manifest_before"],
                "after": audit["manifest_after"],
                "delta": audit["manifest_after"] - audit["manifest_before"],
                "dynamic_computation_note": (
                    "Computed dynamically from live periphery-manifest.json at runtime; "
                    "pre-HC-TRAIN-68 main snapshot is 122 -> 103, and post-SS1 LivingCoexistence (#123) yields 123 -> 104 (delta always -19)."
                ),
            },
            "historical_subtraction_report_baseline": {
                "before": audit["historical_subtraction_report_before"],
                "after": audit["historical_subtraction_report_after"],
                "delta": audit["historical_subtraction_report_after"] - audit["historical_subtraction_report_before"],
                "reconciliation_note": (
                    f"Historical subtraction_report.json baseline was {audit['historical_subtraction_report_before']} -> "
                    f"{audit['historical_subtraction_report_after']}; live checkout at generation time is "
                    f"{audit['manifest_before']} -> {audit['manifest_after']} (delta {audit['manifest_after'] - audit['manifest_before']})."
                ),
            },
            "compat_alias_shells": {
                "before": audit["compat_alias_before"],
                "after": audit["compat_alias_after"],
                "delta": -audit["compat_alias_before"],
            },
            "lakefile_lean_libs": {
                "before": audit["lake_libs_before"],
                "after": audit["lake_libs_after"],
                "delta": audit["lake_libs_after"] - audit["lake_libs_before"],
                "removed_libs": list(SHELL_LAKE_LIBS),
            },
            "mathlib_split": {
                "mathlib_before": audit["mathlib_before"],
                "mathlib_after": audit["mathlib_after"],
                "non_mathlib_before": audit["non_mathlib_before"],
                "non_mathlib_after": audit["non_mathlib_after"],
            },
            "layer_counts_before": audit["layers_before"],
            "layer_counts_after": audit["layers_after"],
            "arch_compat_alias_before": audit["arch_compat_alias_before"],
            "grandfathered_ratchets": audit["ratchets_live"],
            "foundation_freeze_tier_b_update": {
                "file": FREEZE_SPEC_REL.as_posix(),
                "before": audit["freeze_tier_b_before"],
                "after": {
                    "count_mode": "at_least",
                    "expected_entries": audit["manifest_after"],
                    "max_stale_entries": 0,
                    "expected_mathlib_entries": audit["mathlib_after"],
                    "expected_non_mathlib_entries": audit["non_mathlib_after"],
                    "require_unified_toolchain": True,
                    "expected_layers": audit["layers_after"],
                },
            },
        },
        "deleted_shell_inventory": {
            "shell_directories": [(LEAN_REL_ROOT / d).as_posix() + "/" for d in SHELL_DIRS],
            "shell_modules_count": len(audit["shells"]),
            "deleted_lean_files_count": len(audit["deleted_lean_files"]),
            "deleted_files_total": len(audit["deleted_files"]),
            "by_directory": audit["deleted_by_dir"],
            "deleted_lean_files": audit["deleted_lean_files"],
            "deleted_all_files": audit["deleted_files"],
        },
        "shells": audit["shells"],
        "record_canonicalization_targets": {
            "total_live_records_scanned": audit["total_live_records_scanned"],
            "records_requiring_path_canonicalization_count": len(audit["records_with_shell_paths"]),
            "records_prose_or_preserved_namespace_only_count": len(audit["records_prose_or_ns_only"]),
            "records_prose_or_preserved_namespace_only": audit["records_prose_or_ns_only"],
            "targets": audit["records_with_shell_paths"],
        },
        "paper_migrations": {
            "paper_files_requiring_path_migration_count": len(audit["paper_audits"]),
            "targets": audit["paper_audits"],
            "citation_manifests_checked": audit["citation_manifest_checks"],
            "verifier_scripts_note": (
                "papers/knowing-from-within/companion/verify_paper_claims.py and "
                "papers/beyond-prestated-frames/companion/verify_paper5_claims.py reference preserved "
                "Lean namespaces (ObservationalFidelity, LayerJoins, PassThrough) and resolve receipts via "
                "CITATION-MANIFEST.json, which already contains 0 shell paths."
            ),
        },
        "authored_doc_and_zh_front_migrations": {
            "authored_docs_count": len(audit["authored_doc_audits"]),
            "prose_and_count_docs_count": len(audit["prose_doc_audits"]),
            "zh_editions_refresh_targets": audit["zh_editions_refresh_targets"],
            "targets": audit["authored_doc_audits"],
            "prose_and_count_targets": audit["prose_doc_audits"],
        },
        "tool_checker_and_experiment_updates": tool_and_experiment_updates,
        "preserved_negative_fixtures": audit["preserved_negative_fixtures"],
        "ufold1_traps": ufold1_traps,
        "hc1_coupled_gates": hc1_coupled_gates,
        "post_cutover_commands": post_cutover_commands,
        "tempdir_dry_run": dry_run,
    }

    serialized = json.dumps(manifest_payload, indent=2, ensure_ascii=False)
    forbidden_home = "/" + "Users/"
    if forbidden_home in serialized:
        raise RuntimeError("Forbidden machine-home path literal detected in serialized M5 retirement manifest")
    return manifest_payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate and dry-run verify the M5 19-Shell Atomic Retirement Kit (EXACT_LEAN=0)."
    )
    parser.add_argument(
        "--write-manifest",
        action="store_true",
        help="Write deterministic JSON manifest to experiments/m5-shell-retirement-kit/results/m5_retirement_manifest.json.",
    )
    parser.add_argument(
        "--dry-run-tempdir",
        action="store_true",
        help="Run the isolated tempfile.TemporaryDirectory atomic M5 patch simulation and print JSON results.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print full JSON manifest to stdout.",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Audit live checkout + run tempdir dry-run without writing files.",
    )
    args = parser.parse_args(argv)

    repo_root = find_repo_root()
    if args.dry_run_tempdir and not (args.write_manifest or args.json or args.check_only):
        dry = run_tempdir_dry_run(repo_root)
        sys.stdout.write(json.dumps(dry, indent=2, ensure_ascii=False) + "\n")
        return 0

    manifest = build_retirement_manifest(repo_root, run_dry_run=True)

    if args.write_manifest:
        out_path = repo_root / DEFAULT_MANIFEST_REL
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.json:
        sys.stdout.write(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
        return 0

    if manifest.get("mode") == "post_m5_shells_retired":
        st = manifest["live_post_m5_state"]
        pv = manifest["post_m5_verification"]
        sys.stdout.write(
            "M5_POST_RETIREMENT_OK "
            f"mode={manifest['mode']} "
            f"active_modules={st['active_periphery_modules']} "
            f"mathlib={st['active_mathlib_modules']} "
            f"non_mathlib={st['active_non_mathlib_modules']} "
            f"compat_alias={st['compat_alias_modules_remaining']} "
            f"lake_libs={st['lakefile_lean_libs']} "
            f"preserved_fixtures={pv['preserved_negative_fixtures_count']} "
            f"all_invariants_passed={manifest['all_invariants_passed']}\n"
        )
        return 0

    delta = manifest["manifest_delta"]
    del_inv = manifest["deleted_shell_inventory"]
    dry = manifest["tempdir_dry_run"]
    sys.stdout.write(
        "M5_RETIREMENT_KIT_OK "
        f"shells={del_inv['shell_modules_count']} "
        f"lean_files={del_inv['deleted_lean_files_count']} "
        f"total_deleted={del_inv['deleted_files_total']} "
        f"modules={delta['live_head_periphery_modules']['before']}->{delta['live_head_periphery_modules']['after']} "
        f"lake_libs={delta['lakefile_lean_libs']['before']}->{delta['lakefile_lean_libs']['after']} "
        f"records={manifest['record_canonicalization_targets']['records_requiring_path_canonicalization_count']} "
        f"papers={manifest['paper_migrations']['paper_files_requiring_path_migration_count']} "
        f"tempdir_clean={dry['all_invariants_passed']}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
