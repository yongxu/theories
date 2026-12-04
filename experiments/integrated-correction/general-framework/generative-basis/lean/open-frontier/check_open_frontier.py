#!/usr/bin/env python3
"""OpenFrontier wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks OpenFrontier (Rows OF1-OF6) L1/L2 isolation, zero-axiom cores, and
standard Mathlib axioms. Does not certify empirical premise satisfaction outside
the formalism (Rule 2 empirical correspondence) or physical dynamics not modeled here.
"""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))

import module_checker as mc  # noqa: E402

SCOPE = (
    "OpenFrontier (Rows OF1-OF6, 6-track L1/L2 exploration of DIRECTION.md): "
    "ConcernMorphogenesis & EvolvingCertificatesCore (0-axiom Init + Becoming.* L1), "
    "plus L2 tracks EvolvingCertificates, NonMarkovRobustness, BasinSelectionFirewall, "
    "InfiniteDimAndRecovery, AsymmetricZhige, and Synthesis (standard Mathlib axioms; zero project-L3). "
    "Outside the formalism: empirical correspondence, finite-sample model fit, and physical correspondence "
    "(Rule 2 failure/wall boundaries remain external to the proof kernel)."
)

SUBMODULES = [
    "OpenFrontier.ConcernMorphogenesis",
    "OpenFrontier.EvolvingCertificatesCoreTheory",
    "OpenFrontier.EvolvingCertificatesCoreWitnesses",
    "OpenFrontier.EvolvingCertificatesCore",
    "OpenFrontier.EvolvingCertificates",
    "OpenFrontier.NonMarkovRobustnessTheory",
    "OpenFrontier.NonMarkovRobustnessWitnesses",
    "OpenFrontier.NonMarkovRobustness",
    "OpenFrontier.BasinSelectionFirewallTheory",
    "OpenFrontier.BasinSelectionFirewallWitnesses",
    "OpenFrontier.BasinSelectionFirewall",
    "OpenFrontier.InfiniteDimAndRecovery",
    "OpenFrontier.AsymmetricZhige",
    "OpenFrontier.Synthesis",
]

ZERO_AXIOM_MODULES = frozenset({
    "OpenFrontier.ConcernMorphogenesis",
    "OpenFrontier.EvolvingCertificatesCoreTheory",
    "OpenFrontier.EvolvingCertificatesCoreWitnesses",
    "OpenFrontier.EvolvingCertificatesCore",
})

BARREL_MODULES = frozenset({
    "OpenFrontier.EvolvingCertificatesCore",
    "OpenFrontier.NonMarkovRobustness",
    "OpenFrontier.BasinSelectionFirewall",
    "OpenFrontier.InfiniteDimAndRecovery",
})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Std", "Mathlib", "OperationalSpace", "ProbabilityCore", "ObservationalChannels",
        "RealDynamics", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel", "ResourceSpectrum",
        "PassThrough", "OverlappingBoundaries", "OpenConcern", "ScaleIrreducibility",
        "ConstructiveSynthesis", "OpenFrontier.EvolvingCertificates",
        "OpenFrontier.NonMarkovRobustnessTheory", "OpenFrontier.NonMarkovRobustnessWitnesses",
        "OpenFrontier.NonMarkovRobustness",
        "OpenFrontier.BasinSelectionFirewallTheory", "OpenFrontier.BasinSelectionFirewallWitnesses",
        "OpenFrontier.BasinSelectionFirewall", "OpenFrontier.InfiniteDimAndRecovery",
        "OpenFrontier.AsymmetricZhige", "OpenFrontier.Synthesis",
    ),
    "package_forbidden_prefixes": (
        "QuantumOperatorLayer", "UniversalKernel.Instances", "UniversalKernel.ClassicalitySeparations",
        "OpenConcern.OperatorConcern", "OpenOntology.OperatorTower", "ScaleIrreducibility.OperatorBoundary",
        "GenerativeViability.DynamicSubalgebraBoundary",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="OpenFrontier",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        barrel_modules=BARREL_MODULES,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        argv=argv,
    )


if __name__ == "__main__":
    main()
