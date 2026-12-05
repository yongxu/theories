#!/usr/bin/env python3
"""OpenConcern wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks #26 OpenConcern: 0-axiom Core & HarmAwareCondensation, strict L2-without-project-L3
isolation on ReplicatorThresholds/MeasuredHandoffs/NetworkHandoffs, OperatorConcern/CrossLayerCondensation,
and Tier A foundation freeze alignment. Outside the formalism: empirical harm estimation & ethical norms.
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
    "OpenConcern (#26 L1-L3 constructive open-concern package): Core & HarmAwareCondensation "
    "(0 authored axioms, Mathlib-isolated); ReplicatorThresholds, MeasuredHandoffs, & NetworkHandoffs "
    "(L2 strictly isolated from project-L3 modules); OperatorConcern & CrossLayerCondensation "
    "(standard Mathlib axioms); and import-only root OpenConcern. Outside the formalism: empirical harm "
    "calibration, finite-sample premise verification, and normative ethical claims (Firewall 2 preserved)."
)

SUBMODULES = [
    "OpenConcern.CoreTheory",
    "OpenConcern.CoreWitnesses",
    "OpenConcern.Core",
    "OpenConcern.HarmAwareCondensationTheory",
    "OpenConcern.HarmAwareCondensationW3",
    "OpenConcern.HarmAwareCondensationWitnesses",
    "OpenConcern.HarmAwareCondensation",
    "OpenConcern.ReplicatorThresholdsTheory",
    "OpenConcern.ReplicatorThresholdsWitnesses",
    "OpenConcern.ReplicatorThresholds",
    "OpenConcern.MeasuredHandoffs",
    "OpenConcern.NetworkHandoffs",
    "OpenConcern.OperatorConcernTheory",
    "OpenConcern.OperatorConcernWitnesses",
    "OpenConcern.OperatorConcern",
    "OpenConcern.CrossLayerCondensation",
]

ZERO_AXIOM_MODULES = frozenset({
    "OpenConcern.CoreTheory",
    "OpenConcern.CoreWitnesses",
    "OpenConcern.Core",
    "OpenConcern.HarmAwareCondensationTheory",
    "OpenConcern.HarmAwareCondensationW3",
    "OpenConcern.HarmAwareCondensationWitnesses",
    "OpenConcern.HarmAwareCondensation",
})

BARREL_MODULES = frozenset({
    "OpenConcern.Core",
    "OpenConcern.HarmAwareCondensation",
    "OpenConcern.ReplicatorThresholds",
    "OpenConcern.OperatorConcern",
})

_PROJECT_L3_PREFIXES = (
    "QuantumOperatorLayer", "OpenOntology.OperatorTower",
    "ScaleIrreducibility.OperatorBoundary", "GenerativeViability.DynamicSubalgebraBoundary",
    "OpenConcern.OperatorConcern", "OpenConcern.OperatorConcernTheory",
    "OpenConcern.OperatorConcernWitnesses", "UniversalKernel.Instances",
    "UniversalKernel.ClassicalitySeparations",
)

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib", "Std", "OperationalSpace", "ProbabilityCore", "ObservationalChannels",
        "RealDynamics", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel",
        "OpenConcern.ReplicatorThresholdsTheory", "OpenConcern.ReplicatorThresholdsWitnesses",
        "OpenConcern.ReplicatorThresholds", "OpenConcern.MeasuredHandoffs",
        "OpenConcern.NetworkHandoffs", "OpenConcern.OperatorConcernTheory",
        "OpenConcern.OperatorConcernWitnesses", "OpenConcern.OperatorConcern",
        "OpenConcern.CrossLayerCondensation",
    ),
    "per_module_forbidden_prefixes": {
        "OpenConcern.ReplicatorThresholdsTheory": _PROJECT_L3_PREFIXES,
        "OpenConcern.ReplicatorThresholdsWitnesses": _PROJECT_L3_PREFIXES,
        "OpenConcern.ReplicatorThresholds": _PROJECT_L3_PREFIXES,
        "OpenConcern.MeasuredHandoffs": _PROJECT_L3_PREFIXES,
        "OpenConcern.NetworkHandoffs": _PROJECT_L3_PREFIXES,
    },
    "check_kernel_imports": True,
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="OpenConcern",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        barrel_modules=BARREL_MODULES,
        foundation_freeze_check=True,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        argv=argv,
    )


if __name__ == "__main__":
    main()
