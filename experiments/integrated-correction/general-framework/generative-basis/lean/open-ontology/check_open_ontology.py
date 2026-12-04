#!/usr/bin/env python3
"""OpenOntology wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks 0-axiom Core & ScaleCondensation plus L2/L3 condensation/tower modules and Tier A
foundation freeze alignment. Outside this scope: empirical ontological identification & norms.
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
    "OpenOntology (L1-L3 constructive open-ontology & scale condensation): Core & ScaleCondensation "
    "(0 authored axioms, Mathlib-isolated: universal non-sealing, diagonal guard extension, W1 two-wall "
    "necessity cone, behavioral congruence); ContinuousCondensation, OperatorTower, & CrossLayerCondensation "
    "(standard Mathlib axioms); and import-only root. Outside the proof: empirical domain correspondence, "
    "finite-sample partition discovery walls, and normative commitments (Firewall 2 preserved)."
)

SUBMODULES = [
    "OpenOntology.CoreTheory",
    "OpenOntology.CoreBridges",
    "OpenOntology.CoreWitnesses",
    "OpenOntology.Core",
    "OpenOntology.ScaleCondensationTheory",
    "OpenOntology.ScaleCondensationWitnesses",
    "OpenOntology.ScaleCondensationWalls",
    "OpenOntology.ScaleCondensation",
    "OpenOntology.ContinuousCondensationTheory",
    "OpenOntology.ContinuousCondensationWitnesses",
    "OpenOntology.ContinuousCondensation",
    "OpenOntology.OperatorTowerTheory",
    "OpenOntology.OperatorTowerWitnesses",
    "OpenOntology.OperatorTower",
    "OpenOntology.CrossLayerCondensation",
]

ZERO_AXIOM_MODULES = frozenset({
    "OpenOntology.CoreTheory",
    "OpenOntology.CoreBridges",
    "OpenOntology.CoreWitnesses",
    "OpenOntology.Core",
    "OpenOntology.ScaleCondensationTheory",
    "OpenOntology.ScaleCondensationWitnesses",
    "OpenOntology.ScaleCondensationWalls",
    "OpenOntology.ScaleCondensation",
})

BARREL_MODULES = frozenset({
    "OpenOntology.Core",
    "OpenOntology.ScaleCondensation",
    "OpenOntology.ContinuousCondensation",
    "OpenOntology.OperatorTower",
})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib", "Std", "OperationalSpace", "ObservationalFidelity", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel",
        "OpenOntology.ContinuousCondensationTheory", "OpenOntology.ContinuousCondensationWitnesses",
        "OpenOntology.ContinuousCondensation",
        "OpenOntology.OperatorTowerTheory", "OpenOntology.OperatorTowerWitnesses",
        "OpenOntology.OperatorTower",
        "OpenOntology.CrossLayerCondensation",
    ),
    "check_kernel_imports": True,
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="OpenOntology",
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
