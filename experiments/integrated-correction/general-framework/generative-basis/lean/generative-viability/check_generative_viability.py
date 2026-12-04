#!/usr/bin/env python3
"""GenerativeViability wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks 7 zero-axiom L1 modules (Core, reading modules, NonPossessiveSupport) plus L2/L3
bridges. Outside this scope: empirical biological/cognitive fit and unmodeled external norms.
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
    "On GenerativeViability (Core, ReserveCoupledReading, HoldBeforeSteering, RefinedReadingPartitions, "
    "CoRegulationAndNetworks, PlanTransferAndOptions, NonPossessiveSupport at 0 axioms over Init + Becoming.*; "
    "plus L2/L3 bridges ContinuousFEPBridge, DynamicSubalgebraBoundary, ReserveCoupledReadingBridges under "
    "standard axioms; and import-only root): closed-loop variational cone, inhibitory hold, CF2 precision-agility "
    "wall, and Firewall 2 witnesses. Outside the formalism: empirical correspondence and unmodeled real-world shocks."
)

SUBMODULES = [
    "GenerativeViability.CoreTheory",
    "GenerativeViability.CoreComposition",
    "GenerativeViability.CoreWitnesses",
    "GenerativeViability.Core",
    "GenerativeViability.ReserveCoupledReadingTheory",
    "GenerativeViability.ReserveCoupledReadingWitnesses",
    "GenerativeViability.ReserveCoupledReading",
    "GenerativeViability.HoldBeforeSteeringTheory",
    "GenerativeViability.HoldBeforeSteeringOrdered",
    "GenerativeViability.HoldBeforeSteeringWitnesses",
    "GenerativeViability.HoldBeforeSteering",
    "GenerativeViability.RefinedReadingPartitions",
    "GenerativeViability.CoRegulationAndNetworks",
    "GenerativeViability.PlanTransferAndOptions",
    "GenerativeViability.NonPossessiveSupportTheory",
    "GenerativeViability.NonPossessiveSupportWitnesses",
    "GenerativeViability.NonPossessiveSupport",
    "GenerativeViability.ContinuousFEPBridge",
    "GenerativeViability.DynamicSubalgebraBoundaryTheory",
    "GenerativeViability.DynamicSubalgebraBoundaryWitnesses",
    "GenerativeViability.DynamicSubalgebraBoundary",
    "GenerativeViability.ReserveCoupledReadingBridgesTheory",
    "GenerativeViability.ReserveCoupledReadingBridgesWitnesses",
    "GenerativeViability.ReserveCoupledReadingBridges",
]

ZERO_AXIOM_MODULES = frozenset({
    "GenerativeViability.CoreTheory",
    "GenerativeViability.CoreComposition",
    "GenerativeViability.CoreWitnesses",
    "GenerativeViability.Core",
    "GenerativeViability.ReserveCoupledReadingTheory",
    "GenerativeViability.ReserveCoupledReadingWitnesses",
    "GenerativeViability.ReserveCoupledReading",
    "GenerativeViability.HoldBeforeSteeringTheory",
    "GenerativeViability.HoldBeforeSteeringOrdered",
    "GenerativeViability.HoldBeforeSteeringWitnesses",
    "GenerativeViability.HoldBeforeSteering",
    "GenerativeViability.RefinedReadingPartitions",
    "GenerativeViability.CoRegulationAndNetworks",
    "GenerativeViability.PlanTransferAndOptions",
    "GenerativeViability.NonPossessiveSupportTheory",
    "GenerativeViability.NonPossessiveSupportWitnesses",
    "GenerativeViability.NonPossessiveSupport",
})

BARREL_MODULES = frozenset({
    "GenerativeViability.Core",
    "GenerativeViability.ReserveCoupledReading",
    "GenerativeViability.HoldBeforeSteering",
    "GenerativeViability.NonPossessiveSupport",
    "GenerativeViability.DynamicSubalgebraBoundary",
    "GenerativeViability.ReserveCoupledReadingBridges",
})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Std", "Mathlib", "OperationalSpace", "ProbabilityCore", "ObservationalChannels",
        "RealDynamics", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel",
        "GenerativeViability.ContinuousFEPBridge",
        "GenerativeViability.DynamicSubalgebraBoundaryTheory",
        "GenerativeViability.DynamicSubalgebraBoundaryWitnesses",
        "GenerativeViability.DynamicSubalgebraBoundary",
        "GenerativeViability.ReserveCoupledReadingBridgesTheory",
        "GenerativeViability.ReserveCoupledReadingBridgesWitnesses",
        "GenerativeViability.ReserveCoupledReadingBridges",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="GenerativeViability",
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
