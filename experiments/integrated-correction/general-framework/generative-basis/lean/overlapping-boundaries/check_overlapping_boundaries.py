#!/usr/bin/env python3
"""OverlappingBoundaries wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks OverlappingBoundaries (Rows OB1, OB2, SB1) 0-axiom Core/StoppingConflictCore/
ObservableInquiryAndException and L2 DynamicsAndRegimes/StoppingConflictDynamics. Outside this scope:
empirical conflict dynamics and political/ethical interpretation beyond the formal witnesses.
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
    "OverlappingBoundaries (Rows OB1 + OB2 + SB1, L1/L2 join): Core, StoppingConflictCore, & "
    "ObservableInquiryAndException (0-axiom Init L1), DynamicsAndRegimes & StoppingConflictDynamics "
    "(Mathlib L2: pushback gain, zhigePush deadband, APS reopening), and import-only root "
    "OverlappingBoundaries. Outside the proof: empirical deterrence calibration, physical conflict "
    "modeling, and normative judgment (Firewall 2 preserves evaluative independence)."
)

SUBMODULES = [
    "OverlappingBoundaries.Core",
    "OverlappingBoundaries.DynamicsAndRegimes",
    "OverlappingBoundaries.StoppingConflictCore",
    "OverlappingBoundaries.StoppingConflictDynamics",
    "OverlappingBoundaries.ObservableInquiryAndException",
]

ZERO_AXIOM_MODULES = frozenset({
    "OverlappingBoundaries.Core",
    "OverlappingBoundaries.StoppingConflictCore",
    "OverlappingBoundaries.ObservableInquiryAndException",
})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib", "OperationalSpace", "ObservationalFidelity", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel",
        "ConstructiveSynthesis.APSSelfGeneration", "ConstructiveSynthesis.PartialObsSynthesis",
        "ConstructiveSynthesis.VilleSupermartingale", "ConstructiveSynthesis.ExponentialBarrierCrossing",
        "ConstructiveSynthesis.WaldChernoffDetection", "ConstructiveSynthesis.NonStationarySGDTracking",
        "ConstructiveSynthesis.StochasticDissipativity", "ConstructiveSynthesis.ControlBridge",
        "ConstructiveSynthesis.GfpBridge", "ScaleIrreducibility",
        "OverlappingBoundaries.DynamicsAndRegimes", "OverlappingBoundaries.StoppingConflictDynamics",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="OverlappingBoundaries",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        argv=argv,
    )


if __name__ == "__main__":
    main()
