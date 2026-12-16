#!/usr/bin/env python3
"""OperationalSpace wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks Core Kernel II (12 modules: matrix-free BaseNormSpace, DPI, Classicality,
DonskerVaradhan, Willems, no-broadcasting, L2/L3 sister models). Not proved: empirical systems outside this frame.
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
    "OperationalSpace (Core Kernel II, L0-operational): matrix-free BaseNormSpace (cone, trace, baseSeminorm), "
    "SimplexBase, ContractiveTube, nonSeparatedCounterexample, universal PositiveUnitMap.baseSeminorm_dpi / "
    "baseDist_dpi, matrix-free Tier +1 classicality (Helstrom, non-disturbance, CHSH, Broadcasts, "
    "BinaryEffectCompatible), Willems RelDissipative cyclic networks & small-gain escape countermodel, "
    "DPIAsDissipation, InfiniteDim positive contractive DPI, ContinuousDissipative Gronwall bounds, and "
    "GPT Cones geometry. Outside the formalism: empirical correspondence, domain quantum models, and L2 dynamics."
)

SUBMODULES = [
    "OperationalSpace.RealScale",
    "OperationalSpace.Base",
    "OperationalSpace.SimplexBase",
    "OperationalSpace.Classicality",
    "OperationalSpace.WillemsDissipative",
    "OperationalSpace.DPIAsDissipation",
    "OperationalSpace.InfiniteDim",
    "OperationalSpace.ContinuousDissipative",
    "OperationalSpace.Cones.PairwiseTables",
    "OperationalSpace.Cones.GeneratedCones",
    "OperationalSpace.Cones.FiniteSeparation",
    "OperationalSpace.Cones.FinitelyGeneratedCones",
    "OperationalSpace.Cones.DualClosed",
    "OperationalSpace.Cones.ClosedCones",
    "OperationalSpace.Cones.DiscCone",
]

ISOLATION_RULES = {
    "package_forbidden_prefixes": (
        "QuantumOperatorLayer",
        "UniversalKernel",
        "ProbabilityCore",
        "ObservationalChannels",
        "RealDynamics",
        "ResourceSpectrum",
        "FreeEnergy",
        "FreeEnergyReals",
        "ExpectedFreeEnergyReals",
        "GenerativeViability",
        "ConstructiveSynthesis",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="OperationalSpace",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        isolation_rules=ISOLATION_RULES,
        layer="L0-universal",
        package="BecomingUniversal",
        argv=argv,
    )


if __name__ == "__main__":
    main()
