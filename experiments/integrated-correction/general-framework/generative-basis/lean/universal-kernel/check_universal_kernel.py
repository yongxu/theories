#!/usr/bin/env python3
"""Check the `UniversalKernel` L3-operator compatibility & separation package via `module_checker.run_package_check` (supports --with-tampers)."""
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
    "UniversalKernel (L3-operator compatibility & separation package): "
    "substrate-independent AdmissibleMap, Distinguishability, ContractiveTube, "
    "UniversalLaws, four separated Tier +1 classicality predicates (ClassicalitySeparations), "
    "and L1/L2/L3 instances (Instances) backed by OperationalSpace, ObservationalChannels, and QuantumOperatorLayer."
)

SUBMODULES = [
    "UniversalKernel.Base",
    "UniversalKernel.UniversalLaws",
    "UniversalKernel.ClassicalitySeparations",
    "UniversalKernel.Instances",
]


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="UniversalKernel",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="L3-operator",
        package="BecomingOperator",
        expect_empty_root_barrel=True,
        argv=argv,
    )


if __name__ == "__main__":
    main()
