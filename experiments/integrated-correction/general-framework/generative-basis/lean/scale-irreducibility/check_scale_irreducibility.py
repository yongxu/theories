#!/usr/bin/env python3
"""ScaleIrreducibility wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks 0-axiom Core/LearnedInterface and L2/L3 ContinuousMargin/OperatorBoundary under
standard Mathlib axioms. Outside the formalism: empirical data distribution fit and physical limits.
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
    "ScaleIrreducibility (L1-L3 hierarchy): ScaleIrreducibility.Core & LearnedInterface "
    "(0-axiom Init + Becoming.* + Becoming.SharedEncounter L1: minimal carrier cardinality, "
    "exposure conservation, hierarchy rate budget), ContinuousMargin (L2 real-valued margin & "
    "Dobrushin step), OperatorBoundary (L3 Bell/subalgebra scaling boundary), and import-only root "
    "ScaleIrreducibility. Outside the proof: empirical correspondence and finite-sample walls beyond these premises."
)

SUBMODULES = [
    "ScaleIrreducibility.CoreTheory",
    "ScaleIrreducibility.CoreCatalytic",
    "ScaleIrreducibility.CoreWitnesses",
    "ScaleIrreducibility.Core",
    "ScaleIrreducibility.ContinuousMargin",
    "ScaleIrreducibility.OperatorBoundary",
    "ScaleIrreducibility.LearnedInterface",
]

ZERO_AXIOM_MODULES = frozenset({
    "ScaleIrreducibility.CoreTheory",
    "ScaleIrreducibility.CoreCatalytic",
    "ScaleIrreducibility.CoreWitnesses",
    "ScaleIrreducibility.Core",
    "ScaleIrreducibility.LearnedInterface",
})

BARREL_MODULES = frozenset({"ScaleIrreducibility.Core"})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib", "Std", "OperationalSpace", "ObservationalFidelity", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel",
        "ScaleIrreducibility.ContinuousMargin", "ScaleIrreducibility.OperatorBoundary",
    ),
}

EXTRA_ROOTS = ((HERE.parents[4] / "shared-encounter" / "lean").resolve(),)


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="ScaleIrreducibility",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        barrel_modules=BARREL_MODULES,
        allow_unreceipted_deps=True,
        extra_roots=EXTRA_ROOTS,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        argv=argv,
    )


if __name__ == "__main__":
    main()
