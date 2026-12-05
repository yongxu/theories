#!/usr/bin/env python3
"""QuantumOperatorLayer wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks finite-dim Type I operator algebras and CPTP channels across all 7 submodules
under standard Mathlib axioms. Outside this scope: infinite-dimensional operator algebras & experiments.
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
    "On QuantumOperatorLayer (QuantumOperatorBase, PartialTrace, IncompatibleObservables, SubalgebraBoundary, "
    "BellBlindness, PetzRecovery, QuantumCommutativeBridge, EvaluativeFirewallBridge, PureMarginalFactorization, "
    "CommutingBroadcast, QuantumL3, QuantumCone, and root QuantumOperatorLayer): finite-dimensional non-commutative "
    "Type I operator algebras, CPTP traceDist DPI, Pauli non-existence & Luders non-disturbance, Type I "
    "commutant/center subalgebra widening, Bell CHSH > 2 separation, Barnum-Knill Petz recovery & chi2 DPI, "
    "commutative Bayes/TV bridge, mixed-state no-broadcasting, and Firewall 2 (standard axioms). Outside the "
    "formalism: infinite-dim & lab correspondence."
)

SUBMODULES = [
    "QuantumOperatorLayer.QuantumOperatorBase",
    "QuantumOperatorLayer.PartialTrace",
    "QuantumOperatorLayer.IncompatibleObservables",
    "QuantumOperatorLayer.SubalgebraBoundary",
    "QuantumOperatorLayer.BellBlindness",
    "QuantumOperatorLayer.PetzRecovery",
    "QuantumOperatorLayer.QuantumCommutativeBridge",
    "QuantumOperatorLayer.EvaluativeFirewallBridge",
    "QuantumOperatorLayer.PureMarginalFactorization",
    "QuantumOperatorLayer.CommutingBroadcast",
    "QuantumOperatorLayer.QuantumL3",
    "QuantumOperatorLayer.QuantumCone",
    "QuantumOperatorLayer.DiagonalImage",
    "QuantumOperatorLayer.SharpCompatibility",
    "QuantumOperatorLayer.PauliCompatibility",
    "QuantumOperatorLayer.ClassicalFamilies",
    "QuantumOperatorLayer.Dephasing",
    "QuantumOperatorLayer.ContextJoin",
    "QuantumOperatorLayer.GlobalTables",
]

ALLOWED_MATRIX_MATHLIB = frozenset({
    "Mathlib.LinearAlgebra.Matrix.PosDef",
    "Mathlib.Analysis.Matrix.PosDef",
    "Mathlib.Analysis.Matrix.Spectrum",
})

ISOLATION_RULES = {
    "forbidden_mathlib_prefixes": tuple(
        p for p in mc.FORBIDDEN_UNBUILT_MATHLIB if p not in ALLOWED_MATRIX_MATHLIB
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="QuantumOperatorLayer",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        isolation_rules=ISOLATION_RULES,
        layer="L3-operator",
        package="BecomingQuantum",
        argv=argv,
    )


if __name__ == "__main__":
    main()
