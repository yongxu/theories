#!/usr/bin/env python3
"""QuantumMultiBody wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks Row SB1 L3 operator extensions (HeisenbergWeyl, MultiQubitPauli, OperationalBridge,
HilbertTensor) under standard Mathlib axioms. Outside the formalism: infinite-dimensional QFT.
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
    "QuantumMultiBody (Row SB1, L3-operator extension under BecomingQuantum): "
    "HeisenbergWeyl (ZMod p shift/clock unitaries, Schur trivial commutant, M_p(C) span), "
    "MultiQubitPauli (recursive n-qubit Pauli basis & locality), OperationalBridge "
    "(QuantumL3, SubalgebraBoundary, Becoming.Kernel.Modal.ParamIndep), HilbertTensor "
    "(Mac Lane monoidal coherence, Kronecker functoriality, tensor baseDist), and import-only root "
    "QuantumMultiBody (standard axioms). Outside the formalism: infinite-dim & empirical systems."
)

SUBMODULES = [
    "QuantumMultiBody.HeisenbergWeyl",
    "QuantumMultiBody.MultiQubitPauli",
    "QuantumMultiBody.OperationalBridge",
    "QuantumMultiBody.HilbertTensor",
]


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="QuantumMultiBody",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        layer="L3-operator",
        package="BecomingQuantum",
        argv=argv,
    )


if __name__ == "__main__":
    main()
