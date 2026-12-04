#!/usr/bin/env python3
"""Verify LayerJoins.ClassicalFamilies and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.ClassicalFamilies",
        here=HERE,
        receipt_path=HERE / "classical-families-verification.json",
        retained_dir=HERE / "classical-families-checks",
        scope="In the finite-dimensional quantum model, an effect has a joint table with every computational-basis projector exactly where its matrix is diagonal; a family holding those projectors is pairwise compatible exactly where every member is diagonal; every pair of effects is compatible exactly where the index type has at most one element. What is not proved here (Rule 2): compatibility forwarding shell only; empirical correspondence outside QuantumOperatorLayer.ClassicalFamilies.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
