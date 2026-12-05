#!/usr/bin/env python3
"""Verify LayerJoins.QuantumCone and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.QuantumCone",
        here=HERE,
        receipt_path=HERE / "quantum-cone-verification.json",
        retained_dir=HERE / "quantum-cone-checks",
        scope="The quantum positive semidefinite cone is dual-closed and has bounded states. For a finite index type, a real-linear equivalence carries the quantum positive semidefinite cone and trace unit onto the cone and unit of a finite classical model exactly where the index type has at most one element.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
