#!/usr/bin/env python3
"""Verify LayerJoins.PauliCompatibility and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.PauliCompatibility",
        here=HERE,
        receipt_path=HERE / "pauli-compatibility-verification.json",
        retained_dir=HERE / "pauli-compatibility-checks",
        scope="For qubit X and Z effects with equal visibility η in [0,1], a joint table exists exactly when 2η² ≤ 1.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
