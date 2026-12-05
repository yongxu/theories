#!/usr/bin/env python3
"""Verify LayerJoins.SharpCompatibility and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.SharpCompatibility",
        here=HERE,
        receipt_path=HERE / "sharp-compatibility-verification.json",
        retained_dir=HERE / "sharp-compatibility-checks",
        scope="On the finite-dimensional quantum base-norm space, a Hermitian idempotent effect and any effect have a joint table exactly where their matrices commute.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
