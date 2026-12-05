#!/usr/bin/env python3
"""Verify LayerJoins.FinitelyGeneratedCones and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.FinitelyGeneratedCones",
        here=HERE,
        receipt_path=HERE / "finitely-generated-cones-verification.json",
        retained_dir=HERE / "finitely-generated-cones-checks",
        scope="For a base-norm space whose positive cone is finitely generated and whose unit is positive on every nonzero positive element, every pair of effects has a joint table exactly where a linear equivalence carries its cone and unit onto a finite classical model’s; a quadrant whose unit vanishes on an axis shows the positivity premise is needed.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
