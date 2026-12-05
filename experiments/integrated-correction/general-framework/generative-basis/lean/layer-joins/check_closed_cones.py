#!/usr/bin/env python3
"""Verify LayerJoins.ClosedCones and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.ClosedCones",
        here=HERE,
        receipt_path=HERE / "closed-cones-verification.json",
        retained_dir=HERE / "closed-cones-checks",
        scope="For a finite-dimensional base-norm space whose positive cone is its own double dual and whose states are bounded, every pair of effects has a joint table exactly where a linear equivalence carries its cone and unit onto a finite classical model’s; the finitely generated case; an open quadrant shows the double-dual premise is needed.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
