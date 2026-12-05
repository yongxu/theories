#!/usr/bin/env python3
"""Verify LayerJoins.FiniteSeparation and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.FiniteSeparation",
        here=HERE,
        receipt_path=HERE / "finite-separation-verification.json",
        retained_dir=HERE / "finite-separation-checks",
        scope="For finitely many points of a real vector space, a target is a nonnegative combination of the points or some functional nonnegative at the points is negative at it; with a functional equal to one at the points, each point is exposed exactly where none is a nonnegative combination of the others; every finite family has an irredundant subfamily with the same cone.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
