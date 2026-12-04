#!/usr/bin/env python3
"""Verify LayerJoins.DiagonalImage and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.DiagonalImage",
        here=HERE,
        receipt_path=HERE / "diagonal-image-verification.json",
        retained_dir=HERE / "diagonal-image-checks",
        scope="A density state is the diagonal embedding of a finite distribution exactly where its off-diagonal entries vanish, equivalently where it commutes with every diagonal projector of the computational basis.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
