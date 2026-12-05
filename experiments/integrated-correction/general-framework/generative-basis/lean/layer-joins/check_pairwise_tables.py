#!/usr/bin/env python3
"""Verify LayerJoins.PairwiseTables and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.PairwiseTables",
        here=HERE,
        receipt_path=HERE / "pairwise-tables-verification.json",
        retained_dir=HERE / "pairwise-tables-checks",
        scope="For finitely many points of a real vector space, all equal to one under one linear functional and each exposed, every pair of functionals with values between zero and one at the points has a table functional exactly where the points are linearly independent.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
