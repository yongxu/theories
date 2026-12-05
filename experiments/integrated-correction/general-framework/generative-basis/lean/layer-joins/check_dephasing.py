#!/usr/bin/env python3
"""Verify LayerJoins.Dephasing and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.Dephasing",
        here=HERE,
        receipt_path=HERE / "dephasing-verification.json",
        retained_dir=HERE / "dephasing-checks",
        scope="Complete basis dephasing has the diagonal distributions as its image and makes every pair of pulled-back effects compatible. Partial basis dephasing scales the trace distance of states with equal diagonals by the retained fraction.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
