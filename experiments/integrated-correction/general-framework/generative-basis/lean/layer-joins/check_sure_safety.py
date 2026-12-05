#!/usr/bin/env python3
"""Verify LayerJoins.SureSafety and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.SureSafety",
        here=HERE,
        receipt_path=HERE / "sure-safety-verification.json",
        retained_dir=HERE / "sure-safety-checks",
        scope="For a finite Markov kernel, a guard is surely kept (the law at every step puts zero mass outside it) from a point exactly when the point lies in the core’s viability kernel of the kernel’s support process, and from any initial law exactly when every point it charges does; a core certificate gives it by a call, and the verdict depends on the support alone.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
