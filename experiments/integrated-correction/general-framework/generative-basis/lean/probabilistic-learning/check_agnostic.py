#!/usr/bin/env python3
"""Verify ProbabilisticLearning.Agnostic and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="ProbabilisticLearning.Agnostic",
        here=HERE,
        receipt_path=HERE / "agnostic-verification.json",
        retained_dir=HERE / "agnostic-checks",
        scope="Finite-class uniform deviation and excess risk of empirical minimizers for independent bounded losses, with a copied-draw counterexample.",
        caller_file=Path(__file__),
        layer="bridges-domain",
        package="BecomingBridges",
        tampers_file=HERE / "agnostic_tampers.json",
        # supports --with-tampers
    )
