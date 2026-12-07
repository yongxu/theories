#!/usr/bin/env python3
"""Verify ProbabilisticLearning.PosteriorConcentration and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="ProbabilisticLearning.PosteriorConcentration",
        here=HERE,
        receipt_path=HERE / "posterior-concentration-verification.json",
        retained_dir=HERE / "posterior-concentration-checks",
        scope="Positive-prior rivals with separating observation laws lose posterior weight in probability at an affinity-power rate under independent draws.",
        caller_file=Path(__file__),
        layer="bridges-domain",
        package="BecomingBridges",
        tampers_file=HERE / "posterior_concentration_tampers.json",
        # supports --with-tampers
    )
