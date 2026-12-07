#!/usr/bin/env python3
"""Verify ProbabilisticLearning.Hedge and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="ProbabilisticLearning.Hedge",
        here=HERE,
        receipt_path=HERE / "hedge-verification.json",
        retained_dir=HERE / "hedge-checks",
        scope="Full-information exponential weights bound mixed and expected private-draw regret against each expert, including on a deterministic predictor’s diagonal.",
        caller_file=Path(__file__),
        layer="bridges-domain",
        package="BecomingBridges",
        tampers_file=HERE / "hedge_tampers.json",
        # supports --with-tampers
    )
