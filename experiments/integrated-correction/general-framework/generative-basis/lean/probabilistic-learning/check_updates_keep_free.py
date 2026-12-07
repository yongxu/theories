#!/usr/bin/env python3
"""Verify ProbabilisticLearning.UpdatesKeepFree and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="ProbabilisticLearning.UpdatesKeepFree",
        here=HERE,
        receipt_path=HERE / "updates-keep-free-verification.json",
        retained_dir=HERE / "updates-keep-free-checks",
        scope="Feature-span updates preserve orthogonal scores. Shared prediction-based updates retain the initial query gap, with a sharp residual-norm bound.",
        caller_file=Path(__file__),
        layer="bridges-domain",
        package="BecomingBridges",
        tampers_file=HERE / "updates_keep_free_tampers.json",
        # supports --with-tampers
    )
