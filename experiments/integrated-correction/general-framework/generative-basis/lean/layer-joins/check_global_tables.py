#!/usr/bin/env python3
"""Verify LayerJoins.GlobalTables and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.GlobalTables",
        here=HERE,
        receipt_path=HERE / "global-tables-verification.json",
        retained_dir=HERE / "global-tables-checks",
        scope="Sharp single-claim marginals on a finite classical model give a global table for the averaged context tables. Specker’s triangle separates support from probability. A separate result gives explicit weights for three cyclic ranking rates whose sum lies in [1, 2], with each rate in [0, 1].",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
