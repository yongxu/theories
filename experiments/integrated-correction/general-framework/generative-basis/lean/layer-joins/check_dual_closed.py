#!/usr/bin/env python3
"""Verify LayerJoins.DualClosed and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.DualClosed",
        here=HERE,
        receipt_path=HERE / "dual-closed-verification.json",
        retained_dir=HERE / "dual-closed-checks",
        scope="For a finite-dimensional base-norm space with bounded states, some nonzero positive functional is an atom of the cone of positive functionals; with a dual-closed cone as well, every functional attains its maximum on the states.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
