#!/usr/bin/env python3
"""Verify LayerJoins.DiscCone and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.DiscCone",
        here=HERE,
        receipt_path=HERE / "disc-cone-verification.json",
        retained_dir=HERE / "disc-cone-checks",
        scope="The cone over a disc in three dimensions, with unit the third coordinate, is dual-closed with bounded states and is not finitely generated; two of its effects have no joint table, and no linear equivalence carries its cone and unit onto a finite classical model’s.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
