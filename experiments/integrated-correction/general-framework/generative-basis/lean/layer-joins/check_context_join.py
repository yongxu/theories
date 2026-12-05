#!/usr/bin/env python3
"""Verify LayerJoins.ContextJoin and retain its declaration audit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import module_checker as mc


if __name__ == "__main__":
    mc.run_module_check(
        target="LayerJoins.ContextJoin",
        here=HERE,
        receipt_path=HERE / "context-join-verification.json",
        retained_dir=HERE / "context-join-checks",
        scope="For the core’s Mermin–Peres observables cast to complex matrices: each line’s joint spectral projectors are an orthogonal projection family whose Born distribution puts mass one on the core’s support of the line in every density state; two cells’ projector effects have a joint table exactly where a core line holds both; no distribution over deterministic context-free readouts on a finite type of points reproduces all six lines’ outcome distributions.",
        caller_file=Path(__file__),
        layer="L3-operator",
        package="BecomingOperator",
        allow_empty_target=True,
    )
