#!/usr/bin/env python3
"""Compatibility shell checker for `PassThrough` (`L1-L3-constructive`)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

SCOPE = (
    "Acyclic L1-L3-constructive compatibility shell forwarding PassThrough.{OperationalDichotomy, "
    "WaldChernoffBridge, ContinualWeightFlow} to RealDynamics.OperationalDichotomy, "
    "ConstructiveSynthesis.PassThroughWaldBridge, and ConstructiveSynthesis.ContinualWeightFlowBridge. "
    "What is not proved here (Rule 2): empirical correspondence or non-convex dynamics outside those forwarded modules."
)


def main() -> None:
    mc.run_module_check(
        target="PassThrough",
        here=HERE,
        receipt_path=HERE / "pass-through-verification.json",
        retained_dir=HERE / "pass-through-checks",
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        allow_unreceipted_deps=True,
        allow_empty_target=True,
    )


if __name__ == "__main__":
    main()
