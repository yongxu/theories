#!/usr/bin/env python3
"""Check the periphery module on the fold step's two rests, where they meet, and the passage past them (supports --with-tampers).

`FoldBifurcation` imports `SlowingDown` and, through it, the core's `Becoming.RegimeMargin` and Mathlib's
reals, derivatives and limits, so it is compiled with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
`~/repos/生生不息`). Module resolution, declaration scanning and passed-receipt
matching are those of the core checker. Every other module in the closure must
match a passed receipt. The module's own declarations may depend on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), through Mathlib; the receipt reports
each declaration's axioms, and any other axiom (`sorryAx` among them) fails the run.
The core does not import this module. Lean steps are reused as in the core checker,
keyed also by the Mathlib revision, and run concurrently (`BECOMING_JOBS`);
`BECOMING_FRESH=1` runs every step. As in the core checker, the run folder keeps the
receipt, the drivers and logs of the steps that ran, and a copy of each file `main` does
not hold byte for byte."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'FoldBifurcation'
RECEIPT = HERE / 'fold-bifurcation-verification.json'
RETAINED = HERE / 'fold-bifurcation-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Over the reals, at the fold step x + h (m - x^2): its derivative at every point is 1 - 2 h x; for h != 0 the rests are exactly the x with x^2 = m, none for m < 0 and sqrt m and -sqrt m for m >= 0, meeting at m = 0; for h > 0 and m > 0 the rest sqrt m has multiplier 1 - 2 h sqrt m, of absolute value below one exactly when h sqrt m < 1, and -sqrt m has multiplier 1 + 2 h sqrt m; one step brings every x with 0 < h (x + sqrt m) < 2, other than sqrt m, strictly closer to sqrt m, and for h > 0 takes every x below sqrt m, other than -sqrt m, strictly farther from -sqrt m; for h sqrt m < 1 every run from within an explicit radius of sqrt m stays there, contracts geometrically and converges to sqrt m; for h > 0 and m < 0 each step on the window [-sqrt(-m), sqrt(-m)] falls by between h (-m) and 2 h (-m), so the run from sqrt(-m) is not below -sqrt(-m) at any n <= 1 / (h sqrt(-m)) and is below it at some n <= 2 / (h sqrt(-m)) + 1. No global basin of sqrt m is stated, and the fold's normal form is not shown to be generic among smooth families. That a measured condition follows such a step is a correspondence, not checked."


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='bridges-domain',
        package='BecomingBridges',
        tampers_file=HERE / 'fold_bifurcation_tampers.json',
    )


if __name__ == "__main__":
    main()
