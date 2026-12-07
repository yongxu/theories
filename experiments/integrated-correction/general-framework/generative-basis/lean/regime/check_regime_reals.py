#!/usr/bin/env python3
"""Check the periphery module on the regime over the non-negative reals (supports --with-tampers).

`RegimeReals` imports the core's `Becoming.RegimeMargin` and Mathlib's reals and limits, so it is
compiled with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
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

TARGET = 'RegimeReals'
RECEIPT = HERE / 'regime-reals-verification.json'
RETAINED = HERE / 'regime-reals-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On the Becoming core's regime in any amounts (RegimeMargin.Drawn): the non-negative reals are amounts with a draw; where the adjustment rises with what is left and with the recent giving and the step keeps a band, every run from a state within the band converges, its level and recent giving each monotone from some step on by the core's shape of a run; where the adjustment is continuous the limit is a rest, the regime's point or a state within the draw with level and recent giving equal; limits keep the order of the states run from, so the states whose runs converge below the draw are down-closed and fewer as the recent giving rises; giving moving halfway from the recent giving to a draw of one keeps a band up to one, and the run from nothing converges and never rests. That a measured condition's amounts are real numbers and its giving such an adjustment are correspondences, not checked."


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
        layer='L2-continuous',
        package='BecomingMath',
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
