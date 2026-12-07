#!/usr/bin/env python3
"""Check the periphery module on the physical premises of the spine's balance and least loss (supports --with-tampers).

`EntropyProduction` imports the core and Mathlib's reals, integrals and measures, so it is compiled with
Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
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

TARGET = 'EntropyProduction'
RECEIPT = HERE / 'entropy-production-verification.json'
RETAINED = HERE / 'entropy-production-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On the Becoming core's flows: a quantity carried only by the exchanges taking part balances the levels it is read on exactly where no condition produces it, and conservation of the total alone does not give balance; read in available work relative to an environment at T0 > 0, thermodynamics' first law and the entropy balance at each store give Flow.Balances exactly where no store generates entropy, and at each exchange give the exergy balance with T0 times the generated entropy destroyed, so balance, Flow.Gainless and Flow.Dissipative come from one reading (premises jointly met in Burning). An exergy balance with the second law (no exchange destroys negative exergy) gives Flow.Gainless; with strict irreversibility of every taking exchange, or a floor of destroyed exergy at least the unit, it gives Flow.Dissipative; a floor counts r units at an r-fold finer unit; destroying at least a (q+1)th of what is taken gives Flow.DissipativeBy q. Over runs drawn from a measure, pathwise balance with dissipation in expectation bounds the expected takers and the summed probabilities of taking by the expected stock, and taking does not recur almost surely; Fluctuation gains on one run while dissipated on in expectation; the integral fluctuation theorem gives a non-negative expected entropy production and an exponential bound on gains. That a physical system's amounts are available work, that its stores and exchanges meet these premises, and any floor of destroyed exergy are correspondences, not checked."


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
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
