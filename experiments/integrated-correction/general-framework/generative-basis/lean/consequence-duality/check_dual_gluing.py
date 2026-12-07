#!/usr/bin/env python3
"""Check the periphery module on dual gluing: completeness of the separable obstruction over fields and groups of prime exponent (supports --with-tampers).

`DualGluing` imports the core's `Becoming.Context` and Mathlib's dual spaces and `ZMod`, so it is compiled
with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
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

TARGET = 'DualGluing'
RECEIPT = HERE / 'dual-gluing-verification.json'
RETAINED = HERE / 'dual-gluing-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "For finitely many contexts and claims with values in a module, each context's contributions additive in the claims' values: a witness (contexts each read through an additive map, the readings of every claim's contributions totalling nothing while those of the required totals do not) excludes every context-free reading, over commutative monoids read into any commutative monoid; over a field, linear functionals into the field suffice, and where the contributions are coefficients times values the witnesses are weights (the Fredholm alternative); over modules over ZMod p with p prime, additive readings into ZMod p suffice, and at p = 2 into ZMod 2; over every abelian group, no context-free reading exists exactly where additive readings into some abelian group form a witness, a restatement through the cokernel of the reading-to-totals map. Not stated: one witness group fixed in advance for every abelian group (characters into Q/Z), and the bridge to the core's LinearSystem. That a body of claims read in contexts has such separable constraints is a correspondence, not checked."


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
