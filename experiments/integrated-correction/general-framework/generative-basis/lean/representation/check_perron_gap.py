#!/usr/bin/env python3
"""Check the periphery module on the gap below the Perron root: one spread contraction gives settling, dominance and simplicity for positive matrices, and dominance for primitive ones (supports --with-tampers).

`Representation.PerronGap` imports `Representation.Perron` (and through it `Representation`, the core's `Becoming.Frequency`
and `OperationalSpace.WillemsDissipative`), `ObservationalFidelity` and Mathlib's matrices over the reals and complex numbers, so it is compiled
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

TARGET = 'Representation.PerronGap'
RECEIPT = HERE / 'perron-gap-verification.json'
RETAINED = HERE / 'perron-gap-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "For a real square matrix M on a finite index type of n kinds, with a positive eigenvector v at an eigenvalue rho > 0 and a lower bound delta on every entry of the divided matrix M i j * v j / (rho * v i), whose rows sum to one: the spread of any real reading, and of any complex reading, shrinks by the factor 1 - n delta at each step of the divided matrix; for delta >= 0, the ratios (M^t x) i / (rho^t v i) lie within (1 - n delta)^t times the spread of x / v of one common value, to which they converge where delta > 0, and which is (w . x)/(w . v) for a positive left eigenvector w; every complex eigenvalue with a nonzero eigenvector is rho with the eigenvector a multiple of v, or has modulus at most (1 - n delta) rho; with v and rho positive, some delta > 0 bounds the divided matrix exactly when every entry of M is positive. For a matrix with positive entries: such rho, v, a positive left eigenvector and delta > 0 exist, every complex eigenvector at rho is a multiple of v, M u - rho u = v has no real and no complex solution, and every complex u with (M - rho)^k u = 0 for some k is a multiple of v. Where M v = rho v with v and rho positive and M^k has positive entries, every complex eigenvalue other than rho has modulus strictly below rho, with |lambda|^k <= (1 - n delta) rho^k for the least entry delta of the divided matrix of M^k; for nonnegative M with k > 0, rho is the rate of the step. Walls: the 2 x 2 identity (an eigenvector at 1 off the line, ratios with no common limit, no delta > 0) and the 2 x 2 swap (the eigenvalue -1 of modulus 1, no positive power). Total variation is one minus the overlap, where the divided matrix is nonnegative, any two of its rows are within 1 - n delta in total variation, and pushing two distributions forward along it contracts their distance by 1 - n delta. Not proved: the irreducible but imprimitive case, the exact modulus of the second eigenvalue, and simplicity as a root of the characteristic polynomial. That an actual population breeds by such a linear step is a correspondence, not checked."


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
        tampers_file=HERE / 'perron_gap_tampers.json',
    )


if __name__ == "__main__":
    main()
