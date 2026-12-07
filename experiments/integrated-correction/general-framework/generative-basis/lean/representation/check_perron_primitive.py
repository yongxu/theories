#!/usr/bin/env python3
"""Check the periphery module on a primitive web: settling of the whole sequence and the one line of generalized eigenvectors, through the positive power (supports --with-tampers).

`Representation.PerronPrimitive` imports `Representation.PerronGap` (and through it `Representation.Perron` and `ObservationalFidelity`) and Mathlib's geometric sums, so it is compiled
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

TARGET = 'Representation.PerronPrimitive'
RECEIPT = HERE / 'perron-primitive-verification.json'
RETAINED = HERE / 'perron-primitive-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "For a finite nonnegative real square matrix P with row sums one, lo <= f <= hi implies lo <= (P f)_i <= hi and (P f)_i - (P f)_j <= hi - lo for all i,j. For the power results take a finite nonempty index type of n kinds with decidable equality. If M is a nonnegative real matrix and M^k has strictly positive entries for a natural k > 0, there are positive right and left eigenvectors at a common rho > 0. For any given v > 0 with M v = rho v under these same matrix assumptions, there is a positive left eigenvector at that rho. For any positive v,w with M v = rho v and M^T w = rho w under those assumptions, let delta be the attained positive minimum of (M^k)_ij v_j / (rho^k v_i). For every real x with lo <= x/v <= hi, each (M^t x)_i / (rho^t v_i) converges to (w . x)/(w . v), with absolute error <= (1 - n delta)^floor(t/k) (hi - lo) at every natural t. For any real M with M^k entrywise positive for some natural k and M v = rho v for v > 0, every complex vector killed by (M - rho I)^m for some natural m is a complex multiple of v. Three 2 x 2 matrices lack an entrywise positive power. The swap fixes the ones on both sides, but the first ratio from (1,-1) equals (-1)^t and has no real limit. The identity fixes every complex vector, including (1,0) outside the line of the ones at index one. The matrix with rows (2,0) and (1,1) doubles the ones, but every left eigenvector at two has second coordinate zero. The exact decay rate, the exact second eigenvalue modulus, simplicity as a characteristic-polynomial root, and the general cyclic structure of irreducible imprimitive matrices remain open here."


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
        tampers_file=HERE / 'perron_primitive_tampers.json',
    )


if __name__ == "__main__":
    main()
