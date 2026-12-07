#!/usr/bin/env python3
"""Check the periphery module on the unit square: Poincare-Miranda and a fixed point for every continuous self-map, through the core's grid law (supports --with-tampers).

`PlaneFixedPoint` imports the core's `Becoming.GridFixedPoint` and Mathlib's topology of the unit interval, so it is compiled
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

TARGET = 'PlaneFixedPoint'
RECEIPT = HERE / 'plane-fixed-point-verification.json'
RETAINED = HERE / 'plane-fixed-point-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Let u and v be continuous real functions on the real unit square, with u <= 0 on the left, u >= 0 on the right, v <= 0 on the bottom and v >= 0 on the top. For every epsilon > 0 there is a point where both absolute values are less than epsilon. The proof applies the finite grid law to their signs on a mesh where each reading changes by less than epsilon between any two corners of a cell. If both readings are never small together, one has magnitude at least epsilon at each corner and keeps its sign throughout the corners of that cell. This supplies near quadrant labels at neighbours and rules out a cell with all four quadrants. A common zero on the left edge, the grid law's other outcome, also contradicts the assumption. With the same continuity and four side signs, u and v have an exact common zero because max(abs(u), abs(v)) attains its minimum on the square. The continuous functions u = 1 and v(x,y) = y - 1/2 meet the right, bottom and top signs, violate the left sign and have no common zero. Every continuous self-map of the unit square has a fixed point. For real endpoints a <= b and c <= d, every continuous self-map of [a,b] x [c,d] has a fixed point, including when an interval is a singleton. If b < a or d < c, every self-map of that rectangle has no fixed point. The proof over the reals is classical and gives no algorithm for computing an exact point. Higher-dimensional fixed points and arbitrary compact convex domains are outside its scope."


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
