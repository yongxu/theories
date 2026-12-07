#!/usr/bin/env python3
"""Check the periphery module on Perron certificates: the rate of a nonnegative web read off a positive profile (supports --with-tampers).

`Representation.Perron` imports `Representation` (and through it the core's `Becoming.Frequency`),
`OperationalSpace.WillemsDissipative` and Mathlib's matrices, normed spaces and the standard simplex, so it is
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

TARGET = 'Representation.Perron'
RECEIPT = HERE / 'perron-verification.json'
RETAINED = HERE / 'perron-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "For a real square matrix with nonnegative entries acting on profiles with the sup norm, its rate (Representation.rate of the step) lies between lo and hi wherever a positive profile v has lo v <= M v <= hi v entrywise, and is at least the eigenvalue of every nonnegative nonzero eigenvector; the rate is the eigenvalue of every positive eigenvector, so such a web vanishes exactly where that eigenvalue is below one; the rate is below one exactly where some positive right profile, or some positive left weighting, strictly falls under the step, and a falling left weighting is a Willems storage whose sublevels certify viability kernels; the rate bounds the modulus of every complex eigenvalue, so with a positive eigenvector it is the spectral radius; the rate is monotone in the entries; a matrix with positive entries, and a nonnegative matrix some positive power of which has positive entries, has a positive eigenvector at a positive eigenvalue, unique up to scale among nonnegative nonzero eigenvectors, and its rate is that Perron root; checks at three 2 x 2 steps. Not proved: a nonnegative eigenvector at the rate in the reducible case, the rate as the largest eigenvalue modulus without a positive eigenvector, and the simplicity and strict dominance of the Perron root. That an actual population's growth is such a linear step is a correspondence, not checked."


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
        tampers_file=HERE / 'perron_tampers.json',
    )


if __name__ == "__main__":
    main()
