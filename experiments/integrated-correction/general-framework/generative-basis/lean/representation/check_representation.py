#!/usr/bin/env python3
"""Check the periphery module on what discrete steps and whole amounts represent (supports --with-tampers).

`Representation` imports the core's `Becoming.Frequency` and Mathlib's reals, integrals and limits, so it is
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

TARGET = 'Representation'
RECEIPT = HERE / 'representation-verification.json'
RETAINED = HERE / 'representation-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Real-valued time and real amounts against the Becoming core's discrete steps and whole amounts: a course whose levels change at the rate given less taken, its rates summable, balances over every stretch and so across every step of any reading at instants, coarser steps summing the finer, while a balanced course read at the whole instants can stand still at every step and change between them; no reading into the whole numbers keeps the order of an endless fall, real amounts fall so, and multiples of a unit are read in whole numbers; a halving level is new at every step without gain, while finitely many conditions new by at least a least separation exceed every bound; a held loop of any positive real strength carries D (1 + r) ^ count, the core's self-loop its case, and is bounded by a polynomial exactly where two to the count is, while a damped loop coupling at every step stays bounded exactly where its factor and strength add to at most one; for the step of a web of conditions in any normed ring, what it carries vanishes exactly where its rate, the least norm of a power to the inverse of the power, is below one and runs away where above one, one condition's rate being the absolute value of factor plus strength; a held web coupling at some steps carries (1 + S) ^ count and, where the rate of 1 + S is above one, is bounded by a polynomial exactly where two to the count is; a damped web coupling at some steps carries a ^ (t - count) (a + S) ^ count and vanishes where a ^ (1 - theta) B ^ theta < 1 (or sharply at spectral rate rho where a ^ (1 - theta) rho ^ theta < 1, closing the norm-vs-rate gap via norm_pow_le_const_mul_rate_add_eps and dampedWeb_vanishes_of_rate, paired with the non-normal transient amplification wall nonnormal_damped_transient_amplification_wall), and runs away where a ^ (1 - theta) rho ^ theta > 1, theta a share of steps that couple at least and rho the rate of a + S; at rate at most one growth is slower than every exponential, the step keeping every difference is bounded with rate one and the shear carries 1 + n with rate one; balance passes to the expectation over a noise while rest does not, a condition ending at a random step resting along every realization while its expected level falls at every step. That an actual becoming's rates, amounts and loops are of these forms is a correspondence, not checked."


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
        tampers_file=HERE / 'representation_tampers.json',
    )


if __name__ == "__main__":
    main()
