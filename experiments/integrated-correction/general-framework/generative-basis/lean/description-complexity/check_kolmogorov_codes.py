#!/usr/bin/env python3
"""Check the periphery module on Mathlib's partial recursive codes: a universal member under the core's pairings, and the limit of a sound certifier (supports --with-tampers).

`KolmogorovCodes` imports the core's `Becoming.DescriptionComplexity` and Mathlib's `Computability.PartrecCode`, so it is compiled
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

TARGET = 'KolmogorovCodes'
RECEIPT = HERE / 'kolmogorov-codes-verification.json'
RETAINED = HERE / 'kolmogorov-codes-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Mathlib's partial recursive codes, member e the code numbered e by Denumerable, run with fuel by evaln, as a family of Becoming.DescriptionComplexity: more fuel never changes an answer; member e computes x on w exactly when x is in the code's eval at w; every member computes a partial recursive function and every partial recursive function is computed by some member; for every pairing that is primitive recursive and one to one some member is universal, and the core's pairings word and word' are such (the core's size is primitive recursive), word' with overhead 2 * size e + 1; the least size K of a description of x under a universal member, a classical definition by Nat.find, is at most k + o e wherever member e describes x within k bits, so K under a universal member whose pairing has overhead o is at most K under another universal member U' plus o U'; at most 2^k distinct values are described within k bits by any member; a member s that on every input n outputs only values x with n < K x outputs nothing on any n >= 2 * o s + 1, under word from 2 * s + 3 and under word' from 4 * size s + 3. Not stated: prefix-free complexity, the halting probability, the incompleteness reading for a formal theory, and that K equals classical plain complexity up to an additive constant. The overhead is counted in the code's Denumerable number, one measure of a code's size and not a canonical one."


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
        tampers_file=HERE / 'kolmogorov_codes_tampers.json',
    )


if __name__ == "__main__":
    main()
