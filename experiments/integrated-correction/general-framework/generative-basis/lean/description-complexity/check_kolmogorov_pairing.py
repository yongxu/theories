#!/usr/bin/env python3
"""Check the periphery module on the length-first pairing: a universal member among Mathlib's partial recursive codes, and the limit of a sound certifier at its size plus logarithmic terms (supports --with-tampers).

`KolmogorovPairing` imports `KolmogorovCodes` and the core's `Becoming.DescriptionPairing`, so it is compiled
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

TARGET = 'KolmogorovPairing'
RECEIPT = HERE / 'kolmogorov-pairing-verification.json'
RETAINED = HERE / 'kolmogorov-pairing-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "For Mathlib's partial recursive codes numbered by Denumerable, size is the bit length of a natural number. The length-first pairing word'' is primitive recursive in its two arguments. Together with the core proof of joint injectivity, primitive recursiveness gives a code U such that U computes x on the paired input word'' e w exactly when code e computes x on w. For any U universal under this pairing, let K_U(x) be the least size of a description of x under U. Suppose every output x of code s on every input t satisfies t < K_U(x). Put H = size(s) + 2 * size(size(s)) + 1. Then s has no output on any n with size(n) + H <= n, in particular on every n >= H + size(H) + 1. These sufficient bounds leave open the least threshold. The file does not prove a bound for prefix-free complexity or for the theorems of an enumerated formal system."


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
        tampers_file=HERE / 'kolmogorov_pairing_tampers.json',
    )


if __name__ == "__main__":
    main()
