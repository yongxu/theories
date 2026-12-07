#!/usr/bin/env python3
"""Check the periphery module on diagonal halting for Mathlib's partial recursive codes and the halting of a code universal under the length-first pairing (supports --with-tampers).

`KolmogorovHalting` imports `Mathlib.Computability.RE`, `KolmogorovPairing` and the core's `Becoming.HaltingGap`, so it is compiled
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

TARGET = 'KolmogorovHalting'
RECEIPT = HERE / 'kolmogorov-halting-verification.json'
RETAINED = HERE / 'kolmogorov-halting-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "For Mathlib's partial recursive codes in their Denumerable numbering, code e halts on x at some fuel exactly when its evaluation on x is defined. Each code's zero set is a code's halting set. Every code can be precomposed with x mapped to word'' x x, and for every U the code numbered succAfter U gives y+1 on x whenever U gives y on word'' x x. No code gives 0 or 1 on every x and gives 1 exactly when code x halts on x, also stated using membership in Code.eval. Definedness of c.eval (encode c) is not a computable predicate of c. For every U universal under word'', its diagonal precomposition halts exactly where code x halts on x, and no code has the complement as its halting set. No code decides halting of such a U, U has no output on word'' (succAfter U) (succAfter U), and no total numerical table chooses an output of U on every word'' e w. Some U is universal under this pairing and satisfies all three obstructions. The displayed word uses a code for diagonal pairing chosen by Code.exists_code. The file does not compare the computational power of the core family scheme with Mathlib codes in either direction or derive a reduction to or from Mathlib's fixed-input halting theorem."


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
        tampers_file=HERE / 'kolmogorov_halting_tampers.json',
    )


if __name__ == "__main__":
    main()
