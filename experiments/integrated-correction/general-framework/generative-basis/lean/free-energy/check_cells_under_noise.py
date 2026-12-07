#!/usr/bin/env python3
"""Check the periphery module on identical cells under noise (supports --with-tampers).

`CellsUnderNoise` imports the core's `Becoming.FreeEnergyGuarantees` and Mathlib's finite sums,
permutations and real exponential, so it is compiled with Lean 4.30.0-rc2 against the installed
Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`); the core's closure is compiled
with the same toolchain. Module resolution, declaration scanning and passed-receipt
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

TARGET = 'CellsUnderNoise'
RECEIPT = HERE / 'cells-under-noise-verification.json'
RETAINED = HERE / 'cells-under-noise-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On CellsUnderNoise, over Mathlib's reals, for finitely many cells with finitely many states each: weights on configurations moved in discrete steps by kernels, one for each step; a law is weights nonnegative of total one. A kernel commuting with a rearrangement of the cells keeps weights that rearrangement leaves unchanged unchanged, so under kernels commuting with every rearrangement an exchangeable start gives exchangeable weights at every step; then every cell has the weights of every other, and where they are a law each assignment of distinct states has weight at most one over the number of orderings of the cells. The law of one configuration is exchangeable only with all its cells alike; a unique stationary law of a kernel commuting with every rearrangement is exchangeable; Gibbs weights of a free energy no rearrangement changes are exchangeable, no kernel shown to keep them. On Becoming.FreeEnergyGuarantees: exchanging neighbouring cells is rearranging by a transposition, and these generate every rearrangement; the core's descent read cell by cell has the core's run as its run, so with no noise the law weighs one exactly the configuration the run reaches, and read cell by cell two cells alike at the start stay alike whatever the field; with an exchangeable field the descent commutes with every rearrangement and its run from a rearranged start is the rearranged run. With noise of one law at every cell, each cell going independently from its own state and the field it senses, exchangeable weights stay exchangeable, and where noise and start are laws each assignment of distinct states to the m cells has weight at most 1/m!; from all cells in one state some configuration of all cells alike has positive weight at every step. Witnesses on two cells: independent noise parts alike cells with positive weight; a kernel commuting with the exchange parts them with certainty, the fair mixture of two rules assigning the places by the cells' numbers and no noise of one law at every cell; a field reading the first cell, not exchangeable, assigns the places from an exchangeable start."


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
        tampers_file=HERE / 'cells_under_noise_tampers.json',
    )


if __name__ == "__main__":
    main()
