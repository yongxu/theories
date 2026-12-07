#!/usr/bin/env python3
"""Check the periphery module on the blanket in a linear steady state (supports --with-tampers).

`LinearBlankets` imports the core's `Becoming.Blanket` and Mathlib's matrices, linear maps and
real numbers, so it is compiled with Lean 4.30.0-rc2 against the installed Mathlib
(`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`); the core's closure is compiled with the
same toolchain. Module resolution, declaration scanning and passed-receipt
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

TARGET = 'LinearBlankets'
RECEIPT = HERE / 'linear-blankets-verification.json'
RETAINED = HERE / 'linear-blankets-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On Becoming.LinearBlankets, over Mathlib's reals and matrices, for finitely many coordinates, stated algebraically: a linear drift -B x with noise D, steady covariance S and precision P; the correspondences (the Lyapunov equation as stationarity for B stable, a zero precision entry as conditional independence for a Gaussian, the steady current Q P x times the density, the discrete Lyapunov equation as the synchronous recursion's stationarity where its step matrix has spectral radius below 1, the stochastic time-unrolled blanket under independence of the agent's noise and conditions on the start) are stated, not proved. The Lyapunov equation is the Helmholtz form B = (D - Q) P with Q antisymmetric, its parts unique. Row i of Q P vanishes exactly where row i of Q does; with noise diagonal and positive and no solenoidal flow through i, the drift at i reads j exactly where their precision entry is nonzero; where the drift at i does not read j, their precision entry is nonzero exactly where (Q P) i j does not vanish. With diagonal positive noise and Q vanishing between a set of coordinates and the rest, no coordinate of the set reading j gives a zero precision between the set and j; in the principle's four parts, with internal and active coordinates autonomous (the 2023 paper's footnote 13), sparse coupling gives a zero precision between internal and external coordinates. Under term-by-term sparse coupling (the 2023 paper's eq. 9, with constant Q, noise and Hessian, positive noise and Hessian diagonals) an absent influence has no Hessian and no solenoidal entry, the reverse influence runs only through solenoidal flow to third states, and a state no other state reads reads no other state. Witnesses: a lag relay, sparse both ways as zero drift entries by cancellation, not term by term, with a nonzero precision entry between internal and external coordinates; a steady state circulating through the internal coordinate with the zero entry kept, also by cancellation; a zero entry with the internal drift reading the external coordinate; four coordinates, sparsely coupled term by term, circulating between internal and active coordinates with the zero entries kept. The internal mode reads no external state exactly at the zero block. On Becoming.Blanket: the Euler step of a drift with the principle's sparse coupling is a blanketed law part by part, so runs alike on the sensory coordinates from one internal and active state are alike on the internal and active ones; with additive noise as each coordinate's own input the same holds given one noise course at the internal and active coordinates. Without circulation (B = D P, D and P symmetric) the synchronous scheme's steady precision is P - (h/2) P D P; with D diagonal and positive and the four-part sparse coupling its internal-external entries are zero and its active-external entries are -h/2 times a sum through the sensory coordinates (-h/2 for the four-coordinate witness's precision with noise one). With circulation the four-coordinate witness's synchronous steady precision at h = 1/10 has internal-external entry -27800/984581, while the coupling form holds on its runs. A three-coordinate chain, sparsely coupled under no assignment to the four parts with its ends internal and external, has entry -h/2 between its ends."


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
        tampers_file=HERE / 'linear_blankets_tampers.json',
    )


if __name__ == "__main__":
    main()
