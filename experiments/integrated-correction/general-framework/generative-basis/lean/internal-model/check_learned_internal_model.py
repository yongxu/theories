#!/usr/bin/env python3
"""Check the periphery module on how a controller comes to carry the internal model: grown from an error-driven copy, learned from a finite record within a bound (supports --with-tampers).

`LearnedInternalModel` imports `RobustInternalModel` and Mathlib (linear maps over a field, polynomials, minimal polynomials and the shift on sequences), so it is compiled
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

TARGET = 'LearnedInternalModel'
RECEIPT = HERE / 'learned-internal-model-verification.json'
RETAINED = HERE / 'learned-internal-model-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Over a field, on vector spaces in discrete time, adding a component (M,N0) that carries the model of S to any linear controller (F,G) preserves carrying under the step (z,v) -> (M z,F v + H z) and the error input y -> (N0 y,G y), for every linear feed H from the added state to the original state. The companion of any monic b of positive degree with b(S) = 0 gives such a component. For a sequence o, p at the forward shift has residual at t equal to the sum of p_i o(t+i) for i from zero through natDegree p. A sequence killed by a monic a is zero if its first natDegree a samples vanish. If some monic a of degree at most d kills o, every polynomial b whose residual vanishes for t < d kills o everywhere. With natDegree b <= d, the weighted sum on a record of length 2*d equals that residual for t < d when the record is the prefix of o. Equal prefixes give equal residuals at those times. Under the signal bound a least-degree monic among bounded passing candidates exists. The first 2*d samples determine a monic generator of the signal annihilator ideal in the following sense. There exists a monic b of degree at most d that passes the d checks and divides exactly the polynomials killing the whole signal. The proof takes a least-degree bounded passing monic. For every monic b and window length N the scalar unit impulse at N + natDegree b has residual zero for t < N and one at N, so b does not kill it. For the orbit output o_w(t) = Gamma(S^t w), p at the shift gives the output from p(S)w. If p(S)w = 0, p kills the signal for every readout. If p(S) = 0, this holds for every readout and start. If only zero in the orbit span has identically zero future output, p kills the signal exactly when p(S)w = 0. Under the same observability premise, p kills the signal exactly when it kills S restricted to the orbit span, even when the span is proper. If the orbit also spans W, this is equivalent to p(S) = 0. For finite-dimensional W with finrank W <= d, the minimal polynomial of S is monic of degree at most d and kills the signal for every readout and start. On an observable spanning orbit with a monic signal annihilator of degree at most d, a monic b with 0 < natDegree b <= d passing all d checks on the first 2*d samples kills S. Its error-driven companion and every controller augmented by it as above carry the model. For any linear plant maps A,B,C and any linear output map K on the augmented controller, if the resulting closed-loop step is nonresonant with S, every pair of linear world couplings into the plant and the error admits a linear invariant course with zero error. If b is nonzero, kills a signal and has degree at most that of every monic killing that signal, then b divides p exactly when p kills the signal. Core Kernel I finite-window firewall bridge: delayed_impulse_refutes_closed_prefix_cert invokes Becoming.Kernel.Modal.agree_refutes_closed_cert to prove that without an external degree bound, no finite-window residual-closed certificate is both sound and complete for signal annihilation. Finding the bound from data, an executable identification algorithm, synthesis of a controller making a prescribed loop nonresonant, noise, stability and continuous time are outside the proof."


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
        tampers_file=HERE / 'learned_internal_model_tampers.json',
    )


if __name__ == "__main__":
    main()
