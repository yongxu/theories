#!/usr/bin/env python3
"""Check the periphery module on the linear internal model: a controller that generates the needed input carries the exosystem's observed modes (supports --with-tampers).

`LinearInternalModel` imports only Mathlib (linear maps over a field, polynomials, minimal polynomials and eigenvalues), so it is compiled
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

TARGET = 'LinearInternalModel'
RECEIPT = HERE / 'linear-internal-model-verification.json'
RETAINED = HERE / 'linear-internal-model-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Over a field let F and S be linear steps, K and Gamma linear output maps, and z and w the respective starts. Generation means K(F^t z) = Gamma(S^t w) at every natural time t including zero. Under generation the outputs agree for every polynomial in the step maps, and p(F)z = 0 implies Gamma(p(S) S^t w) = 0 for all t. Let M be the span of the S^t w. It consists of the p(S)w and is invariant under S. If the only u in M with Gamma(S^t u) = 0 for all t is zero, then under generation each p with p(F)z = 0 kills w under S and is divisible by the minimal polynomial of S restricted to M. Under the same generation and observability premises, the minimal polynomial of a finite-dimensional controller kills w under S and is divisible by that restricted minimal polynomial. The shift on output sequences started at t -> Gamma(S^t w) and read at index j generates the exosystem signal with readout Gamma composed with S^j. Observability on M fails exactly when some polynomial p kills the initial sequence under this shift and leaves p(S)w nonzero. Under generation, if S w = mu * w and Gamma w != 0, every polynomial killing z under F has root mu, and for a finite-dimensional controller mu is an eigenvalue of F. For the update c(t+1) = F(c(t)) + G(e(t)) with linear G and zero error at all times, c(t) = F^t c(0). With v(t) = S^t w, linear plant and error maps, x(t+1) = A(x(t)) + B(K(c(t))) + E(v(t)), e(t) = C(x(t)) + D(v(t)), x(t) = P(v(t)) for a linear P, B injective, and P(S v) = A(P v) + B(Gamma v) + E(v) at each v = v(t), this zero-error controller generates the signal. Witnesses exhibit failed state transfer on a hidden second coordinate, an unobserved scalar mode absent from both the roots of a start annihilator and the controller eigenvalues, and failure of generation under all the other closed-loop premises when B = 0. If Gamma = 0 or w = 0, generation holds exactly when the controller output vanishes at every step. For either silent signal every controller works from zero, while the scalar identity step and readout started at one fail for S = 1 with (Gamma,w) = (0,1) or (1,0). For the real quarter-turn read at its first coordinate, the first two samples detect any state. No one-dimensional real linear controller generates that signal from a nonzero exosystem start, and the rotation on the real plane with that readout generates it from every start. For any linear step T and start v, the span of the T^t v is finite-dimensional exactly when some nonzero polynomial p has p(T)v = 0, and then its dimension is at most the degree of p; the minimal polynomial of T restricted to that span is zero exactly when the span is not finite-dimensional, and otherwise its degree is the span's dimension. The shift restricted to the span of the shifts of the output sequence, read at index zero and started at that sequence, generates the signal for any S, Gamma and w. When observability on M fails, that span is finite-dimensional, some polynomial p kills the restricted shift's start while p(S)w is nonzero, the degree of any such p bounds the span's dimension, and the restricted shift's minimal polynomial does not kill w under S. A linear equivalence e of controller spaces carries (F, K, z) to (e F e^-1, K e^-1, e z), which generates exactly when (F, K, z) does, and p(e F e^-1)(e z) = e(p(F)z). Hence observability on M holds exactly when p(F)z = 0 implies p(S)w = 0 for every generating controller on a space in the universe of the output space, exactly when the same holds for every finite-dimensional such controller, exactly when it holds for every generating controller on coordinates Fin n -> k for every n, k the field, and exactly when the minimal polynomial of every finite-dimensional generating controller kills w under S, for controllers on finite-dimensional spaces in that universe and likewise for controllers on coordinates. The three general-space equivalences hold as well for controllers on spaces in every universe in which the field is small, and so in every universe at least the field's. Over a field that is not small in a universe, every vector space in that universe is a single point, no controller there generates the signal of the unobservable two-coordinate exosystem, and the three transfer tests hold on it; for that exosystem the first equivalence holds in a universe exactly when the field is small there, and a field not small in a universe exists one universe up. For a nontrivial output space the space of all output sequences is not finite-dimensional. Core Kernel I bridge: ObservableOnOrbit S Gamma w is equivalent to Becoming.Kernel.Modal.Closed (outputAgreeOnSpan S Gamma w) (· = 0) and to existence of an exact closed zero-state certificate via factorizing_cert_iff_closed, while non-observability refutes every output-agreement-closed sound-and-complete certificate via agree_refutes_closed_cert. Existence of tracking or regulation, stability, regulation under plant perturbations, and internal-model multiplicity per output channel are outside the proof."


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
        tampers_file=HERE / 'linear_internal_model_tampers.json',
    )


if __name__ == "__main__":
    main()
