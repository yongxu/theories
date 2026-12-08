#!/usr/bin/env python3
"""Check the consolidated `LinearInternalModel` package (`LinearInternalModel` + `RobustInternalModel` + `LearnedInternalModel`) via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "LinearInternalModel"
SUBMODULES = [
    "LinearInternalModel",
    "RobustInternalModel",
    "LearnedInternalModel",
]
RECEIPT = HERE / "linear-internal-model-verification.json"
RETAINED = HERE / "linear-internal-model-checks"

SCOPE = (
    "LinearInternalModel: Over a field let F and S be linear steps, K and Gamma linear output maps, and z and w the "
    "respective starts. Generation means K(F^t z) = Gamma(S^t w) at every natural time t including zero. Under "
    "generation the outputs agree for every polynomial in the step maps, and p(F)z = 0 implies Gamma(p(S) S^t w) = 0 "
    "for all t. Let M be the span of the S^t w. It consists of the p(S)w and is invariant under S. If the only u in M "
    "with Gamma(S^t u) = 0 for all t is zero, then under generation each p with p(F)z = 0 kills w under S and is "
    "divisible by the minimal polynomial of S restricted to M. Under the same generation and observability premises, the "
    "minimal polynomial of a finite-dimensional controller kills w under S and is divisible by that restricted minimal "
    "polynomial. The shift on output sequences started at t -> Gamma(S^t w) and read at index j generates the "
    "exosystem signal with readout Gamma composed with S^j. Observability on M fails exactly when some polynomial p "
    "kills the initial sequence under this shift and leaves p(S)w nonzero. Under generation, if S w = mu * w and "
    "Gamma w != 0, every polynomial killing z under F has root mu, and for a finite-dimensional controller mu is an "
    "eigenvalue of F. For the update c(t+1) = F(c(t)) + G(e(t)) with linear G and zero error at all times, "
    "c(t) = F^t c(0). With v(t) = S^t w, linear plant and error maps, x(t+1) = A(x(t)) + B(K(c(t))) + E(v(t)), "
    "e(t) = C(x(t)) + D(v(t)), x(t) = P(v(t)) for a linear P, B injective, and P(S v) = A(P v) + B(Gamma v) + E(v) at "
    "each v = v(t), this zero-error controller generates the signal. Witnesses exhibit failed state transfer on a "
    "hidden second coordinate, an unobserved scalar mode absent from both the roots of a start annihilator and the "
    "controller eigenvalues, and failure of generation under all the other closed-loop premises when B = 0. If Gamma = 0 "
    "or w = 0, generation holds exactly when the controller output vanishes at every step. For either silent signal "
    "every controller works from zero, while the scalar identity step and readout started at one fail for S = 1 with "
    "(Gamma,w) = (0,1) or (1,0). For the real quarter-turn read at its first coordinate, the first two samples detect any "
    "state. No one-dimensional real linear controller generates that signal from a nonzero exosystem start, and the "
    "rotation on the real plane with that readout generates it from every start. For any linear step T and start v, the "
    "span of the T^t v is finite-dimensional exactly when some nonzero polynomial p has p(T)v = 0, and then its "
    "dimension is at most the degree of p; the minimal polynomial of T restricted to that span is zero exactly when the "
    "span is not finite-dimensional, and otherwise its degree is the span's dimension. The shift restricted to the span "
    "of the shifts of the output sequence, read at index zero and started at that sequence, generates the signal for any "
    "S, Gamma and w. When observability on M fails, that span is finite-dimensional, some polynomial p kills the "
    "restricted shift's start while p(S)w is nonzero, the degree of any such p bounds the span's dimension, and the "
    "restricted shift's minimal polynomial does not kill w under S. A linear equivalence e of controller spaces carries "
    "(F, K, z) to (e F e^-1, K e^-1, e z), which generates exactly when (F, K, z) does, and "
    "p(e F e^-1)(e z) = e(p(F)z). Hence observability on M holds exactly when p(F)z = 0 implies p(S)w = 0 for every "
    "generating controller on a space in the universe of the output space, exactly when the same holds for every "
    "finite-dimensional such controller, exactly when it holds for every generating controller on coordinates Fin n -> k "
    "for every n, k the field, and exactly when the minimal polynomial of every finite-dimensional generating "
    "controller kills w under S, for controllers on finite-dimensional spaces in that universe and likewise for "
    "controllers on coordinates. The three general-space equivalences hold as well for controllers on spaces in every "
    "universe in which the field is small, and so in every universe at least the field's. Over a field that is not small "
    "in a universe, every vector space in that universe is a single point, no controller there generates the signal of "
    "the unobservable two-coordinate exosystem, and the three transfer tests hold on it; for that exosystem the first "
    "equivalence holds in a universe exactly when the field is small there, and a field not small in a universe exists "
    "one universe up. For a nontrivial output space the space of all output sequences is not finite-dimensional. Core "
    "Kernel I bridge: ObservableOnOrbit S Gamma w is equivalent to Becoming.Kernel.Modal.Closed "
    "(outputAgreeOnSpan S Gamma w) (. = 0) and to existence of an exact closed zero-state certificate via "
    "factorizing_cert_iff_closed, while non-observability refutes every output-agreement-closed sound-and-complete "
    "certificate via agree_refutes_closed_cert. Existence of tracking or regulation, stability, regulation under plant "
    "perturbations, and internal-model multiplicity per output channel are outside the proof. "
    "RobustInternalModel: Over a field, in discrete time, fix a loop with plant maps A on P, B from U to P and C from "
    "P to Y, controller maps F on V, G from Y to V and K from V to U, and an exosystem step S on W entering the plant "
    "through a linear coupling E and the error through a linear coupling D. A regulated course for (E, D) is a pair of "
    "linear maps pi from W to P and sigma from W to V with pi S = A pi + B K sigma + E, "
    "sigma S = F sigma + G (C pi + D) and C pi + D = 0. On it sigma S = F sigma, so the controller generates the "
    "signal K sigma from each sigma w, and along the course both loop updates hold with zero error at every natural "
    "time. The regulated pairs form a submodule, so regulation on a spanning set is regulation of every pair, and "
    "regulation of (E0, D) for every D at one fixed E0 gives regulation of (0, D) for every D. Over the reals with "
    "W = Fin n -> R and Y = Fin r -> R, regulation of (E0, M) for every matrix M in a nonempty open set at one fixed E0 "
    "gives the same, with no topology required on P, U or V. A step T is nonresonant with S when some polynomial a has "
    "a(T) = 0 and some u makes u a evaluated at S the identity; coprime annihilators give it, in finite dimension "
    "coprime minimal polynomials, and it makes every linear map carrying S to T on an S-invariant subspace vanish "
    "there. With A nonresonant with S, on one regulated course for (0, D) pi and D vanish on every S-invariant "
    "subspace of the kernel of sigma, and one linear map H from V to Y has H sigma = D on every regulated course for "
    "(0, D) for every D. If moreover every (0, D) is regulated, every D has a sigma with sigma S = F sigma and kernel "
    "inside the kernel of D; with Y nontrivial every polynomial killing F kills S, and for finite-dimensional V the "
    "minimal polynomial of S divides that of F. For every eigenvector of S at mu, Y embeds injectively in the "
    "eigenspace of F at mu, so mu is an eigenvalue of F when Y is nontrivial, and for finite-dimensional V the finrank "
    "of Y is at most that of the eigenspace. For r linearly independent vectors of Y and a scalar readout observing "
    "the span M of the S^t w, an injective linear map from Fin r -> M to V carries S in each coordinate to F; a "
    "finite-dimensional M always has such a readout on W, so the copies follow with no readout supplied. If C is onto, "
    "regulation of every (E, D0) for one D0 gives regulation of every pair, with no nonresonance used. Scalar examples "
    "over any field show that a plant not nonresonant with S can regulate every (0, D) while a controller annihilator "
    "fails on S and the controller lacks the eigenvalue of S, and that without C onto every (E, 0) can be regulated "
    "while (0, 1) is not. On P x V the loop is one step (x, c) -> (A x + B K c, F c + G C x) forced by "
    "w -> (E w, G D w), and an invariant course of it is exactly a pair meeting the two update equations. For any "
    "steps, polynomial q and map Z some X has X S - T X = Z q(S) - q(T) Z, and nonresonance of T with S gives exactly "
    "one solution of X S = T X + N for every N. A regulated course read along S^t w is a run with zero error, runs "
    "exist from every start and initial state, and a run minus an invariant course is the unforced step to the power t "
    "applied to their initial difference. If a kills the loop step and u a evaluated at S is the identity, (E, D) is "
    "regulated exactly when this same a at the shift on sequences in Y kills the error of every run from every start. "
    "The controller carries the internal model when sigma S = F sigma + G N forces N = 0; if the loop step is "
    "nonresonant with S, regulation of every pair holds exactly when the controller carries it, so such a controller "
    "regulates every pair with every plant and controller output map whose loop is nonresonant. Carrying the model, "
    "with no nonresonance premise, transfers every controller annihilator to S when Y is nontrivial, gives "
    "minimal-polynomial divisibility for finite-dimensional V, makes G injective when W is nontrivial, and rules out "
    "nonresonance of F with S when W and Y are nontrivial. Iterating the controller equation gives sigma S^n = F^n sigma "
    "plus the transported inputs; a monic annihilator b of S of degree d and a readout theta with theta b(F) = 0, "
    "zero taps before d - 1 and, if d is positive, identity tap at d - 1 make the controller carry the model. For "
    "positive d the companion controller of b on Fin d -> Y with input at the last entry passes this test, and for any "
    "basis of Y its step is linearly equivalent to one scalar companion step of b per basis vector. The property pulls "
    "back along a map carrying F and G to a controller that has it. Over any field with S = 1, the scalar integrator "
    "A = 0, B = C = F = G = 1, K = -1 has its loop step and plant nonresonant with S, carries the model and regulates "
    "every pair, while the scalar loop A = F = G = 1, B = C = K = 0 carries the model, regulates (1, D) for no D and "
    "has its step not nonresonant with S. With Y nontrivial, A nonresonant with S and a, u witnessing nonresonance of "
    "the loop step, killing every run's error for every (0, D) by this a transfers controller annihilators to S. Core "
    "Blanket/InternalModel bridge: Loop.toBlanketed embeds any linear feedback loop as a Becoming.Blanket.Blanketed "
    "system on (V, Y, U, W x P), and RegulatedCourse.runs_frozen_as_blanket invokes "
    "Becoming.InternalModel.runs_frozen_of_sensed directly to identify its controller-action orbit with the frozen "
    "blanket orbit and ((L.F^t)(sigma w), L.K((L.F^t)(sigma w))). Francis and Wonham's theorem itself, continuous "
    "time, stability of the loop and decay of the error and any relation between them and these algebraic statements, "
    "any identification of nonresonance with stability or with the absence of a common eigenvalue, perturbation of "
    "the plant's own maps in a neighbourhood, a synthesis theorem for a prescribed plant, algebraic multiplicity and "
    "invariant factors, and the similarity of a companion with the exosystem on a cyclic span are outside the proof. "
    "LearnedInternalModel: Over a field, on vector spaces in discrete time, adding a component (M,N0) that carries the "
    "model of S to any linear controller (F,G) preserves carrying under the step (z,v) -> (M z,F v + H z) and the "
    "error input y -> (N0 y,G y), for every linear feed H from the added state to the original state. The companion of "
    "any monic b of positive degree with b(S) = 0 gives such a component. For a sequence o, p at the forward shift has "
    "residual at t equal to the sum of p_i o(t+i) for i from zero through natDegree p. A sequence killed by a monic a "
    "is zero if its first natDegree a samples vanish. If some monic a of degree at most d kills o, every polynomial b "
    "whose residual vanishes for t < d kills o everywhere. With natDegree b <= d, the weighted sum on a record of "
    "length 2*d equals that residual for t < d when the record is the prefix of o. Equal prefixes give equal residuals "
    "at those times. Under the signal bound a least-degree monic among bounded passing candidates exists. The first "
    "2*d samples determine a monic generator of the signal annihilator ideal in the following sense. There exists a "
    "monic b of degree at most d that passes the d checks and divides exactly the polynomials killing the whole signal. "
    "The proof takes a least-degree bounded passing monic. For every monic b and window length N the scalar unit "
    "impulse at N + natDegree b has residual zero for t < N and one at N, so b does not kill it. For the orbit output "
    "o_w(t) = Gamma(S^t w), p at the shift gives the output from p(S)w. If p(S)w = 0, p kills the signal for every "
    "readout. If p(S) = 0, this holds for every readout and start. If only zero in the orbit span has identically zero "
    "future output, p kills the signal exactly when p(S)w = 0. Under the same observability premise, p kills the signal "
    "exactly when it kills S restricted to the orbit span, even when the span is proper. If the orbit also spans W, "
    "this is equivalent to p(S) = 0. For finite-dimensional W with finrank W <= d, the minimal polynomial of S is monic "
    "of degree at most d and kills the signal for every readout and start. On an observable spanning orbit with a "
    "monic signal annihilator of degree at most d, a monic b with 0 < natDegree b <= d passing all d checks on the "
    "first 2*d samples kills S. Its error-driven companion and every controller augmented by it as above carry the "
    "model. For any linear plant maps A,B,C and any linear output map K on the augmented controller, if the resulting "
    "closed-loop step is nonresonant with S, every pair of linear world couplings into the plant and the error admits "
    "a linear invariant course with zero error. If b is nonzero, kills a signal and has degree at most that of every "
    "monic killing that signal, then b divides p exactly when p kills the signal. Core Kernel I finite-window firewall "
    "bridge: delayed_impulse_refutes_closed_prefix_cert invokes Becoming.Kernel.Modal.agree_refutes_closed_cert to prove "
    "that without an external degree bound, no finite-window residual-closed certificate is both sound and complete "
    "for signal annihilation. Finding the bound from data, an executable identification algorithm, synthesis of a "
    "controller making a prescribed loop nonresonant, noise, stability and continuous time are outside the proof."
)


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target=TARGET,
        submodules=SUBMODULES,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="bridges-domain",
        package="BecomingBridges",
        isolation_rules={
            "allowed_syntax_sugar": {
                "LearnedInternalModel": (
                    "_private.LearnedInternalModel.0.Becoming.LearnedInternalModel._aux_LearnedInternalModel___unexpand_Polynomial_aeval_1",
                    "_private.LearnedInternalModel.0.Becoming.LearnedInternalModel.«_aux_LearnedInternalModel___macroRules__private_LearnedInternalModel_0_Becoming_LearnedInternalModel_term_⋆__1»",
                    "_private.LearnedInternalModel.0.Becoming.LearnedInternalModel.«term_⋆_»",
                ),
            },
        },
        expect_empty_root_barrel=False,
        multi_root=True,
        tampers_file=HERE / "tampers.json",
        argv=argv,
    )


if __name__ == "__main__":
    main()
