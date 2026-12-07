#!/usr/bin/env python3
"""Check the periphery module on regulation under every coupling of the exosystem: what it forces in the controller, and when a controller has it (supports --with-tampers).

`RobustInternalModel` imports `LinearInternalModel` and Mathlib (linear maps over a field, polynomials, minimal polynomials, eigenspaces, duals and the topology of real matrices), so it is compiled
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

TARGET = 'RobustInternalModel'
RECEIPT = HERE / 'robust-internal-model-verification.json'
RETAINED = HERE / 'robust-internal-model-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Over a field, in discrete time, fix a loop with plant maps A on P, B from U to P and C from P to Y, controller maps F on V, G from Y to V and K from V to U, and an exosystem step S on W entering the plant through a linear coupling E and the error through a linear coupling D. A regulated course for (E, D) is a pair of linear maps pi from W to P and sigma from W to V with pi S = A pi + B K sigma + E, sigma S = F sigma + G (C pi + D) and C pi + D = 0. On it sigma S = F sigma, so the controller generates the signal K sigma from each sigma w, and along the course both loop updates hold with zero error at every natural time. The regulated pairs form a submodule, so regulation on a spanning set is regulation of every pair, and regulation of (E0, D) for every D at one fixed E0 gives regulation of (0, D) for every D. Over the reals with W = Fin n -> R and Y = Fin r -> R, regulation of (E0, M) for every matrix M in a nonempty open set at one fixed E0 gives the same, with no topology required on P, U or V. A step T is nonresonant with S when some polynomial a has a(T) = 0 and some u makes u a evaluated at S the identity; coprime annihilators give it, in finite dimension coprime minimal polynomials, and it makes every linear map carrying S to T on an S-invariant subspace vanish there. With A nonresonant with S, on one regulated course for (0, D) pi and D vanish on every S-invariant subspace of the kernel of sigma, and one linear map H from V to Y has H sigma = D on every regulated course for (0, D) for every D. If moreover every (0, D) is regulated, every D has a sigma with sigma S = F sigma and kernel inside the kernel of D; with Y nontrivial every polynomial killing F kills S, and for finite-dimensional V the minimal polynomial of S divides that of F. For every eigenvector of S at mu, Y embeds injectively in the eigenspace of F at mu, so mu is an eigenvalue of F when Y is nontrivial, and for finite-dimensional V the finrank of Y is at most that of the eigenspace. For r linearly independent vectors of Y and a scalar readout observing the span M of the S^t w, an injective linear map from Fin r -> M to V carries S in each coordinate to F; a finite-dimensional M always has such a readout on W, so the copies follow with no readout supplied. If C is onto, regulation of every (E, D0) for one D0 gives regulation of every pair, with no nonresonance used. Scalar examples over any field show that a plant not nonresonant with S can regulate every (0, D) while a controller annihilator fails on S and the controller lacks the eigenvalue of S, and that without C onto every (E, 0) can be regulated while (0, 1) is not. On P x V the loop is one step (x, c) -> (A x + B K c, F c + G C x) forced by w -> (E w, G D w), and an invariant course of it is exactly a pair meeting the two update equations. For any steps, polynomial q and map Z some X has X S - T X = Z q(S) - q(T) Z, and nonresonance of T with S gives exactly one solution of X S = T X + N for every N. A regulated course read along S^t w is a run with zero error, runs exist from every start and initial state, and a run minus an invariant course is the unforced step to the power t applied to their initial difference. If a kills the loop step and u a evaluated at S is the identity, (E, D) is regulated exactly when this same a at the shift on sequences in Y kills the error of every run from every start. The controller carries the internal model when sigma S = F sigma + G N forces N = 0; if the loop step is nonresonant with S, regulation of every pair holds exactly when the controller carries it, so such a controller regulates every pair with every plant and controller output map whose loop is nonresonant. Carrying the model, with no nonresonance premise, transfers every controller annihilator to S when Y is nontrivial, gives minimal-polynomial divisibility for finite-dimensional V, makes G injective when W is nontrivial, and rules out nonresonance of F with S when W and Y are nontrivial. Iterating the controller equation gives sigma S^n = F^n sigma plus the transported inputs; a monic annihilator b of S of degree d and a readout theta with theta b(F) = 0, zero taps before d - 1 and, if d is positive, identity tap at d - 1 make the controller carry the model. For positive d the companion controller of b on Fin d -> Y with input at the last entry passes this test, and for any basis of Y its step is linearly equivalent to one scalar companion step of b per basis vector. The property pulls back along a map carrying F and G to a controller that has it. Over any field with S = 1, the scalar integrator A = 0, B = C = F = G = 1, K = -1 has its loop step and plant nonresonant with S, carries the model and regulates every pair, while the scalar loop A = F = G = 1, B = C = K = 0 carries the model, regulates (1, D) for no D and has its step not nonresonant with S. With Y nontrivial, A nonresonant with S and a, u witnessing nonresonance of the loop step, killing every run's error for every (0, D) by this a transfers controller annihilators to S. Core Blanket/InternalModel bridge: Loop.toBlanketed embeds any linear feedback loop as a Becoming.Blanket.Blanketed system on (V, Y, U, W x P), and RegulatedCourse.runs_frozen_as_blanket invokes Becoming.InternalModel.runs_frozen_of_sensed directly to identify its controller-action orbit with the frozen blanket orbit and ((L.F^t)(sigma w), L.K((L.F^t)(sigma w))). Francis and Wonham's theorem itself, continuous time, stability of the loop and decay of the error and any relation between them and these algebraic statements, any identification of nonresonance with stability or with the absence of a common eigenvalue, perturbation of the plant's own maps in a neighbourhood, a synthesis theorem for a prescribed plant, algebraic multiplicity and invariant factors, and the similarity of a companion with the exosystem on a cyclic span are outside the proof."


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
        tampers_file=HERE / 'robust_internal_model_tampers.json',
    )


if __name__ == "__main__":
    main()
