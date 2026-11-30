# Row MP8: observability is exactly the premise the transfer of annihilators needs, among finite-dimensional controllers too

**Question.** A linear controller that reproduces an exosystem's signal at every step carries the signal's observed modes: every polynomial that kills the controller's start also kills the exosystem's start, provided the excited span is observable. Is observability exactly what this transfer needs when the controller must be finite-dimensional?

**Result.** Yes, with no premise on the dimension of the exosystem or of the output space. If the excited span is not observable, the shifts of the output sequence span a finite-dimensional space, and the shift restricted to that span is a controller that generates the signal while some polynomial kills its start and not the exosystem's. So the excited span is observable exactly when the transfer holds for every generating controller, exactly when it holds for every finite-dimensional one, and exactly when it holds for every generating controller on coordinates `Fin n → 𝕜`. For finite-dimensional controllers, in the output space's universe or on coordinates, the same holds with "the controller's minimal polynomial kills the exosystem's start" in place of the transfer. Proved in Lean 4 with Mathlib, on Lean's three standard axioms.

**How to check.** The file is `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LinearInternalModel.lean`; its checker is `check_linear_internal_model.py` beside it. This row compiled the file alone with warnings as errors and audited its axioms ([build log](payload-build.log)); the periphery receipt is made by the train.

## 1. What was open

Row MP7 wrote out in full the record `a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes` and found that the Lean said less than the record's cut sentence ("observability of M is exactly the premise this transfer needs") suggested:

- the file proved that observability is needed only through one controller, the shift on the space `ℕ → U` of all output sequences (`not_observable_iff_shift_witness`), a space argued, not proved, to be infinite-dimensional for a nonzero `U`;
- for finite-dimensional controllers it had one scalar example for one exosystem (`observation_wall`);
- the equivalence of observability with the transfer was a two-line consequence of two theorems, stated nowhere as one;
- a docstring argued, without a proof, that the restricted minimal polynomial is zero where the excited span is infinite-dimensional.

Row MP7 removed the sentence and recorded these as the record's next step. This row proves them.

## 2. What is proved

Throughout, `𝕜` is a field; `W` and `U` are vector spaces over it; `S` is a linear step on `W`, `Γ` a linear readout from `W` to `U`, `w` a start. `Generates F K z S Γ w` says `K (F^t z) = Γ (S^t w)` at every natural `t`. The excited span is the span of the `S^t w`; it is observable when its only state whose whole future output vanishes is zero. All names are in the namespace `Becoming.LinearInternalModel`. Twenty-six declarations are added (twenty-two theorems, four definitions); the 34 earlier declarations keep their statements byte for byte ([statement diff](statements.diff)).

**A span of iterates is finite-dimensional exactly when its start has a nonzero annihilator.** These hold for any linear step and start.
- `exists_surjective_cyclicSpan_of_annihilated`: if `p ≠ 0` and `p(S) w = 0`, there is a linear surjection from `Fin p.natDegree → 𝕜` onto the span of the `S^t w`. Every state of the span is `q(S) w`, and `q` and its remainder on division by `p` give the same state.
- `cyclicSpan_finiteDimensional_of_annihilated` and `cyclicSpan_finrank_le_natDegree`: under the same premises the span is finite-dimensional, and its dimension is at most the degree of `p`. Both are read off that one surjection.
- `cyclicSpan_finiteDimensional_iff`: the span is finite-dimensional exactly when some nonzero `p` has `p(S) w = 0`.
- `cyclic_minpoly_eq_zero_iff`: the minimal polynomial of `S` restricted to the span is zero exactly when the span is not finite-dimensional. (Mathlib's minimal polynomial is zero where no nonzero polynomial kills the map.)
- `cyclicSpan_finrank_eq_minpoly_natDegree`: where the span is finite-dimensional, its dimension is the degree of that minimal polynomial.
- Two helpers: `coe_aeval_restrict_apply` (a polynomial in a step restricted to an invariant subspace acts as the polynomial in the step) and `aeval_cyclic_restrict_eq_zero_iff` (a polynomial kills the step on the whole span exactly when it kills the start).

**The cut-down controller.** Write `o` for the output sequence `t ↦ Γ (S^t w)`.
- `signalSpan S Γ w` is the span of the shifts of `o`, inside `ℕ → U`. `signalController` is the shift restricted to it, `signalReadout` reads entry `0`, `signalStart` is `o`.
- `signalController_generates`: this controller generates the signal, whatever `S`, `Γ` and `w` are.
- `signalController_aeval_start`: for every `p`, `p` of the controller applied to its start is the sequence `t ↦ Γ (S^t (p(S) w))`.

**Where observability fails, the cut-down controller is a finite-dimensional witness.**
- `signalSpan_finiteDimensional_of_not_observable`: if the excited span is not observable, `signalSpan S Γ w` is finite-dimensional. No premise on the dimension of `W` or `U`.
- `not_observable_iff_signalController_witness`: the excited span is not observable exactly when some `p` kills the controller's start while `p(S) w ≠ 0`.
- `signalSpan_finrank_le_natDegree`: any `p` that kills the controller's start while `p(S) w ≠ 0` bounds the dimension of `signalSpan S Γ w` by its degree.
- `signalController_minpoly_not_annihilates`: if the excited span is not observable, the controller's minimal polynomial does not kill `w` under `S`.

**The equivalences, each one theorem.**
- `observable_iff_annihilators_transfer`: the excited span is observable exactly when, for every generating controller `(F, K, z)` and every `p`, `p(F) z = 0` gives `p(S) w = 0`. The controller's space `V` ranges over the universe of `U`, where the witness lives.
- `observable_iff_finite_annihilators_transfer`: the same with `V` finite-dimensional, in that universe.
- `observable_iff_finite_minpoly_annihilates`: the excited span is observable exactly when the minimal polynomial of every finite-dimensional generating controller, in that universe, kills `w` under `S`.
- `observable_iff_coordinate_annihilators_transfer` and `observable_iff_coordinate_minpoly_annihilates`: the two finite forms with the controller on `Fin n → 𝕜`, for every `n`. These carry no universe clause.
- Behind the coordinate forms, for a linear equivalence `e` of controller spaces: `aeval_conj_apply` (`p` of the conjugated step at `e z` is `e` of `p(F) z`) and `generates_conj_iff` (the conjugated controller, with readout `K ∘ e⁻¹` and start `e z`, generates exactly when `(F, K, z)` does).

In each equivalence, the direction from observability is the earlier `Generates.annihilates_of_observable` (or `Generates.minpoly_annihilates_of_observable`) and holds for a controller on a space in any universe; the other direction is the witness above.

**The full sequence space.** `not_finiteDimensional_signalSpace`: if `U` is nontrivial, `ℕ → U` is not finite-dimensional. So the cut to `signalSpan` is what makes the witness finite-dimensional.

One earlier proof changed, its statement not: `Generates.cyclic_minpoly_dvd` now calls `aeval_cyclic_restrict_eq_zero_iff` for the step from the start to the whole span, which it used to carry inline.

## 3. What stays unproved

- Francis and Wonham's theorem. Its premise is regulation that survives perturbations of the plant in a stable closed loop, and its conclusion a copy of the exosystem's modes in the controller for each output channel. Here regulation is exact on one course and nothing is perturbed.
- That a tracking map solving the regulator equation exists, or that a loop reaches its course: both remain premises of `generates_of_zero_error_tracking`.
- The equivalences over general spaces with the controller's space in an arbitrary universe. Argued, not proved in Lean, to fail in general. For a nonzero vector `z`, `a ↦ a • z` embeds the field in the space. So over a field too large for a universe, every vector space over that field in that universe is zero: no controller there generates a nonzero signal, and the transfer holds vacuously. Yet observability fails for the signal of `observation_wall`, which is stated over every field. A form for every universe at least the field's (through `ULift` of coordinates) is not stated; the coordinate forms make it unnecessary.

## 4. How it was made and checked

- Targets were frozen in a brief ([BRIEF.md](BRIEF.md)) after the argument was checked on paper. One GPT Astra implementer (through `cx`, high effort) wrote the Lean in a lane folder against a copy of the file; its report is [REPORT.md](REPORT.md) (it shows one lemma as private; this session made it public before the last build). All seven targets of the first round went through as stated.
- This session rebuilt the result itself after each round: the single-file compile with warnings as errors exits 0; the audit of the module's 68 constants finds only `propext`, `Classical.choice` and `Quot.sound`; a statement lister shows the 34 earlier statements unchanged and 26 added ([payload-build.log](payload-build.log), [statements.diff](statements.diff)). It tightened docstrings, the header and the checker's scope text, and rebuilt; statements did not move.
- An independent Opus reader, who wrote none of it, read the first round's statements against the targets, and the header, docstrings, checker scope, this page and the record and chapter edits against the Lean. It found nothing false and eleven things to fix, two of them places where the Lean stopped short: the dimension bound the proof already held, and the universe clause ([READ.md](READ.md)).
- A second round ([FOLLOWUP.md](FOLLOWUP.md)) proved the bound, the equality of dimension and minimal-polynomial degree, the transport along a linear equivalence and the two coordinate forms. Its optional target, the general finite forms for a space in any universe, was not proved: the implementer argued that it is false as posed (section 3, third item). The reader then read the second round and the fixes, found one overstated sentence on this page and the universe point aimed at the wrong space, both corrected, and confirmed the corrections ([READ.md](READ.md), second and third parts).
- Not run, left to the train: the periphery checker and its receipt, the re-pointing of the record's source hash, the render, the gate, the Chinese editions. No core module changes, so this row needs no core run.
