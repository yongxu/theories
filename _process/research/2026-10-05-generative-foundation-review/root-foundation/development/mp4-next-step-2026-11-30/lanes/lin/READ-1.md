## Reader findings: lane `lin` (row MP4), `LinearInternalModel.lean`

I checked the hash: `f3b27c52…d971`, the same as in the report. I did not build anything. The build log holds only the audit output. It lists 21 theorems, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `private`, no `sorry` and no `axiom`. Nothing is called Francis and Wonham's theorem, and the module header marks its reading as a reading.

### Findings

1. **`zero_start_generates_silent`, `generates_silent_iff` and `prescribed_start_wall` (target 6): stops-short, medium.**
   - **The problem:** these lemmas show only that `Generates` holds or fails. None of them shows that a conclusion of targets 3 or 4 fails once its premise is dropped. So the walls are not yet witnesses that observability or the observed mode is needed. Both are one step away, because `aeval F p 0 = 0` holds for every `p`.
   - **End forms:**
     - *Observation wall:* take `W = 𝕜`, `S = 1`, `Γ = 0`, `w = 1`, controller start `0`, `p = 1`. Prove `Generates … ∧ aeval F 1 0 = 0 ∧ aeval S 1 w ≠ 0`. This shows `ObservableOnOrbit` is needed in `annihilates_of_observable`.
     - *Mode wall:* with `Γ w = 0`, for example `w = 0`, `S w = μ • w` holds for every `μ`. Use controller start `0` and `p = 1`, which has no root, so `isRoot_of_observed_mode` fails without `seen`. A finite-dimensional form: `F = 0` on `𝕜` does not have eigenvalue `1`.
   - **Is the frozen target wrong?** Partly. "Γ = 0: every controller generates" is false if it means from every start, since generation then requires `K (F^t z) = 0` at every `t`. It is true from start `0`. So the frozen wording was imprecise rather than false, and the report's correction (`generates_silent_iff`, with `zero_start_generates_silent` as its case) is right.
   - **Name:** `prescribed_start_wall` is a counterexample to that wording, not a wall in the project's sense. It is one evaluation at time `0`. Rename it, for example to `silent_prescribed_start_fails`, or replace it with the walls above.

2. **`Generates.cyclic_minpoly_dvd` and `minpoly_annihilates_of_observable` (target 3): stops-short, low.**
   - **Missing corollary:** NEXT-STEP's form says the restricted minimal polynomial divides the controller's own minimal polynomial. In finite dimension that is `minpoly 𝕜 (S.restrict _) ∣ minpoly 𝕜 F`, a one-line consequence through `minpoly.aeval`. The file does not state it.
   - **Docstring:** when the excited span is infinite-dimensional, Mathlib's `minpoly` is `0`, so the conclusion forces `p = 0`. This is consistent, but the docstring should say it.
   - **Optional push:** the converse also holds. If observability on the span fails, some generating controller has an annihilator that does not kill `w`. Take the quotient by the unobservable subspace, start at `[w]`, and `p = q` where `u = q(S) w ≠ 0` is unobservable. That would make `ObservableOnOrbit` exactly the right premise. It goes beyond the frozen target.

3. **`generates_of_zero_error_tracking` (target 5): stops-short, low.**
   - **Premises:** every premise is visible: the plant update with input `K (c t)`, the controller update, zero error from time `0`, `x t = Π (S^t w)`, injective `B`, and the regulator equation. None is hidden in a definition. The exosystem course is fixed as `S^t w` inside the statement, which is correct.
   - **Stronger than needed:** the regulator equation is assumed for every `v`, but only the orbit `S^t w` is used.
   - **No witness:** no wall shows that injective `B` is needed. Without it the proof gives only `B (K c t) = B (Γ (S^t w))`.
   - The brief did not demand either of these.

4. **Missing docstrings: other, low.** These eight theorems have none: `minpoly_annihilates_of_observable`, `isRoot_of_observed_mode`, `hasEigenvalue_of_observed_mode`, `aeval_mem_cyclicSpan`, `zero_start_generates_silent`, `rotation_coords`, `rotation_not_generated_in_dimension_one`, `rotation_generated_in_dimension_two`. The brief asks that names and docstrings state the theorem with its premises. The mode theorems most need one, saying "excited (`S w = μ • w`), observed (`Γ w ≠ 0`); no observability needed; eigenvalue needs finite-dimensional `V`".

5. **`controller_of_zero_error`: join-not-by-proof-term, low (informational).** It is called "the linear counterpart" of `InternalModel.held_runs_frozen` only in the reading, which is honest. The lemma itself is a short induction and joins no stock theorem; the report says the same.

### Sound as stated

- **Target 3, observability:** `ObservableOnOrbit` is stated on the right subspace, the span of `S^t w`, and only `p(S) w`, which lies in that span, is fed to it. This is what the transfer needs.
- **Target 4, eigenvalue:** the eigenvalue conclusion carries "excited", "observed" and `FiniteDimensional 𝕜 V`. The root conclusion correctly needs neither observability nor finite dimension.
- **Divisibility needs no finite dimension:** the report's claim is correct.
- **Rotation lemmas:** `rotation_not_generated_in_dimension_one` covers every `F`, `K` and `z`, including `z = 0`, and goes through `annihilates_of_observable` by proof term. Its algebra is correct: `(1 + a²) w₁ = 0`. `rotation_generated_in_dimension_two` is met by construction (the controller is the exosystem itself), which is the honest witness here.
- **The other theorems I checked:**
  - `Generates` (target 1)
  - `polynomial_output`, `aeval_apply_pow`, `annihilates_shifted_output` (target 2)
  - `aeval_mem_cyclicSpan`, `annihilates_of_observable`, `cyclicSpan_invariant` (target 3)
  - `rotation_observable` (target 7)
  - the proof logic of `generates_of_zero_error_tracking`: `apply inj`, then rewriting with `track (t+1)`, `pow_succ'`, the regulator equation and `track t`, then cancelling.
- **The report:** its account of each target and its dependency table match the file.

### Targets against the frozen list

| Target | Status |
|---|---|
| 1, 2, 4, 5, 7 | Met as frozen |
| 3 | Met and pushed (divisibility without finite dimension); the divides-`minpoly 𝕜 F` corollary is missing |
| 6 | Correctly re-scoped, but the walls stop short of witnessing the needed premises (finding 1) |

### Verdict

**Ready after the listed fixes.** Findings 1 and 4 are the ones to fix; finding 2's corollary and finding 3 are optional.

### Not read

- The Mathlib source of `Module.End.aeval_apply_of_mem_apply_eq_smul` and `Module.End.pow_restrict`. My grep for them as `theorem` found nothing (they may be declared as `lemma`), so I relied on the clean build for their signatures.
- `cx-run1.txt`, `PROMPT.md` and the lane's `overlay/` folder.
- Stock modules beyond `InternalModel.held_runs_frozen` and `world_of_frozen`.
- The records sweep, which I did not redo.
