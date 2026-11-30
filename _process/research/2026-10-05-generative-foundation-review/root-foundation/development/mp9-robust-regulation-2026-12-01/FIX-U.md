# Row MP9, lane U, round two: what the independent read found

The reader found your nine statements say what the brief asked. It found places where the Lean stops short of what the prose says, and docstrings to make exact. Same folder, file, rules and build commands (`./build.sh u`, `./build.sh u --audit`). The 60 declarations of `base/LinearInternalModel.lean` keep their statements byte for byte; of your nine, only `exists_field_not_small` may change (see V3), and only if you say so.

## Lean to add

**V1. Non-generation, stated.** Every prose sentence says "no controller there generates the signal", but only the proof of `not_small_observation_wall` shows it. Add, with the same `let`s:
`not_small_not_generates (h : ¬ Small.{u} 𝕜) : … ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V), ¬ Generates F K z S Γ w`, and let the three walls call it.

**V2. The exact line: the field small in the controller universe.** Your `_max` forms cover universes at least the field's declared one; the walls cover universes where the field is not small. A universe below the field's declared one in which the field is still small (for example `ULift.{1} ℚ` with controllers in `Type 0`) is covered by neither. State the three forms under `[Small.{u} 𝕜]` with `V : Type u` (and `U`, `W` in any universes):
- `observable_iff_annihilators_transfer_of_small`, `observable_iff_finite_annihilators_transfer_of_small`, `observable_iff_finite_minpoly_annihilates_of_small`.
Route: the coordinate forms, with `Shrink.{u} (Fin n → 𝕜)` and `Shrink.linearEquiv` (used in `Mathlib/RingTheory/Flat/Basic.lean`; `small_Pi` in `Mathlib/Logic/Small/Basic.lean`), and `generates_conj_iff`, `aeval_conj_apply`, `minpoly.algEquiv_eq`. Then let the three `_max` forms be corollaries if that is natural (`Small.{max k v} 𝕜` holds for `𝕜 : Type k`); their statements stay.
Then, if it comes cheaply, the line itself as one theorem for the all-controllers form: over a field `𝕜`, `Small.{u} 𝕜` holds exactly when, for the exosystem of `observation_wall`, observability is equivalent to the transfer from every controller on a space in `Type u` (`small_iff_transfer_characterizes`, or a better name). One direction is V2's form, the other the wall.

**V3. The witness field, stated.** `exists_field_not_small` names its field only in the proof. Add `not_small_fractionRing : ¬ Small.{u} (FractionRing (MvPolynomial (Type u) ℚ))` and derive `exists_field_not_small` from it (its statement can stay).

## Docstrings to make exact

- `exists_field_observation_wall`: "For every universe `u` there is a field in `Type (u+1)` over which the orbit of `observation_wall` is unobservable yet passes the transfer test from every controller on a space in `Type u`."
- `observable_iff_annihilators_transfer_max`: "Observability is equivalent to transfer of start annihilators from every generating controller on a space in a universe at least the field's." The two other `_max` docstrings likewise, each naming its own test.
- `not_small_minpoly_observation_wall`: name the premise (the field not small in `Type u`) and the universe.
- `not_small_observation_wall`: say what it states (the span is not observable, and the transfer test from every controller on a space in `Type u` holds), then the reason (V1).
- The header's sentence: cite `exists_field_not_small` (so "can fail" is not vacuous) and the `_of_small` forms; say the line is where the field is small in the controller universe.

## Hand back

Append "Round two" to `lane-u/REPORT.md` and give it as your final answer: each new or changed declaration with its full statement and one line on its proof; V1–V3 each as done / done differently (how) / not done (why); the last `./build.sh u --audit`; the full `diff` of `base/LinearInternalModel.lean` against your file restricted to statements (say which method you used: the lister stops at the first `:=`, so for statements beginning with `let` compare whole statements); docstrings changed; doubts.
