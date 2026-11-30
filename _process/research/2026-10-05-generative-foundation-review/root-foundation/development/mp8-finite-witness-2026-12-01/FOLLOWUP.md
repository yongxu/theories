# Row MP8, second round: two places the independent reader found the Lean stopping short

The reader found nothing false in your first round. Two findings ask for more Lean. Same folder, same rules as before (`./build.sh`, never `lake`, no git, warnings are errors, no `sorry`, only the three standard axioms). The coordinator has since reworded a few docstrings and the header in `lane/LinearInternalModel.lean`: read the file again before editing, and keep those wordings.

Statements that must not change: the 34 declarations of `base/LinearInternalModel.lean` (byte for byte, as before) and the 18 you added in round one, except where T10 below says otherwise.

## T8 (required): the dimension bound the proof already holds

`cyclicSpan_finiteDimensional_of_annihilated` proves finite dimension through a surjection from `degreeLT 𝕜 p.natDegree`. State the bound it gives:

- `cyclicSpan_finrank_le_natDegree (hp : p ≠ 0) (hw : aeval S p w = 0) : Module.finrank 𝕜 (cyclicSpan S w) ≤ p.natDegree`.
- for the witness: `signalSpan_finrank_le_natDegree (hp : aeval (signalController S Γ w) p (signalStart S Γ w) = 0) (hs : aeval S p w ≠ 0) : Module.finrank 𝕜 (signalSpan S Γ w) ≤ p.natDegree` (the cut-down controller's dimension is at most the degree of a failing polynomial). If a different but equivalent premise form is cleaner, use it and say so.

Prefer to make the finite-dimensionality theorem and the bound share one construction (one surjection, used twice), not two copies of the argument.

Only if it falls out in about half an hour: the equality `Module.finrank 𝕜 (cyclicSpan S w) = (minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w))).natDegree` under `[FiniteDimensional 𝕜 (cyclicSpan S w)]`. If not, leave it and say so.

## T9 (wanted; drop if it costs more than about an hour): a coordinate form with no universe clause

The three `observable_iff_…` theorems let the controller's space range over `Type u`, the universe of `U`, because the witness `signalSpan` lives there. For finite-dimensional controllers that restriction is not needed: every finite-dimensional space is linearly equivalent to `Fin n → 𝕜`.

- A transport lemma: for `e : V ≃ₗ[𝕜] V'`, generation and annihilation move along `e` (`Generates (e.conj F) (K ∘ₗ e.symm) (e z) S Γ w ↔ Generates F K z S Γ w`, and `aeval (e.conj F) p (e z) = e (aeval F p z)`), in whatever form is cleanest.
- `observable_iff_coordinate_annihilators_transfer : ObservableOnOrbit S Γ w ↔ ∀ (n : ℕ) (F : Module.End 𝕜 (Fin n → 𝕜)) (K : (Fin n → 𝕜) →ₗ[𝕜] U) (z : Fin n → 𝕜) (p : 𝕜[X]), Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0`, for `U` and `W` in any universes (so outside `section Transfer`).
- If cheap, the minimal-polynomial coordinate form likewise: `… ↔ ∀ (n : ℕ) (F : Module.End 𝕜 (Fin n → 𝕜)) (K) (z), Generates F K z S Γ w → aeval S (minpoly 𝕜 F) w = 0`.

## T10 (optional, only after T9): the two finite forms for a space in any universe

With the transport lemma and `ULift`, `observable_iff_finite_annihilators_transfer` and `observable_iff_finite_minpoly_annihilates` can let `V : Type v` range over an arbitrary universe `v` instead of `U`'s. If you do this, those two statements change (that is allowed, they have not landed); say exactly how in the report. If you do not, leave them as they are.

## Hand back

Append a section "Round two" to `lane/REPORT.md` and give it as your final answer: each new or changed declaration with its full statement and one line on its proof; T8/T9/T10 each as proved as stated / proved differently (how) / not proved (where it stopped); the output of the last `./build.sh --audit`; the statement diff against `base/` (only additions) and, separately, any change to a round-one statement; any docstring you added or changed; doubts.
