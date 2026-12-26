import Dao.Core.Communication.OperatorGenesis
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Function.Basic

/-!
# When can a preserved difference become visible?

**Main theorem.** `preservesDifferenceIffResidual`: a map `R` preserves differences within every fiber of readout `C` if and only if it has residual form `R x = x + F (C x)` for some `F : O → S`.

**Main theorem.** `sameAllIffPeriod`: under full additive translations, two states are behaviorally indistinguishable under readout `C` if and only if their difference `x - y` is a period of `C`.

A residual write is a right translation on each fibre of the current readout.
Its representation says nothing about the implementation of the update.
We use exact addition. Rounding or clipping requires a separate argument.

Every action in the alphabet is available at every step, to both states.
We may read before starting and after each step, and stop at any prefix.
A length budget counts actions. With state-dependent permissions or costs,
one must first restrict the words to jointly feasible prefixes.
-/

namespace Dao.Learning.Neural.ResidualReadout

open Dao.Core.Kernel.Continuation
open Dao.Core.Communication.OperatorGenesis

variable {S O A : Type*}

/-- Commutativity is unnecessary. With the convention `x - y = x + (-y)`,
the increment on the right is `-x + R x`. Only its values on attained readings
are determined. Extending it to all readings uses classical choice. -/
theorem preservesDifferenceIffResidual [AddGroup S] (C : S → O) (R : S → S) :
    (∀ x y, C x = C y → R x - R y = x - y) ↔
      ∃ F : O → S, ∀ x, R x = x + F (C x) := by
  constructor
  · intro h
    have factors : Function.FactorsThrough (fun x => -x + R x) C := by
      intro x y hxy
      apply neg_add_eq_iff_eq_add.mpr
      rw [← add_assoc, ← sub_eq_add_neg]
      exact eq_add_of_sub_eq (h x y hxy)
    obtain ⟨F, hF⟩ := (Function.factorsThrough_iff _).mp factors
    exact ⟨F, fun x => neg_add_eq_iff_eq_add.mp (congrFun hF x)⟩
  · rintro ⟨F, hF⟩ x y hxy
    rw [hF x, hF y, hxy, add_sub_add_right_eq_sub]

/-- A common action word translates both states by its ordered sum.
This identity also applies to individual words subject to external restrictions. -/
theorem translationReadout [AddMonoid S] (C : S → O) (shift : A → S)
    (w : List A) (x : S) :
    wordObs (fun z a => z + shift a) C w x = C (x + (w.map shift).sum) := by
  induction w generalizing x with
  | nil => simp [wordObs]
  | cons a w ih =>
    exact (ih (x + shift a)).trans (by rw [List.map_cons, List.sum_cons, add_assoc])

/-- Unbounded agreement tests all reachable sums, including the empty word.
An arbitrary group element need not be a reachable sum. -/
theorem sameIffTranslations [AddMonoid S] (C : S → O) (shift : A → S) (x y : S) :
    Same (fun z a => z + shift a) (obsAsk C) x y ↔
      ∀ w : List A, C (x + (w.map shift).sum) = C (y + (w.map shift).sum) := by
  rw [sameIffAllWordObsEq]
  simp only [translationReadout]

/-- If *every* right translation is allowed, the permanently hidden differences
are exactly the left periods of the readout. A single translation then suffices
to expose any other difference. -/
theorem sameAllIffPeriod [AddGroup S] (C : S → O) (x y : S) :
    Same (· + ·) (obsAsk C) x y ↔ ∀ z, C ((x - y) + z) = C z := by
  refine (sameIffTranslations C id x y).trans ⟨?_, ?_⟩
  · intro h z
    simpa only [List.map_id, List.sum_cons, List.sum_nil, add_zero, sub_eq_add_neg,
      add_assoc, add_neg_cancel_left] using h [-y + z]
  · intro h w
    simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel_left] using h (y + (w.map id).sum)

/-- For a *given pair*, allowing each action to depend on the current reading
does not shorten the first separation time. Replay the common choices up to
that first split. This gives no single experiment that identifies every state.
For translations, `translationReadout` turns the right side into the test of
all sums reachable in at most `n` steps. -/
theorem feedbackSplitIffWord (step : S → A → S) (C : S → O) (n : ℕ) (x y : S) :
    (∃ fs : List (O → A), fs.length ≤ n ∧
      wordObs (fun z f => step z (f (C z))) C fs x ≠
      wordObs (fun z f => step z (f (C z))) C fs y) ↔
    ∃ w : List A, w.length ≤ n ∧ wordObs step C w x ≠ wordObs step C w y := by
  constructor
  · rintro ⟨fs, bound, split⟩
    suffices ∃ w : List A, w.length ≤ fs.length ∧ wordObs step C w x ≠ wordObs step C w y by
      obtain ⟨w, hw, h⟩ := this
      exact ⟨w, Nat.le_trans hw bound, h⟩
    clear bound
    induction fs generalizing x y with
    | nil => exact ⟨[], Nat.le_refl _, split⟩
    | cons f fs ih =>
      by_cases eq : C x = C y
      · simp only [wordObs, List.foldl_cons, eq] at split
        obtain ⟨w, hw, h⟩ := ih (step x (f (C y))) (step y (f (C y))) split
        exact ⟨f (C y) :: w, Nat.succ_le_succ hw, h⟩
      · exact ⟨[], Nat.zero_le _, eq⟩
  · rintro ⟨w, bound, split⟩
    refine ⟨w.map (fun a _ => a), by simpa using bound, ?_⟩
    simpa only [wordObs, List.foldl_map] using split

/-- Additivity alone suffices, in particular for a fixed linear readout.
Even a different readout-dependent write at every step keeps the pair hidden. -/
theorem sameOfAdditive [Add S] [Add O] (C : S → O)
    (hadd : ∀ x s, C (x + s) = C x + C s) {x y : S} (h : C x = C y) :
    Same (fun z (F : O → S) => z + F (C z)) (obsAsk C) x y := by
  refine sameOfClosed (fun u v => C u = C v) ?_ ?_ x y h
  · intro u v eq o
    simp only [obsAsk, eq]
  · intro u v eq F
    rw [hadd, hadd, eq]

/-- Both translations preserve the gap. Only the negative shift reveals it.
The next write still preserves every within-fibre difference, yet sends the
now distinguishable pair to a single state. No external record is kept. -/
theorem preserveRevealErase :
    let C := fun z : ℤ => decide (0 < z)
    let reveal := fun z : ℤ => z + (-2)
    let erase := fun z : ℤ => z + (if C z then -1 else 1)
    (∀ x y, C x = C y → erase x - erase y = x - y) ∧
    C 1 = C 3 ∧ C (1 + 2) = C (3 + 2) ∧
    reveal 1 - reveal 3 = 1 - 3 ∧ C (reveal 1) ≠ C (reveal 3) ∧
    erase (reveal 1) = 0 ∧ erase (reveal 3) = 0 := by
  intro C reveal erase
  refine ⟨(preservesDifferenceIffResidual C erase).mpr
    ⟨fun b => if b then -1 else 1, fun _ => rfl⟩, ?_⟩
  decide

end Dao.Learning.Neural.ResidualReadout
