import Dao.Core.Meta
import Dao.Analysis.Decision.SequentialDetection
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.RationalStochastic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Exact Rational Markov Supermartingales and Ville Bounds

Bridges a decidable rational supermartingale check on finite Markov kernels into the real
supermartingale and anytime-valid Ville crossing inequalities of
`Dao.Analysis.Decision.SequentialDetection`.

**Main theorem.** `ratSupermartingaleVilleBound`: when `checkRatSupermartingale K V` returns
`true` on a finite rational Markov kernel `K` and potential `V` with `V s₀ ≤ 1`, the probability
that the lifted real process crosses `1 / α` within `T` steps from `s₀` is at most `α`.
-/

namespace Dao.Analysis.Decision.RationalSupermartingale

open scoped BigOperators
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.RationalStochastic

/-- Computable checker for a nonnegative finite-state rational Markov supermartingale. -/
def checkRatSupermartingale {S : Type*} [Fintype S]
    (K : RatFinKernel S S) (V : S → ℚ) : Bool :=
  decide ((∀ s : S, 0 ≤ V s) ∧ (∀ s : S, ∑ s' : S, (K s).w s' * V s' ≤ V s))

/-- Lift a finite-state Markov kernel `K` from initial state `s₀` to a history-indexed kernel. -/
noncomputable def markovHistoryKernel {S : Type*} [Fintype S]
    (K : FinKernel S S) (s₀ : S) : List S → FinDist S
  | [] => K s₀
  | s :: _ => K s

/-- Lift a state potential `V` from initial state `s₀` to a history-indexed adapted process. -/
def markovHistoryProcess {S : Type*} (V : S → ℝ) (s₀ : S) : List S → ℝ
  | [] => V s₀
  | s :: _ => V s

/-- Soundness of `checkRatSupermartingale`: when the rational check returns `true`, `V` casts to
a real nonnegative Markov supermartingale and induces a nonnegative history supermartingale from
every initial state `s₀`. -/
@[pillar P2 construction]
theorem ratSupermartingaleCheckSound {S : Type*} [Fintype S]
    (K : RatFinKernel S S) (V : S → ℚ)
    (hOk : checkRatSupermartingale K V = true) :
    (∀ s : S, 0 ≤ (V s : ℝ)) ∧
    (∀ s : S, ∑ s' : S, (ratToRealKernel K s).w s' * (V s' : ℝ) ≤ (V s : ℝ)) ∧
    (∀ s₀ : S,
      IsNonnegSupermartingale
        (markovHistoryKernel (ratToRealKernel K) s₀)
        (markovHistoryProcess (fun s => (V s : ℝ)) s₀)) := by
  unfold checkRatSupermartingale at hOk
  obtain ⟨hNonneg, hStep⟩ := decide_eq_true_iff.mp hOk
  have hNonnegR : ∀ s : S, 0 ≤ (V s : ℝ) := fun s => Rat.cast_nonneg.mpr (hNonneg s)
  have hStepR : ∀ s : S, ∑ s' : S, (ratToRealKernel K s).w s' * (V s' : ℝ) ≤ (V s : ℝ) := by
    intro s
    have hEq : ∑ s' : S, (ratToRealKernel K s).w s' * (V s' : ℝ) =
        ((∑ s' : S, (K s).w s' * V s' : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      dsimp only [ratToRealKernel, ratToRealDist]
      exact (Rat.cast_mul ((K s).w s') (V s')).symm
    rw [hEq]
    exact Rat.cast_le.mpr (hStep s)
  refine ⟨hNonnegR, hStepR, fun s₀ => ⟨?_, ?_⟩⟩
  · intro h
    cases h with
    | nil => exact hNonnegR s₀
    | cons s _ => exact hNonnegR s
  · intro h
    cases h with
    | nil => exact hStepR s₀
    | cons s _ => exact hStepR s

/-- Anytime-valid Ville crossing bound induced directly by `checkRatSupermartingale`. -/
theorem ratSupermartingaleVilleBound {S : Type*} [Fintype S]
    (K : RatFinKernel S S) (V : S → ℚ)
    (hOk : checkRatSupermartingale K V = true)
    (s₀ : S) (hInit : V s₀ ≤ 1) {α : ℝ} (hα : 0 < α) (T : ℕ) :
    treeProb (markovHistoryKernel (ratToRealKernel K) s₀)
      (crossed (markovHistoryProcess (fun s => (V s : ℝ)) s₀) (1 / α)) [] T ≤ α := by
  have hSm := (ratSupermartingaleCheckSound K V hOk).2.2 s₀
  have hInitR : markovHistoryProcess (fun s => (V s : ℝ)) s₀ [] ≤ 1 := by
    change (V s₀ : ℝ) ≤ (1 : ℝ)
    rw [← Rat.cast_one]
    exact Rat.cast_le.mpr hInit
  exact anytimeVilleInequality _ _ hα hSm hInitR T

end Dao.Analysis.Decision.RationalSupermartingale
