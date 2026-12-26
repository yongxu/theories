import Dao.Analysis.Probability.Divergences

/-!
# Which observations may share a message?

**Main theorem.** `valueThroughEqIff`: passing payoffs through a stochastic kernel preserves optimal binary action value exactly when no message pools observations with opposite strict preferences.

At each observation, two available actions have total weighted payoffs `u` and `v`.
For example, a history may contribute its probability to both, one or neither
according to which actions can still succeed. No normalization is required.

A stochastic recoding of the observation preserves the optimal value exactly
when no message pools observations with opposite strict preferences. For two
equally likely hypotheses and correct identification this gives the equality
case of total variation data processing for this pair of laws.
-/

namespace Dao.Analysis.Decision.ActionValue

open Dao.Analysis.Probability.Divergences

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The false action earns `u`, the true action earns `v`. -/
noncomputable def score (u v : α → ℝ) (d : α → Bool) : ℝ :=
  ∑ x, if d x then v x else u x

noncomputable def value (u v : α → ℝ) : ℝ :=
  ∑ x, max (u x) (v x)

noncomputable def choose (u v : α → ℝ) (x : α) : Bool :=
  decide (u x < v x)

private theorem selectedLe (u v : ℝ) (b : Bool) : (if b then v else u) ≤ max u v := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem scoreLeValue (u v : α → ℝ) (d : α → Bool) : score u v d ≤ value u v :=
  Finset.sum_le_sum fun x _ => selectedLe (u x) (v x) (d x)

theorem scoreChoose (u v : α → ℝ) : score u v (choose u v) = value u v := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : u x < v x
  · simp [choose, h, max_eq_right h.le]
  · simp [choose, h, max_eq_left (not_lt.mp h)]

/-- Apply the same message channel to both payoff tables. -/
noncomputable def through (K : FinKernel α β) (u : α → ℝ) (y : β) : ℝ :=
  ∑ x, u x * (K x).w y

/-- Every unit of loss can be charged to the observation and the delivered message.
This includes randomized actions by taking the message itself to be the action. -/
theorem regret (K : FinKernel α β) (u v : α → ℝ) (d : β → Bool) :
    value u v - score (through K u) (through K v) d =
      ∑ y, ∑ x, (max (u x) (v x) - (if d y then v x else u x)) * (K x).w y := by
  have expand : value u v = ∑ y, ∑ x, max (u x) (v x) * (K x).w y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, (K x).sumEqOne, mul_one]
  unfold score through
  rw [expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases h : d y <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]

omit [Fintype α] in
private theorem lossNonneg (K : FinKernel α β) (u v : α → ℝ) (d : β → Bool) (y : β) (x : α) :
    0 ≤ (max (u x) (v x) - (if d y then v x else u x)) * (K x).w y :=
  mul_nonneg (sub_nonneg.mpr (selectedLe _ _ _)) ((K x).nonneg y)

theorem valueThroughLe (K : FinKernel α β) (u v : α → ℝ) :
    value (through K u) (through K v) ≤ value u v := by
  rw [← scoreChoose (through K u) (through K v), ← sub_nonneg, regret]
  exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => lossNonneg K u v _ y x

/-- The decision at a message must be optimal for every possible source of it.
Zero-probability edges impose no condition. -/
theorem scoreThroughEqIff (K : FinKernel α β) (u v : α → ℝ) (d : β → Bool) :
    score (through K u) (through K v) d = value u v ↔
      ∀ y x, 0 < (K x).w y → (if d y then v x else u x) = max (u x) (v x) := by
  rw [eq_comm, ← sub_eq_zero, regret, Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => Finset.sum_nonneg fun x _ => lossNonneg K u v d y x)]
  constructor
  · intro h y x hxy
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => lossNonneg K u v d y x)).mp
      (h y (Finset.mem_univ _)) x (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hxy.ne')).symm
  · intro h y _
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases ((K x).nonneg y).eq_or_lt with he | hp
    · rw [← he, mul_zero]
    · rw [h y x hp, sub_self, zero_mul]

/-- Among observations reaching one message, ties can coexist with either preference. -/
def noConflict (K : FinKernel α β) (u v : α → ℝ) : Prop :=
  ∀ y x z, 0 < (K x).w y → 0 < (K z).w y → u x < v x → u z ≤ v z

theorem valueThroughEqIff (K : FinKernel α β) (u v : α → ℝ) :
    value (through K u) (through K v) = value u v ↔ noConflict K u v := by
  classical
  constructor
  · intro h y x z hx hz hp
    let d := choose (through K u) (through K v)
    have opt := (scoreThroughEqIff K u v d).mp ((scoreChoose _ _).trans h)
    have ox := opt y x hx
    have oz := opt y z hz
    cases hd : d y
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, max_eq_right hp.le] at ox
      exact False.elim (hp.ne ox)
    · rw [hd, if_pos rfl] at oz
      exact (le_max_left (u z) (v z)).trans_eq oz.symm
  · intro h
    let d := fun y => decide (∃ x, 0 < (K x).w y ∧ u x < v x)
    have opt : score (through K u) (through K v) d = value u v := by
      apply (scoreThroughEqIff K u v d).mpr
      intro y z hz
      by_cases hp : ∃ x, 0 < (K x).w y ∧ u x < v x
      · rw [if_pos (show d y = true from decide_eq_true hp)]
        obtain ⟨x, hx, hlt⟩ := hp
        exact (max_eq_right (h y x z hx hz hlt)).symm
      · rw [if_neg (show d y ≠ true from fun he => hp (of_decide_eq_true he))]
        exact (max_eq_left (not_lt.mp fun hlt => hp ⟨z, hz, hlt⟩)).symm
    exact le_antisymm (valueThroughLe K u v) (opt ▸ scoreLeValue _ _ d)

/-- Success probability when the two hypotheses have equal prior probability
and require opposite actions. -/
noncomputable def success (μ ν : FinDist α) (d : α → Bool) : ℝ :=
  score μ.w ν.w d / 2

/-- In the disjoint-outcome case, the first two sums give the total mass
that can still be won. Their difference per observation governs the decision. -/
theorem twiceValue (u v : α → ℝ) :
    2 * value u v = (∑ x, u x) + (∑ x, v x) + ∑ x, |u x - v x| := by
  calc
    2 * value u v = ∑ x, (u x + v x + |u x - v x|) := by
      unfold value
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases le_total (u x) (v x) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

theorem valueEq (μ ν : FinDist α) : value μ.w ν.w = 1 + tvDist μ ν := by
  have h := twiceValue μ.w ν.w
  rw [μ.sumEqOne, ν.sumEqOne] at h
  unfold tvDist
  linarith

theorem successLe (μ ν : FinDist α) (d : α → Bool) :
    success μ ν d ≤ (1 + tvDist μ ν) / 2 :=
  div_le_div_of_nonneg_right ((scoreLeValue _ _ d).trans_eq (valueEq μ ν)) (by norm_num)

theorem successChoose (μ ν : FinDist α) :
    success μ ν (choose μ.w ν.w) = (1 + tvDist μ ν) / 2 := by
  rw [success, scoreChoose, valueEq]

/-- The exact equality case of `tvDistDpi`. -/
theorem tvDistEqIff (K : FinKernel α β) (μ ν : FinDist α) :
    tvDist (pushKernel K μ) (pushKernel K ν) = tvDist μ ν ↔ noConflict K μ.w ν.w := by
  rw [← valueThroughEqIff]
  change _ ↔ value (pushKernel K μ).w (pushKernel K ν).w = value μ.w ν.w
  rw [valueEq, valueEq, add_right_inj]

end Dao.Analysis.Decision.ActionValue
