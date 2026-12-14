import LateRead

set_option autoImplicit false

/-!
Bridges the optimal value of a fixed finite POVM to the old six-case benchmark
and to the rank-sum identity used when the remaining count `m` is learned after
measurement. This establishes a numerical equivalence only; it does not
interchange the old repair event with the present action.
-/
namespace InTime

open LateRead ContactRepair ContactEcho RepairVisit AfterLoss
noncomputable section

/-- Pairwise maxima across the three candidate outcomes. -/
def pairs (u v w : ℝ) : ℝ := max u v + max u w + max v w

/-- Fixed-measurement value averaged across the six old cases. -/
def pairValue {Y : Type} [Fintype Y] (M : Fixed Y) (k : ℝ) : ℝ :=
  (∑ o, pairs (prob k (M.E o) (port 0)) (prob k (M.E o) (port 2)) (prob k (M.E o) (port 3))) / 6

private theorem max_eq_avg_abs (u v : ℝ) : max u v = (u + v + |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem sum_max_eq {Y : Type} [Fintype Y] (M : Fixed Y) (k : ℝ) (i j : Nat) :
    ∑ o, max (prob k (M.E o) (port i)) (prob k (M.E o) (port j)) =
      1 + distance M k i j / 2 := by
  simp_rw [max_eq_avg_abs]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, totalProb, totalProb]
  unfold distance
  ring

private theorem pairValue_eq {Y : Type} [Fintype Y] (M : Fixed Y) (k : ℝ) :
    pairValue M k =
      ((1 + distance M k 0 2 / 2) + (1 + distance M k 0 3 / 2) +
        (1 + distance M k 2 3 / 2)) / 6 := by
  unfold pairValue pairs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_max_eq, sum_max_eq, sum_max_eq]

private def bestDecoder {Y : Type} [Fintype Y] (M : Fixed Y) (k : ℝ) : Decoder Y where
  left p o := if prob k (M.E o) (port p.right) ≤ prob k (M.E o) (port p.left) then 1 else 0
  unit _ _ := by split_ifs <;> norm_num

private theorem bestTerm (l r : ℝ) :
    l * (if r ≤ l then 1 else 0) + (r - r * (if r ≤ l then 1 else 0)) = max l r := by
  rw [max_def]
  split_ifs <;> linarith

private theorem pairBest {Y : Type} [Fintype Y] (M : Fixed Y) (k : ℝ) (p : Pair) :
    repaired M (bestDecoder M k) k p false + repaired M (bestDecoder M k) k p true =
      ∑ o, max (prob k (M.E o) (port p.left)) (prob k (M.E o) (port p.right)) := by
  simp only [byOutcome, chooseLeft, beforeLoss, cause, Bool.false_eq_true, if_false, if_true]
  rw [← totalProb M k (port p.right), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ =>
    bestTerm (prob k (M.E o) (port p.left)) (prob k (M.E o) (port p.right))

/-- `pairValue M k` is the exact maximum six-case score over all decoders for `M`. -/
theorem pairOpt {Y : Type} [Fintype Y] (M : Fixed Y) (k : ℝ) :
    IsGreatest {v : ℝ | ∃ d : Decoder Y, meanSix (repaired M d k) = v} (pairValue M k) := by
  refine ⟨⟨bestDecoder M k, ?_⟩, ?_⟩
  · have b02 := pairBest M k .zeroTwo
    have b03 := pairBest M k .zeroThree
    have b23 := pairBest M k .twoThree
    simp only [Pair.left, Pair.right] at b02 b03 b23
    unfold meanSix pairValue pairs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith only [b02, b03, b23]
  · rintro v ⟨d, hv⟩
    rw [← hv, pairValue_eq]
    have h02 := pairBound M d k .zeroTwo
    have h03 := pairBound M d k .zeroThree
    have h23 := pairBound M d k .twoThree
    simp only [Pair.left, Pair.right] at h02 h03 h23
    unfold meanSix
    linarith only [h02, h03, h23]

/-- Every fixed POVM has `pairValue` bounded above by `optimum k`. -/
theorem pairUpper {Y : Type} [Fintype Y] (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) :
    pairValue M k ≤ optimum k := by
  obtain ⟨d, hd⟩ := (pairOpt M k).1
  rw [← hd]
  exact LateRead.upper M d lo

/-- The fixed projection `project far` attains `optimum k`. -/
theorem pairExact {k : ℝ} (lo : 0 ≤ k) : pairValue (project far) k = optimum k := by
  refine le_antisymm (pairUpper (project far) lo) ?_
  exact (pairOpt (project far) k).2 ⟨reverseOn23, LateRead.attainedFixed k⟩

/-- Numerical rank-sum identity linking top-one plus top-two weights to `pairs`;
this is purely numerical and does not identify the old repair event with a new action. -/
theorem pairRank (u v w : ℝ) :
    max u (max v w) + (u + v + w - min u (min v w)) = pairs u v w := by
  simp only [pairs, max_def, min_def]
  split_ifs <;> linarith

end
end InTime
