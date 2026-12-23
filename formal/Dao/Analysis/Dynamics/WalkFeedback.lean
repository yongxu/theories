import Dao.Analysis.Dynamics.FeedbackWeight
import Mathlib.Tactic.NormNum

/-!
# When two visits lead to further measurements

Time starts at zero. Two people pass through on days `0` and `second` for their
own reasons. Every day another traveller takes the route exactly when the first
estimate is below the threshold. A traversal reveals the fixed duration ten.

**Main theorem.** `spaced`: with the second visit on day 2 and a threshold above `55/4` and at most
`15`, the first estimate is below the threshold from day 3 on, and both estimates tend to the true
duration 10. `adjacent`: with the second visit on day 1 and a threshold at most `15`, nobody
measures again from day 2 on, and both estimates stay at `65/4` from day 3 on. The starting
estimates, the weight `1/2` and the rule for going are given.
-/

namespace Dao.Analysis.Dynamics.WalkFeedback

open Filter Topology FeedbackWeight

/-- A single measurement suffices. Without a traveller, the weight is zero. -/
noncomputable def weight (second : ℕ) (θ : ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  if t = 0 ∨ t = second ∨ x < θ then 1 / 2 else 0

/-- Estimates at the start of day `t`. The decision uses the current first estimate. -/
noncomputable def walk (second : ℕ) (θ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (20, 20)
  | t + 1 =>
    let p := walk second θ t
    let c := weight second θ t p.1
    ((1 - 1 / 2 - c) * p.1 + 1 / 2 * p.2 + c * 10, 1 / 2 * p.1 + (1 - 1 / 2) * p.2)

variable {θ : ℝ}

/-- After consecutive visits there are no measurements from the third day on.
At the end of that day the two estimates agree and remain at 16.25. -/
theorem adjacent (hi : θ ≤ 15) (t : ℕ) (ht : 2 ≤ t) :
    weight 1 θ t (walk 1 θ t).1 = 0 ∧ walk 1 θ (t + 1) = (65 / 4, 65 / 4) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [walk, weight, not_lt.mpr hi]
  | succ t ht ih =>
    have idle : weight 1 θ (t + 1) (walk 1 θ (t + 1)).1 = 0 := by
      rw [ih.2]
      simp [weight, show t ≠ 0 by omega, show ¬ (65 / 4 : ℝ) < θ by linarith]
    refine ⟨idle, ?_⟩
    rw [walk]
    simp only [idle]
    rw [ih.2]
    norm_num

/-- With one day between the visits, the traveller voluntarily takes the route
every day from the fourth day on. The resulting measurements correct both estimates. -/
theorem spaced (lo : 55 / 4 < θ) (hi : θ ≤ 15) :
    (∀ t ≥ 3, (walk 2 θ t).1 < θ) ∧ Tendsto (walk 2 θ) atTop (𝓝 (10, 10)) := by
  have enters (t : ℕ) (ht : 3 ≤ t) :
      (walk 2 θ t).1 ≤ 55 / 4 ∧ (walk 2 θ t).2 ≤ 35 / 2 := by
    induction t, ht using Nat.le_induction with
    | base => norm_num [walk, weight, not_lt.mpr hi]
    | succ t ht ih =>
      rw [walk]
      have go := ih.1.trans_lt lo
      simp only [weight, go, or_true, if_true]
      constructor <;> linarith only [ih.1, ih.2]
  have go (t : ℕ) (ht : 3 ≤ t) := (enters t ht).1.trans_lt lo
  refine ⟨go, ?_⟩
  let c := fun t => weight 2 θ t (walk 2 θ t).1
  have bounds (t) : 0 ≤ c t ∧ c t ≤ 1 - 1 / 2 := by
    unfold c weight
    split <;> norm_num
  -- Only now fix the realized weights. On days with no measurement the
  -- placeholder report is multiplied by zero.
  have replay : walk 2 θ = run (1 / 2) (1 / 2) c (fun _ => 10) (20, 20) := by
    funext t
    induction t with
    | zero => rfl
    | succ t ih => rw [run, ← ih]; rfl
  rw [replay]
  apply (tracksIff (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun t => (bounds t).1) (fun t => (bounds t).2) 10).mpr _ _ _ tendsto_const_nhds
  let S := fun n => ∑ i ∈ Finset.range n, c i
  have add (t) : S (t + 1) = S t + c t := Finset.sum_range_succ c t
  apply tendsto_atTop_atTop_of_monotone (f := S)
  · exact monotone_nat_of_le_succ fun t => by rw [add]; exact le_add_of_nonneg_right (bounds t).1
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (B - S 3))
  have total (k : ℕ) : S (3 + k) = S 3 + k / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : c (3 + k) = 1 / 2 := by simp [c, weight, go (3 + k) (by omega)]
      rw [← Nat.add_assoc, add, ih, hc, Nat.cast_succ]
      linarith
  exact ⟨3 + n, by rw [total]; linarith⟩

end Dao.Analysis.Dynamics.WalkFeedback
