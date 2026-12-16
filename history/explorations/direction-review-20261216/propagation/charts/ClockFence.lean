import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! A local differential speed limit controls a whole leg whenever
its time budget is smaller than the distance to the boundary. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fence {c v : ℝ → U} {b d : ℝ → ℝ} {R : ℝ}
    (r : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt c (v t) t)
    (s : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt b (d t) t)
    (h : ‖c 0‖ ≤ b 0) (small : b 1 < R)
    (mx : ∀ t ∈ Icc (0:ℝ) 1, b t ≤ b 1)
    (speed : ∀ t ∈ Icc (0:ℝ) 1, ‖c t‖ < R → ‖v t‖ ≤ d t) :
    ‖c 1‖ ≤ b 1 := by
  by_contra! bad
  obtain ⟨q,hq,w⟩ := exists_between (lt_min small bad)
  let B := fun t => b t + t * (q - b 1)
  have m (t) (i : t ∈ Icc (0:ℝ) 1) : HasDerivAt B (d t + (q - b 1)) t := by
    simpa using (s t i).add ((hasDerivAt_id' t).mul_const (q - b 1))
  have upper (t) (i : t ∈ Icc (0:ℝ) 1) : B t ≤ q := by
    unfold B
    nlinarith [mx t i,i.2]
  have z := image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (fun t i => (r t i).continuousAt.continuousWithinAt)
    (f' := v) (fun t i => (r t (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (B := B) (B' := fun t => d t + (q - b 1)) (by simpa [B] using h)
    (fun t i => (m t i).continuousAt.continuousWithinAt)
    (fun t i => (m t (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (fun t i e => by
      have j := Ico_subset_Icc_self i
      have a := speed t j (e.le.trans_lt ((upper t j).trans_lt (lt_min_iff.mp w).1))
      exact a.trans_lt (lt_add_of_pos_right _ (sub_pos.mpr hq)))
    (right_mem_Icc.mpr zero_le_one)
  exact (lt_min_iff.mp w).2.not_ge (z.trans (upper _ (right_mem_Icc.mpr zero_le_one)))

end
end Radar.LocalFrame
