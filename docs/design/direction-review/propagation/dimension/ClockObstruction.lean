import SignedClock

/-! The two testing events need not be time ordered. Their failure
to be ordered in coordinate time already enforces the required sign. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

variable [Fintype I] {g} {a : I → ℝ} {y z : ℝ × V}

theorem Opposite.duration (h : Opposite g p {i | 0 < a i} y z)
    (b : ∑ i, a i = 0) (t : 0 ≤ ∑ i, a i * (p i).1) :
    0 ≤ (y.1-z.1) * ∑ i, a i * (p i).1 := by
  rcases le_total z.1 y.1 with r|r
  · exact mul_nonneg (sub_nonneg.mpr r) t
  have e : (∑ i, a i * ((p i).1-z.1)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases k : 0 < a i
    · exact mul_nonpos_of_nonneg_of_nonpos k.le (sub_nonpos.mpr ((h.later i k).trans r))
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt k) (sub_nonneg.mpr (h.earlier i k))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,b,zero_mul,sub_zero] at e
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr r) e

theorem Opposite.blocks (h : Opposite g p {i | 0 < a i} y z)
    (eq : ∑ i, a i • row (p i) = 0) (t : 0 ≤ ∑ i, a i * (p i).1)
    (live : ∃ i, 0 < a i) : False := by
  have pos (i : I) (r : 0 < a i) : 0 < a i * contrast g y z (p i) :=
    mul_pos r (h.pos i r)
  have q : 0 < ∑ i, a i * contrast g y z (p i) := by
    obtain ⟨k,d⟩ := live
    refine Finset.sum_pos' ?_ ⟨k,Finset.mem_univ _,pos k d⟩
    intro i _
    by_cases r : 0 < a i
    · exact (pos i r).le
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt r) (h.neg i r).le
  rw [cancelled g eq,mul_assoc] at q
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0)
    (h.duration (balanced eq) t))) q

end
end Radar.CausalCuts
