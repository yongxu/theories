import ClockObstruction

/-! Every realizable family projects to affinely independent
spatial positions in every inertial frame. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

variable [Fintype I]
include g

theorem Splits.zero (h : Splits Flat p) {a : I → ℝ}
    (eq : ∑ i, a i • row (p i) = 0) (t : 0 ≤ ∑ i, a i * (p i).1)
    (i : I) : a i = 0 := by
  by_contra bad
  have b := balanced eq
  have u : ∃ j, 0 < a j := by
    by_contra! e
    have z : 0 < ∑ j, -a j := Finset.sum_pos'
      (fun j _ => neg_nonneg.mpr (e j))
      ⟨i,Finset.mem_univ _,neg_pos.mpr ((e i).lt_of_ne bad)⟩
    simp [b] at z
  have v : ∃ k, ¬ 0 < a k := by
    by_contra! e
    exact b.not_gt (Finset.sum_pos' (fun j _ => (e j).le) ⟨i,Finset.mem_univ _,e i⟩)
  obtain ⟨_,_,d⟩ := h.opposite g {j | 0 < a j} u v
  exact d.blocks eq t u

theorem Splits.independent (h : Splits Flat p) :
    LinearIndependent ℝ (fun i => row (p i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a e i
  rcases le_total 0 (∑ j, a j * (p j).1) with r|r
  · exact h.zero g e r i
  apply neg_eq_zero.mp
  exact h.zero g (a := fun j => -a j) (by simp only [neg_smul,Finset.sum_neg_distrib,e,neg_zero])
    (by simpa only [neg_mul,Finset.sum_neg_distrib,neg_nonneg] using r) i

theorem Splits.bound [FiniteDimensional ℝ V] (h : Splits Flat p) :
    Fintype.card I ≤ finrank ℝ V + 1 := by
  have r := (h.independent g).fintype_card_le_finrank
  simpa [finrank_prod,add_comm] using r

end
end Radar.CausalCuts
