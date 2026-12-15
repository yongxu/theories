import InducedScreen
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Bound the missing number of directions by measuring trace
on a projected space. Choose an orthonormal basis only inside the
proof. The direction bound itself mentions no dimension. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

open LinearMap

abbrev spaceProduct (g : Metric V) : InnerProductSpace ℝ V where
  inner x y := g.dot x y
  norm_sq_eq_re_inner x := (g.square x).symm
  conj_inner_symm x y := g.sym y x
  add_left x y z := by rw [map_add]; rfl
  smul_left x y r := by rw [map_smul]; rfl

variable [FiniteDimensional ℝ V]

theorem add_up (g : Metric V) :
    ∃ f : Fin (Module.finrank ℝ V) → V,
      (∀ A : End V, trace ℝ V A = ∑ i, g.dot (f i) (A (f i))) := by
  letI := g.spaceProduct
  exact ⟨stdOrthonormalBasis ℝ V,fun A => trace_eq_sum_inner A (stdOrthonormalBasis ℝ V)⟩

theorem count_others {E U : End V}
    (proj : E.comp E = E) (sym : ∀ y z, g.dot y (E z) = g.dot (E y) z)
    (value : trace ℝ V (U.comp E) = 1)
    (close : ∀ y, E y ≠ 0 → g.dot (E y) (E y) < 2*g.dot (E y) (U (E y))) :
    0 < trace ℝ V E ∧ trace ℝ V E < 2 := by
  obtain ⟨f,h⟩ := g.add_up
  have one : ∑ i, g.dot (E (f i)) (U (E (f i))) = 1 := by
    have q := h (E.comp (U.comp E))
    rw [trace_comp_comm',comp_assoc,proj] at q
    simpa only [comp_apply,sym _ (U _),value] using q.symm
  have k : ∃ i, E (f i) ≠ 0 := by
    by_contra! bad
    simp [bad] at one
  have total : trace ℝ V E = ∑ i, g.dot (E (f i)) (E (f i)) := by
    have q := h (E.comp E)
    simp only [comp_apply,sym _ (E _)] at q
    rwa [proj] at q
  rw [total]
  obtain ⟨i,hi⟩ := k
  constructor
  · simp only [g.square]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,
      pow_pos (norm_pos_iff.mpr hi) 2⟩
  · calc
      _ < ∑ i, 2*g.dot (E (f i)) (U (E (f i))) := by
        apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ _,close _ hi⟩
        intro j _
        by_cases t : E (f j) = 0
        · simp [t]
        exact (close _ t).le
      _ = 2 := by rw [← Finset.mul_sum,one,mul_one]

end
end Radar.Metric
