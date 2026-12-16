import TiltedSeam

/-! At any event reached by the second pulse, every matched
timelike observer sees a nonzero energy instead of zero.
Both observers can choose the same frame components. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem intensity_pos {s : ℝ} (h : s < 0) : 0 < intensity s :=
  mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (offset_nonneg _)))
    (expNegInvGlue.pos_of_pos (mul_pos zero_lt_two (neg_pos.mpr h)))

omit [FiniteDimensional ℝ V] in
theorem k_live (x : W) : K S o x ≠ 0 := by
  have t := leg S o x
  intro a
  simp [a] at t

omit [FiniteDimensional ℝ V] in
theorem sees (x : W) (f : Future v) (t : g.tensor v v = 1) :
    g.tensor (K S o x) v ≠ 0 := by
  intro h
  exact (normal S o x).not_lt (g.oriented.index_one f (t.symm ▸ zero_lt_one : 0 < g.tensor v v)
    ((g.tensor_symm _ _).trans h) (k_live S o x))

theorem different (i : x ∈ S.zone) (past : S.α x < 0) (hit : phase S o d x < 0)
    (f : Future v) (t : g.tensor v v = 1) :
    let C := (gauge S o d p).compare
    C.factor g x < 1 ∧ (∃ c : ℝ, 0 < c ∧ v = c • C.matrix x v) ∧
      S.matter (S.strength glow) x v v = 0 ∧ 0 < stress g (total S o d x) v v := by
  have a := tilted S o d p i hit
  have r := (gauge S o d p).pos x
  have z : ((gauge S o d p).rate x)⁻¹ < 1 := by
    simpa using (inv_lt_inv₀ r one_pos).mpr a
  dsimp only
  rw [LocalFrame.Units.factor,S.matter_eq,(off S i past.le).2.2,(early S o d i past).eq_of_nhds,
    energy]
  simp only [LinearMap.smul_apply,smul_eq_mul,flux_apply]
  refine ⟨?_,⟨_,r,?_⟩,by simp,?_⟩
  · simpa using pow_lt_pow_left₀ z (inv_pos.mpr r).le (by decide : 2 ≠ 0)
  · rw [LocalFrame.Units.change,smul_smul,mul_inv_cancel₀ r.ne',one_smul]
  rw [← sq]
  exact mul_pos (pow_pos (intensity_pos hit) 2) (sq_pos_of_ne_zero (sees S o x f t))

end SideWave
end
end Radar.Optics
