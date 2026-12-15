import TiltedReading

/-! Choose the transverse offset for a given earlier event.
At that event the added light crosses the marked direction. Its
null energy contraction along the old ray is strictly positive. -/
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
theorem off_center (x : W) (t : ℝ) :
    height S (x - t • S.a) x = t^2/2 := by
  rw [height,Y,sub_sub_cancel,map_smul,S.pa,map_smul g.tensor,LinearMap.smul_apply,map_smul,
    show g.tensor S.a S.a = -1 from S.aa,smul_eq_mul,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ V] in
theorem aim (i : x ∈ S.zone) (before : S.α x < -d) :
    ∃ o, 0 < height S o x ∧ phase S o d x < 0 := by
  have a : 0 < -(d + S.α x) := by linarith
  have c := div_pos a (show 0 < S.β x from i)
  refine ⟨x - Real.sqrt (-(d + S.α x) / S.β x) • S.a,?_⟩
  rw [phase,off_center,Real.sq_sqrt c.le]
  refine ⟨half_pos c,?_⟩
  rw [← mul_div_assoc,mul_div_cancel₀ _ (show 0 < S.β x from i).ne']
  linarith

theorem crosses (i : x ∈ S.zone) (past : S.α x < 0) (hit : phase S o d x < 0)
    (tilt : 0 < height S o x) : 0 < stress g (total S o d x) S.k S.k := by
  rw [(early S o d i past).eq_of_nhds,energy,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,flux_apply,g.tensor_symm _ S.k]
  have t : 0 < g.tensor S.k (K S o x) := (split S o x).symm ▸ tilt
  exact mul_pos (pow_pos (intensity_pos hit) 2) (mul_pos t t)

end SideWave
end
end Radar.Optics
