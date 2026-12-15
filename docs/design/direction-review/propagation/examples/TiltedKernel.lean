import TiltedOriginal
import TiltedComplete
import TiltedAim

/-! In the flat past of the first solution the second has points
where Ricci is nonzero but annihilates every curvature image.
No event of the first solution can supply that reading. -/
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

theorem flat_old (n : S.active = 2) (i : x ∈ S.zone) (neg : S.α x ≤ 0) (u v w : W) :
    (S.frame start).riem p x u v w = 0 := by
  obtain ⟨a,b,l⟩ := off S i neg
  have j := ((S.light_iff start n _ _ _).mp ((solution S n).source i)).1
  apply g.nondegenerate
  intro z
  rw [S.match_riem start p i,S.tidal_reading start i,axial S i,zero_mass neg]
  simp only [S.Q_read,S.read_zero,Sheet.weight,Sheet.cross,j,Sheet.c,l,a,b,map_zero,
    LinearMap.zero_apply]
  ring

theorem annihilates (n : S.active = 2) (i : x ∈ S.zone) (neg : S.α x < 0)
    (u v w : W) : g.tensor (K S o x) ((gauge S o d p).frame.riem p x u v w) = 0 := by
  rw [(gauge S o d p).curvature p i,flat_old S p n i neg.le,hessian_here S o d p i neg,
    hessian_here S o d p i neg,gradient_here S o d p i neg]
  simp only [map_add,map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul,map_zero,normal]
  ring

theorem added_test (n : S.active = 2) (i : x ∈ S.zone) (neg : S.α x < 0)
    (hit : phase S o d x < 0) :
    (gauge S o d p).frame.ImageInKernel p x := by
  refine ⟨⟨S.l,S.l,?_⟩,?_⟩
  · rw [ricci_early S o d p n i neg,leg,mul_one,mul_one]
    exact (mul_pos zero_lt_two (pow_pos (intensity_pos hit) 2)).ne'
  intro u v w z
  rw [ricci_early S o d p n i neg,annihilates S o d p n i neg,mul_zero,zero_mul]

end SideWave
end
end Radar.Optics
