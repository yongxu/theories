import SheetSample

/-! An additional reading along the original radial arm is
available to the transversely boosted observer. It checks a
curvature component which the four-reading fit had supplied. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {S} {b : ℝ × V} (s : S.Rider v) (d : S.Second b)
include s d

omit [FiniteDimensional ℝ V] in
theorem Rider.tilt_gauge (one : S.k.1 = 1) : gauge g (boost v b) (S.turn v) := by
  have a := (s.gauges d one).2.2.2.1
  refine ⟨a.1,a.2.1,s.direction.2.2.1,?_⟩
  have z : g.tensor (S.turn v) b = 0 := by rw [S.turn_read,d.first,d.last];ring
  simp [boost,s.direction.2.2.2,z]

theorem Rider.tilt_axis (i : x ∈ S.zone) :
    S.tide m x (boost v b) (S.turn v) =
    25/16 * S.bb m x + 9/16*(S.J m x*S.α v^2-S.cross m x) := by
  obtain ⟨_,a,c,h,_⟩ := s.rates d
  obtain ⟨r,t,_,_⟩ := s.direction
  have e (w) : S.H (S.turn v) w = 0 := by
    simp only [S.turn_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      S.h_k,S.h_l,smul_zero,sub_zero]
  have u : S.H (boost v b) (boost v b) = -9/16 := by
    have k : g.tensor b v = 0 := (g.tensor_symm _ _).trans (s.side d)
    rw [S.h_apply,h]
    simp only [boost,map_smul,map_add,LinearMap.smul_apply,smul_eq_mul,k,d.unit]
    norm_num
  have f : S.β v*(5/4*S.α v) - -S.α v*(5/4*S.β v) = 5/4 := by linarith only [s.balance]
  have j : 5/4*S.β v * -S.α v - 5/4*S.α v*S.β v = -5/4 := by linarith only [s.balance]
  rw [Sheet.tide,S.tidal_reading m i,r,t,a,c,f,j,S.h_sym (boost v b) (S.turn v),e,e,u,
    S.Q_read m x (S.turn v) (S.turn v),r,t]
  linear_combination (-9/16*S.cross m x) * s.balance

theorem Rider.crosscheck (i : x ∈ S.zone) :
    (S.tide m x (boost v b) (S.turn v) - S.tide m x (boost v b) S.a) -
    (S.tide m x v (S.turn v) - S.tide m x v S.a) =
      9/16 * (S.device d).difference (S.curvature m x) := by
  rw [s.tilt_axis m d i,s.tilt_tide m d i,s.axis_tide m i,s.tide m i,
    sectionValue,S.across m d i,S.difference m d i]
  ring

end Sheet
end
end Radar.Optics
