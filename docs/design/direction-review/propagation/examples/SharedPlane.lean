import TidalLimit

/-! The two observers can calibrate against a common sectional
curvature without sharing instruments. Each uses the spatial arm
in the plane of their relative motion. -/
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
theorem Rider.parallel_gauges (one : S.k.1 = 1) :
    gauge g v b ∧ gauge g (boost v b) (boost b v) := by
  have h := (s.gauges d one).2.2.2.1
  have r : g.tensor b v = 0 := (g.tensor_symm _ _).trans (s.side d)
  refine ⟨⟨s.unit,S.positive_time one s.unit s.forward,d.unit,r⟩,h.1,h.2.1,?_,?_⟩ <;>
    simp only [boost,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
      r,s.unit,d.unit,s.side d] <;> norm_num

theorem Rider.in_plane (i : x ∈ S.zone) (p q r t : ℝ) :
    S.tide m x (p • v + q • b) (r • v + t • b) = (p*t-q*r)^2*S.tide m x v S.a := by
  have h (y) : S.H v y = 0 := by rw [S.h_apply,s.screen,map_zero,LinearMap.zero_apply]
  have k : S.H b v = 0 := by rw [S.h_sym,h]
  have u : S.H b b = -1 := by rw [S.h_apply,d.onPlane,d.unit]
  rw [Sheet.tide,S.tidal_reading m i,s.tide m i]
  simp only [S.read_zero,S.Q_read]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    h,k,u,d.first,d.last]
  linear_combination ((p*t-q*r)^2*S.cross m x) * s.balance

theorem Rider.reference (i : x ∈ S.zone) :
    S.tide m x v b = S.tide m x v S.a ∧
    S.tide m x (boost v b) (boost b v) = S.tide m x v S.a := by
  constructor
  · simpa using s.in_plane m d i 1 0 0 1
  rw [boost,boost,add_comm ((5/4:ℝ) • b),s.in_plane m d i]
  norm_num

end Sheet
end
end Radar.Optics
