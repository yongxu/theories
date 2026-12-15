import SheetLocal
import SheetSpeeds

/-! Tidal accelerations in the common rest frame and in the two
boosted frames, without using any field equation. -/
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

def tide (x v u : W) := g.tensor (S.curvature m x v u v) u

theorem arm_tide (i : x ∈ S.zone) (h : S.pol v = 0) :
    S.tide m x v S.a =
    S.J m x*S.α v^2 + 2*S.α v*S.β v*S.cross m x - 2*S.weight m x*S.H v v := by
  simp only [tide,S.tidal_reading m i,S.read_zero,S.Q_read,S.ka,S.la,S.h_sym v S.a,S.h_a,
    S.aa,h]
  ring

variable {S} {b : ℝ × V} (s : S.Rider v)
include s

theorem Rider.axis_tide (i : x ∈ S.zone) :
    S.tide m x v (S.turn v) = S.bb m x := by
  obtain ⟨a,t,_,_⟩ := s.direction
  have r (w) : S.H v w = 0 := by rw [S.h_apply,s.screen,map_zero,LinearMap.zero_apply]
  have e (w) : S.H (S.turn v) w = 0 := by
    simp only [S.turn_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,S.h_k,S.h_l,
      smul_zero,sub_zero]
  have f : S.β v*S.α v - -S.α v*S.β v = 1 := by linarith only [s.balance]
  have j : S.β v * -S.α v - S.α v*S.β v = -1 := by linarith only [s.balance]
  rw [tide,S.tidal_reading m i,a,t,f,j]
  simp [r,e]

theorem Rider.tide (i : x ∈ S.zone) :
    S.tide m x v S.a = S.J m x*S.α v^2 + S.cross m x := by
  rw [S.arm_tide m i s.polar,s.balance,S.h_apply,s.screen]
  simp

theorem Rider.tilt_tide (d : S.Second b) (i : x ∈ S.zone) :
    S.tide m x (boost v b) S.a =
    25/16 * S.tide m x v S.a - 9/16 * S.sectionValue m d x := by
  obtain ⟨_,a,z,h,w⟩ := s.rates d
  have r : g.tensor b v = 0 := (g.tensor_symm _ _).trans (s.side d)
  have t : S.H (boost v b) (boost v b) = -9/16 := by
    rw [S.h_apply,h]
    simp only [boost,map_smul,map_add,LinearMap.smul_apply,smul_eq_mul,r,d.unit]
    norm_num
  rw [S.arm_tide m i w,t,a,z,sectionValue,S.across m d i,s.tide m i]
  linear_combination (25/16 * S.cross m x) * s.balance

theorem Rider.boost_tide (d : S.Second b) (i : x ∈ S.zone) :
    S.tide m x (boost v (S.turn v)) S.a =
    S.J m x*S.α v^2/4 + S.cross m x := by
  rw [s.front.tide m i,(s.rates d).1]
  ring

end Sheet
end
end Radar.Optics
