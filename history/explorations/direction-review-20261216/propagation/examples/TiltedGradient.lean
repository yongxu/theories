import TiltedRate

/-! The change of clock has null gradient in the old flat region.
Its covariant Hessian has rank at most one along the new ray. -/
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

include p in
theorem through {f : ℝ → ℝ} {c : ℝ} (i : x ∈ S.zone) (past : S.α x < 0)
    (r : HasDerivAt f c (phase S o d x)) (u : W) :
    (S.frame start).D u (fun y => f (phase S o d y)) x = c * g.tensor (K S o x) u := by
  have a := (phase_smooth S o d p).differentiable (by simp) x
  have b := r.comp_of_eq 0 (S.point start a u) (by simp)
  rw [← phase_rate S o d p i past u]
  exact (S.point start (r.differentiableAt.comp x a) u).unique b

theorem gradient_here (i : x ∈ S.zone) (past : S.α x < 0) :
    (gauge S o d p).grad p x = slope (phase S o d x) • K S o x := by
  apply g.nondegenerate
  intro v
  rw [← LocalFrame.Units.gradient,(S.frame start).D_congr i (fun _ j => rate_here S o d p j),
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact through S o d p i past ((d_offset _).const_add 1) v

theorem hessian_here (i : x ∈ S.zone) (past : S.α x < 0) (u : W) :
    (gauge S o d p).hess p x u =
      (change (phase S o d x) * g.tensor (K S o x) u) • K S o x := by
  have eq : (gauge S o d p).grad p =ᶠ[𝓝 x]
      (fun y => slope (phase S o d y) • K S o y) := by
    filter_upwards [S.open_zone.mem_nhds i,S.alpha_smooth.continuous.continuousAt.eventually
      (Iio_mem_nhds past)] with _ j h using gradient_here S o d p j h
  have t := LocalFrame.Units.times (S.frame start) (x := x)
    (f := fun y => slope (phase S o d y))
    (slope_smooth.comp (phase_smooth S o d p)).contDiffAt (k_smooth S o p).contDiffAt u
  rw [LocalFrame.Units.hess_apply,LocalFrame.D,eq.fderiv_eq,eq.eq_of_nhds,map_smul]
  rw [LocalFrame.D] at t
  rw [t,through S o d p i past (d_slope _)]
  linear_combination (norm := module) slope (phase S o d x) • parallel_ray S o p i past u

end SideWave
end
end Radar.Optics
