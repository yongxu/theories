import TiltedAxes

/-! Compute the phase gradient with the expanding coframe.
The transverse metric contributes the essential quadratic term. -/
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

theorem y_rate (i : x ∈ S.zone) (u : W) :
    (S.frame start).D u (Y S o) x = S.δ x • S.P u := by
  have r := S.P.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const o)
  have f : HasFDerivAt (Y S o) S.P.toContinuousLinearMap x := r
  rw [LocalFrame.D,f.fderiv,S.vec start i,coe_toContinuousLinearMap',map_add,map_sub,
    map_smul,S.pk,smul_zero,sub_zero,map_smul,S.proj]
  module

omit [FiniteDimensional ℝ V] in
theorem y_pair (x u : W) :
    g.tensor (S.P u) (Y S o x) = g.tensor (Y S o x) u := by
  rw [S.sym,Y,S.proj,g.tensor_symm]

include p in
theorem h_rate (i : x ∈ S.zone) (u : W) :
    (S.frame start).D u (height S o) x = -S.δ x * g.tensor (Y S o x) u := by
  have s := (y_smooth S o).contDiffAt (x := x)
  have a := S.point start (f := fun y => g.tensor (Y S o y) (Y S o y))
    ((LocalFrame.smooth_tensor p s s).differentiableAt (by simp)) u
  have b := S.point start ((h_smooth S o p).differentiable (by simp) x) u
  rw [b.unique (a.neg.div_const 2),(S.frame start).D_pair p s s,
    y_rate S o i,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,y_pair,
    g.tensor_symm (Y S o x) (S.P u),y_pair]
  ring

include p in
theorem phase_rate (i : x ∈ S.zone) (past : S.α x < 0) (u : W) :
    (S.frame start).D u (phase S o d) x = g.tensor (K S o x) u := by
  have a := S.point start (S.alpha_smooth.differentiable (by simp) x) u
  have r := S.point start (S.beta_smooth.differentiable (by simp) x) u
  have k := S.point start ((h_smooth S o p).differentiable (by simp) x) u
  have b := S.point start ((phase_smooth S o d p).differentiable (by simp) x) u
  rw [b.unique ((a.const_add d).add (r.mul k)),S.D_phase start i,S.D_radius start i,
    Sheet.speed,(off S i past.le).1,h_rate S o p i,direction]
  simp only [zero_smul,add_zero]
  linear_combination -(g.tensor (Y S o x) u) * S.cancels i

end SideWave
end
end Radar.Optics
