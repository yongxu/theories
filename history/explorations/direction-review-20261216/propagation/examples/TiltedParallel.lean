import TiltedPhase

/-! The two vectors are parallel in the dark part of the original
solution. Their components in the moving frame are not constant. -/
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

theorem flat_connection (i : x ∈ S.zone) (past : S.α x < 0) (u v : W) :
    (S.frame start).omega p x u v =
      (S.δ x * S.β v) • S.P u - S.H u v • (S.δ x • S.l) := by
  obtain ⟨a,b,_⟩ := off S i past.le
  rw [S.match_omega start p i,Sheet.Ω,S.R_apply,Sheet.Z,Sheet.c,a,b]
  simp

theorem parallel_ray (i : x ∈ S.zone) (past : S.α x < 0) (u : W) :
    (S.frame start).D u (K S o) x +
      (S.frame start).omega p x u (K S o x) = 0 := by
  have a := S.point start ((h_smooth S o p).differentiable (by simp) x) u
  have b := S.point start ((y_smooth S o).differentiable (by simp) x) u
  have z := S.point start ((k_smooth S o p).differentiable (by simp) x) u
  have r : S.H u (K S o x) = -g.tensor (Y S o x) u := by
    rw [S.h_sym,S.h_apply,K,map_sub,map_add,map_smul,S.pk,S.pl,smul_zero,add_zero,
      Y,S.proj,zero_sub,map_neg,LinearMap.neg_apply]
  rw [z.unique (((a.smul_const S.l).const_add S.k).sub b),h_rate S o p i,
    y_rate S o i,flat_connection S p i past,beta,r]
  module

theorem parallel_arm (i : x ∈ S.zone) (past : S.α x < 0) (u : W) :
    (S.frame start).D u (E S o) x +
      (S.frame start).omega p x u (E S o x) = 0 := by
  have d := (S.pol.toContinuousLinearMap.contDiff.comp (y_smooth S o)).differentiable (by simp) x
  have a := S.point start (f := fun y => g.tensor S.a (Y S o y)) d u
  have z := S.point start ((e_smooth S o).differentiable (by simp) x) u
  have b : S.β (E S o x) = 0 := by simp [E,S.la,S.ll]
  have r : S.H u (E S o x) = S.pol u := by
    rw [S.h_sym,E,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      S.h_a,S.h_l,smul_zero,add_zero]
  rw [z.unique ((a.smul_const S.l).const_add S.a),(S.frame start).D_tensor p
    (y_smooth S o).contDiffAt, y_rate S o i,flat_connection S p i past,b,r,map_smul,
    smul_eq_mul]
  change (S.δ x * S.pol (S.P u)) • S.l + _ = _
  rw [S.aP]
  module

end SideWave
end
end Radar.Optics
