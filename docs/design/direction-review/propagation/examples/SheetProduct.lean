import SheetConnection

/-! Evaluate the quadratic connection term using its null and
transverse components. All formulas allow additional flat axes. -/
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

variable (m : Potential)

theorem α_omega (x v w : W) :
    S.α (S.Ω m x v w) = -(S.b m x * S.α v * S.α w) - S.δ x * S.H v w := by
  simp only [Ω,S.turn_apply,Z,map_add,map_sub,map_smul,smul_eq_mul,S.kk,S.kl,S.kP]
  ring

theorem β_omega (x v w : W) :
    S.β (S.Ω m x v w) = S.b m x * S.α v * S.β w - S.c m x * S.H v w := by
  simp only [Ω,S.turn_apply,Z,map_add,map_sub,map_smul,smul_eq_mul,S.lk,S.ll,S.lP]
  ring

theorem H_omega (x u v w : W) :
    S.H u (S.Ω m x v w) = S.R m x w * S.H u v := by
  rw [S.h_sym u,Ω,S.turn_apply,Z]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,S.h_k,S.h_l,S.h_P,S.h_sym v u,smul_eq_mul]
  ring

theorem omega_product (x u v w : W) :
    S.Ω m x u (S.Ω m x v w) =
      (S.b m x * S.α u) •
        ((S.b m x * S.α v) • S.axis w + S.H v w • (S.δ x • S.l - S.c m x • S.k)) +
      (S.b m x * S.α v * (S.δ x * S.β w - S.c m x * S.α w)
        - 2*S.δ x*S.c m x*S.H v w) • S.P u - (S.R m x w * S.H u v) • S.Z m x := by
  rw [Ω,S.turn_apply,S.R_apply _ _ (S.Ω _ _ _ _),S.H_omega,S.α_omega,S.β_omega,S.axis_apply]
  module

end Sheet
end
end Radar.Optics
