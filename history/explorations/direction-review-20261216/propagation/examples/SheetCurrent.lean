import SheetField

/-! No assumed decay exponent, temporal profile or spatial
symmetry for the strength. The polarization is fixed and transverse.
Compute both Maxwell equations on this same field. -/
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

variable (m : Potential) (q : (ℝ × V) → ℝ)

theorem L_read (x u v : W) :
    g.tensor (S.L m x u) v = S.b m x*S.α u*S.α v + S.δ x*S.H u v := by
  rw [S.L_apply,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

variable [FiniteDimensional ℝ V]

def active := trace ℝ (W) S.P

theorem M_read (x u v : W) : g.tensor (S.M m q x u) v =
    S.dq m q x u*S.pol v - q x*S.pol u*S.R m x v := by
  rw [S.M_apply,map_sub,LinearMap.sub_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,S.Z_read]
  rfl

def gradientTerm (x u : W) := S.dq m q x u + q x * S.R m x u

theorem cyclic (x u v w : W) :
    let P := Cone.change g S.k (S.arm q x) (S.L m x) (S.M m q x)
    g.tensor (P v u) w + g.tensor (P w v) u + g.tensor (P u w) v =
      S.gradientTerm m q x u*(S.α v*S.pol w - S.α w*S.pol v) +
      S.gradientTerm m q x v*(S.α w*S.pol u - S.α u*S.pol w) +
      S.gradientTerm m q x w*(S.α u*S.pol v - S.α v*S.pol u) := by
  dsimp only
  simp only [Cone.variation,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,S.L_read,S.M_read,arm,gradientTerm,
    S.h_sym v u,S.h_sym w u,S.h_sym w v]
  simp only [α,pol]
  ring

theorem trace_L (x : W) : trace ℝ (W) (S.L m x) = S.δ x * S.active := by
  rw [L,map_add,map_smul,map_smul,trace_smulRight,S.kk,smul_zero,zero_add,smul_eq_mul,active]

theorem trace_M (x : W) : trace ℝ (W) (S.M m q x) = S.dq m q x S.a := by
  rw [M,map_sub,map_smul,trace_smulRight,trace_smulRight,Z]
  simp [S.al,S.ak]

theorem current (x v : W) :
    trace ℝ (W) (Cone.change g S.k (S.arm q x) (S.L m x) (S.M m q x) v) =
      S.gradientTerm m q x S.a * S.α v +
        ((2-S.active)*q x*S.δ x - S.gradientTerm m q x S.k)*S.pol v := by
  have la : S.L m x (S.arm q x) = (q x*S.δ x) • S.a := by
    rw [arm,map_smul,S.L_apply,S.ka,S.pa,mul_zero,zero_smul,zero_add,smul_smul]
  have mk : S.M m q x S.k = S.dq m q x S.k • S.a := by
    rw [S.M_apply,S.ak,mul_zero,zero_smul,sub_zero]
  rw [Cone.divergence,la,mk,S.trace_L,S.trace_M]
  simp only [arm,map_smul,LinearMap.smul_apply,smul_eq_mul,g.tensor_symm v S.a,
    gradientTerm,S.R_apply,S.ka,S.la,S.kk,S.lk]
  simp only [pol,α]
  ring

end Sheet
end
end Radar.Optics
