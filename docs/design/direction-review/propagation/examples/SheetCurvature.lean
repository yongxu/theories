import SheetConnection

/-! Curvature in the full frame, including the noncommuting-frame
correction. Differentiate the three scalar coefficients before doing
any contraction. -/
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

def twist (v w : W) := S.α v • S.turn w
def up (v w : W) := S.α w • S.P v - S.H v w • S.k
def down (v w : W) := S.β w • S.P v - S.H v w • S.l

theorem split (x v w : W) :
    S.Ω m x v w = S.b m x • S.twist v w + S.c m x • S.up v w + S.δ x • S.down v w := by
  rw [Ω,up,down,Z,S.R_apply,twist]
  module

variable [FiniteDimensional ℝ V]

def curvature (x u v w : W) :=
  (S.frame m).D u (fun y => S.Ω m y v w) x -
    (S.frame m).D v (fun y => S.Ω m y u w) x +
    S.Ω m x u (S.Ω m x v w) - S.Ω m x v (S.Ω m x u w) -
    S.Ω m x ((S.frame m).bracket x u v) w

theorem D_omega (h : x ∈ S.zone) (u v w : W) :
    (S.frame m).D u (fun y => S.Ω m y v w) x =
      S.slope m x u • S.twist v w + S.Γ m x u • S.up v w + S.Δ m x u • S.down v w := by
  have a := (S.c_smooth m h).differentiableAt (by simp)
  have b := (S.delta_smooth h).differentiableAt (by simp)
  have c := (S.b_smooth m h).differentiableAt (by simp)
  have i := (((c.hasFDerivAt.smul_const (S.twist v w)).add (a.hasFDerivAt.smul_const (S.up v w))).add
    (b.hasFDerivAt.smul_const (S.down v w)))
  have e : (fun y => S.Ω m y v w) = (fun y => S.b m y • S.twist v w) +
      (fun y => S.c m y • S.up v w) + (fun y => S.δ y • S.down v w) :=
    funext fun y => S.split m y v w
  rw [e,LocalFrame.D,i.fderiv,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply,← LocalFrame.D,← LocalFrame.D,← LocalFrame.D,
    S.D_b m h,S.D_c m h,S.D_delta m h,Δ]

theorem correction (h : x ∈ S.zone) (u v w : W) :
    S.Ω m x ((S.frame m).bracket x u v) w =
      S.R m x w • (S.R m x v • S.P u - S.R m x u • S.P v) -
      (S.R m x v * S.H u w - S.R m x u * S.H v w) • S.Z m x := by
  rw [Ω,S.bracket m h]
  simp only [map_add,map_sub,map_smul,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    S.kk,S.kP,S.pk,S.proj,S.h_k,S.h_P,smul_eq_mul]
  module

end Sheet
end
end Radar.Optics
