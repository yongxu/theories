import SheetCurvature
import SheetProduct

/-! Write the curvature operator as a sum of a projection
and rank-one terms for contraction without an ambient basis. -/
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

def weight (x : W) := S.c m x * S.δ x
def cross (x : W) := S.b m x * S.δ x
def Q (x : W) := S.J m x • S.α.smulRight S.k + S.cross m x • S.axis
def Q₀ (x : W) := S.Q m x - (2*S.weight m x) • S.P

omit [FiniteDimensional ℝ V] in
theorem Q_apply (x v : W) :
    S.Q m x v = (S.J m x * S.α v) • S.k + S.cross m x • S.axis v := by
  rw [← smul_smul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem Q_read (x v w : W) :
    g.tensor (S.Q m x v) w =
      S.J m x * S.α v * S.α w + S.cross m x * (S.β v*S.α w + S.α v*S.β w) := by
  simp only [S.Q_apply,S.axis_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem read_zero (x v w : W) :
    g.tensor (S.Q₀ m x v) w = S.J m x * S.α v * S.α w +
      S.cross m x * (S.β v*S.α w + S.α v*S.β w) - 2*S.weight m x*S.H v w := by
  rw [Q₀,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,S.Q_read,
    map_smul,LinearMap.smul_apply,smul_eq_mul,S.h_apply]

def radial (x v w : W) : Op :=
  (-S.bb m x) • (S.β v • S.α - S.α v • S.β).smulRight (S.turn w) +
  g.tensor (S.Q₀ m x v) w • S.P - ((g.tensor w).comp (S.Q₀ m x)).smulRight (S.P v) +
  S.H v w • S.Q m x - (S.H w).smulRight (S.Q m x v)

theorem curvature_eq (h : x ∈ S.zone) (u v w : W) :
    S.curvature m x u v w = S.radial m x v w u := by
  rw [curvature,S.D_omega m h,S.D_omega m h,S.omega_product,S.omega_product,
    S.correction m h,radial]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,comp_apply,
    smulRight_apply,smul_eq_mul,g.tensor_symm w (S.Q₀ m x u),S.read_zero,S.Q_apply,
    S.h_sym w u,S.h_sym v u,twist,up,down,Γ,Δ,Z,slope,speed,S.R_apply,S.axis_apply,S.turn_apply,weight,cross]
  module

end Sheet
end
end Radar.Optics
