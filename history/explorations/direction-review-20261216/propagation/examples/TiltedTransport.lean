import Electrovac
import TiltedMode
import TiltedEnergy

/-! The same rescaling that creates the energy term also changes
parallel transport. Use this actual connection for Maxwell. -/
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

theorem ray_cov (i : x ∈ S.zone) (past : S.α x < 0) :
    let A := gauge S o d p
    Cov A.frame (axesAt A.frame p x) x (K S o)
      (rayRate g (K S o x) (slope (phase S o d x))) := by
  refine ⟨(k_smooth S o p).differentiable (by simp) _,fun u => ?_⟩
  rw [axesAt,LocalFrame.Units.D_scale,(gauge S o d p).omega p i,
    gradient_here S o d p i past,g.tensor_symm u (K S o x),map_smul,
    LinearMap.smul_apply,normal,smul_zero,zero_smul,sub_zero,rayRate,
    LinearMap.smul_apply,smulRight_apply]
  linear_combination (norm := module) -((gauge S o d p).rate x) • parallel_ray S o p i past u

theorem e_rate (i : x ∈ S.zone) (past : S.α x < 0) (u : W) :
    let A := gauge S o d p
    A.frame.D u (E S o) x + A.frame.omega p x u (E S o x) =
      (slope (phase S o d x) * g.tensor (E S o x) u) • K S o x := by
  dsimp only
  rw [LocalFrame.Units.D_scale,(gauge S o d p).omega p i,
    gradient_here S o d p i past,g.tensor_symm u (E S o x),map_smul,LinearMap.smul_apply,
    (beam S o x).2.1,smul_zero,zero_smul,sub_zero]
  linear_combination (norm := module) (gauge S o d p).rate x • parallel_arm S o p i past u

def driven (x : W) := (gauge S o d p).rate x * deriv intensity (phase S o d x)

theorem amp_rate (i : x ∈ S.zone) (past : S.α x < 0) (u : W) :
    (gauge S o d p).frame.D u (magnitude S o d) x =
    driven S o d p x * g.tensor (K S o x) u := by
  have h := (intensity_smooth.differentiable (by simp) (phase S o d x)).hasDerivAt
  unfold magnitude
  rw [LocalFrame.Units.D_scale,through S o d p i past h,driven,smul_eq_mul,mul_assoc]

end SideWave
end
end Radar.Optics
