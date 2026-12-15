import TiltedTransport

/-! The varying polarization and the derivative of the amplitude
combine to give a genuine source-free field in the new geometry. -/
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

theorem arm_cov (i : x ∈ S.zone) (past : S.α x < 0) :
    let A := gauge S o d p
    Cov A.frame (axesAt A.frame p x) x (arm S o d)
      (armRate g (K S o x) (E S o x) (driven S o d p x)
        (magnitude S o d x * slope (phase S o d x))) := by
  have a := (magnitude_smooth S o d p).contDiffAt (x := x)
  have b := (e_smooth S o).contDiffAt (x := x)
  refine ⟨(a.smul b).differentiableAt (by simp),fun u => ?_⟩
  unfold arm
  rw [axesAt,LocalFrame.Units.times _ a b,amp_rate S o d p i past,
    map_smul,armRate,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smulRight_apply,smulRight_apply]
  linear_combination (norm := module) -(magnitude S o d x) • e_rate S o d p i past u

theorem early_vacuum (i : x ∈ S.zone) (past : S.α x < 0) :
    let A := gauge S o d p
    Vacuum A.frame (axesAt A.frame p x) g x (addedField S o d) := by
  dsimp only [addedField]
  rw [vacuum_iff (determined p _ _) (ray_cov S o d p i past) (arm_cov S o d p i past)]
  exact no_current (beam S o x) _ _ _ _

end SideWave
end
end Radar.Optics
