import TiltedEnergy

/-! Both fields have smooth local components on the entire region,
including the nonanalytic fronts. -/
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

include p
omit [FiniteDimensional ℝ V] in
theorem components {k a : (ℝ × V) → (ℝ × V)}
    (b : ContDiffAt ℝ ∞ k x) (c : ContDiffAt ℝ ∞ a x) (v : W) :
    ContDiffAt ℝ ∞ (fun y => wave g k a y v) x := by
  have j : ContDiffAt ℝ ∞ (fun _ : W => v) x := contDiffAt_const
  exact ((LocalFrame.smooth_tensor p b j).smul c).sub ((LocalFrame.smooth_tensor p c j).smul b)

theorem smooth_fields (i : x ∈ S.zone) (v : W) :
    ContDiffAt ℝ ∞ (fun y => S.emitter (S.strength glow) y v) x ∧
    ContDiffAt ℝ ∞ (fun y => total S o d y v) x := by
  have a : ContDiffAt ℝ ∞ (S.arm (S.strength glow)) x :=
    ((smooth.comp S.alpha_smooth).contDiffAt.mul (S.delta_smooth i)).smul contDiffAt_const
  have e := components p (k := fun _ => S.k) contDiffAt_const a v
  have b : ContDiffAt ℝ ∞ (arm S o d) x :=
    (magnitude_smooth S o d p).contDiffAt.smul (e_smooth S o).contDiffAt
  exact ⟨e,e.add (components p (k_smooth S o p).contDiffAt b v)⟩

end SideWave
end
end Radar.Optics
