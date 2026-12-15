import Trajectory
import CurvatureChange
import BeamStress
import FluxInput

/-! Carry the electromagnetic two-form along with the clock.
Preserving the energy measurement is a conclusion. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)
open Maxwell LinearMap
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)

def SameField (g : Metric V) (A : U → (Op)) (B : Z → (Op)) :=
  ∀ y ∈ F.region, ∀ u v, g.tensor (B (C.atPoint y) (C.matrix y u)) (C.matrix y v) =
    g.tensor (A y u) v

namespace Calibrated
variable {C} (d : C.Calibrated g) {A : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  (same : C.SameField g A B)
include d same p

theorem energy_tensor (h : x ∈ F.region) (u v : W) :
    stress g (B (C.atPoint x)) (C.matrix x u) (C.matrix x v) = stress g (A x) u v := by
  have action (z : W) : B (C.atPoint x) (C.matrix x z) = C.matrix x (A x z) := by
    apply g.nondegenerate
    intro y
    obtain ⟨w,rfl⟩ := d.surjective p h y
    rw [same x h,d.iso h]
  have tr := d.trace_invariant p h ((A x).comp (A x))
    ((B (C.atPoint x)).comp (B (C.atPoint x))) (by intro z; simp [action])
  simp only [stress,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    action,d.iso h,tr]

theorem energy_record {v : ℝ × V} (r : F.FreeFall p x v)
    (h : x ∈ F.region) (s : ℝ) (i : r.pos s ∈ F.region) :
    (d.mapped q r h).stress (fun y => stress g (B y)) s =
      r.stress (fun y => stress g (A y)) s :=
  d.energy_tensor p same i _ _

end Calibrated
end
end Radar.Overlap
