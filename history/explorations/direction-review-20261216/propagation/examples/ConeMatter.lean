import ConeUnits
import ChartEnergy
import FromEnergy

/-! Keep the covariant electromagnetic two-form fixed. In the
auxiliary orthonormal frame its components acquire two powers
of the rate, and the stress tensor acquires four. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap.SameCones
variable {C : Overlap F H} (d : C.SameCones g)

open Maxwell
variable {A : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  (same : C.SameField g A B)
include same

theorem adjusted : ((d.units p).normal C).SameField g
    (fun y => (d.units p).rate y ^ 2 • A y) B := by
  intro y i u v
  rw [LocalFrame.Units.matrix,LocalFrame.Units.matrix]
  rw [show ((d.units p).normal C).atPoint y = C.atPoint y from rfl]
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,same y i]
  ring

theorem stress_units (i : x ∈ F.region) (v w : W) :
    stress g (B (C.atPoint x)) (((d.units p).normal C).matrix x v)
        (((d.units p).normal C).matrix x w) =
      (d.units p).rate x ^ 4 * stress g (A x) v w := by
  have h := (d.normalized p).energy_tensor p (d.adjusted p same) i v w
  rw [stress_changes,← pow_mul] at h
  exact h

end Overlap.SameCones
end
end Radar
