import ConeMatter
import RayTests

/-! Transport the nine null tests back to the rescaled frame.
The receiving geometry and field have no assigned coordinate form. -/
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
  (same : C.SameField g A B) {k : ℝ × V} {j κ : ℝ}
  (law : (H.patch q).Nine l m n (H.ricci q) (fun y => stress g (B y)) κ)

theorem ray_back (i : x ∈ F.region) {T : Field Z V}
    (test : (H.patch q).Nine l m n (H.ricci q) T κ)
    (src : ∀ u v, T (C.atPoint x) (((d.units p).normal C).matrix x u)
      (((d.units p).normal C).matrix x v) = j * g.tensor k u * g.tensor k v) :
    (d.units p).frame.AlongRay p x k (κ*j) := by
  let L := (d.units p).normal C
  have e : L.Calibrated g := d.normalized p
  have h (v w) : T (C.atPoint x) v w =
      j * g.tensor (L.matrix x k) v * g.tensor (L.matrix x k) w := by
    obtain ⟨s,rfl⟩ := e.surjective p i v
    obtain ⟨t,rfl⟩ := e.surjective p i w
    rw [e.iso i,e.iso i]
    exact src s t
  obtain ⟨c,t⟩ := LocalFrame.ray_tests q (C.inside x i) test h
  refine ⟨c,?_⟩
  intro v w
  rw [← e.ricci p q i]
  change H.ricci q (C.atPoint x) (L.matrix x v) (L.matrix x w) = _
  rw [t,e.iso i,e.iso i,e.iso i]

include same law in
theorem rescaled (i : x ∈ F.region)
    (src : stress g (A x) = j • flux g k) :
    (d.units p).frame.AlongRay p x k (κ * ((d.units p).rate x ^ 4 * j)) := by
  apply d.ray_back p q i law
  intro s t
  refine (d.stress_units p same i s t).trans ?_
  rw [src,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply]
  ring

end Overlap.SameCones
end
end Radar
