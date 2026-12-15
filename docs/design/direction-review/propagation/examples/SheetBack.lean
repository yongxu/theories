import RayTrace
import SheetDirection
import InvariantLaw

/-! Pull back an arbitrary real source with the same null
direction. Its intensity on the unlit part is left free. -/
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

variable {e a b : V} {S m}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {q : (ℝ × V) → ℝ} {j Λ κ : ℝ} {r s t : V} (h : g.Basis3 r s t)
  {H : LocalFrame Z (ℝ × V)} {C : Overlap (S.frame m) H}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}


variable {T : Field Z V} {w : (ℝ × V) → ℝ} {L : ℝ}
  (p : g.Basis3 e a b) (cones : C.SameCones g)
  (law : (H.patch h).Einstein r s t (H.ricci h) T κ L)
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
include cones law align

def newStress (S : Sheet g) (m : Potential) (A : (S.frame m).Units) (w : W → ℝ) :
    Field W V := fun y => (A.rate y ^ 2 * w y) • flux g S.k

theorem receive :
    let D := cones.units p
    (D.frame.patch p).Einstein e a b (D.frame.ricci p) (S.newStress m D w) κ L := by
  apply (cones.normalized p).pullback p h _ law
  intro y r u v
  rw [LocalFrame.Units.matrix,LocalFrame.Units.matrix]
  rw [show ((cones.units p).normal C).atPoint y = C.atPoint y from rfl]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,align y r,newStress,flux_apply,α]
  ring

theorem other_ricci (i : x ∈ S.zone) (u v : W) :
    let D := cones.units p
    D.frame.ricci p x u v = L*g.tensor u v + κ*(D.rate x ^ 2 * w x) * S.α u * S.α v := by
  apply LocalFrame.ray_einstein p i (show g.tensor S.k S.k = 0 from S.kk)
    (receive h p cones law align)
  intro u v
  simp only [newStress,LinearMap.smul_apply,smul_eq_mul,flux_apply,mul_assoc]

end Sheet
end
end Radar.Optics
