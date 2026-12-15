import SheetWeight
import ConeSource

/-! The radiation direction is given but the brightness is left
free. The light tests then constrain the full brightness profile,
even if no two-form is known. -/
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

namespace Solution
variable (d : S.Solution m q j Λ) (p : g.Basis3 e a b) (cones : C.SameCones g)
include d cones p

variable {T : Field Z V} {w : (ℝ × V) → ℝ}
  (law : (H.patch h).Nine r s t (H.ricci h) T κ)
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
  (dark : ∀ y ∈ S.zone, q y = 0 → w y = 0)
include law align dark

theorem direction (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ S.zone,
      C.factor g y = a ∧ κ * w y = 2*j * q y^2 := by
  let D := cones.units p
  let R (y : W) := κ * (D.rate y ^ 2 * w y)
  have target (y) (r : y ∈ S.zone) : D.frame.AlongRay p y S.k (R y) := by
    apply cones.ray_back p h r law
    intro v z
    rw [LocalFrame.Units.matrix,LocalFrame.Units.matrix]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,align y r,α]
    change D.rate y * (D.rate y * _) = D.rate y ^ 2 * w y * g.tensor S.k v * g.tensor S.k z
    ring
  obtain ⟨c,u,b⟩ := d.proportional target
    (fun y r z => by simp [R,dark y r z]) i lit
  refine ⟨(c^2)⁻¹,inv_pos.mpr (pow_pos u _),?_⟩
  intro y r
  have a : D.rate y ^ 2 * C.factor g y = 1 := cones.relation p r
  rw [(b y r).1] at a
  refine ⟨(inv_eq_of_mul_eq_one_right a).symm,?_⟩
  have z := (b y r).2
  simp only [R,(b y r).1] at z
  apply mul_left_cancel₀ (pow_ne_zero 2 u.ne')
  linarith only [z]

end Solution
end Sheet
end
end Radar.Optics
