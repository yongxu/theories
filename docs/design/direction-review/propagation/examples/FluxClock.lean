import FixedScale
import SheetSingle
import UnitTangent

/-! Under the equations the signed current reading at each event is
equivalent to a constant scale. One calibrated positive reading
then decides preservation of the metric. -/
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


variable {L : ℝ} (p : g.Basis3 e a b) (cones : C.SameCones g)
  (law : (H.patch h).Einstein r s t (H.ricci h) (fun y => stress g (B y)) κ L)
  (skew : ∀ y ∈ S.zone, Skew g (B (C.atPoint y)))

namespace Solution
variable (d : S.Solution m q j Λ)
include d p cones law skew

theorem checks_constant (coupling : κ ≠ 0) (i : x ∈ S.zone) (lit : q x ≠ 0) :
    Checks C B ↔ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S.zone, C.factor g y = c := by
  constructor
  · intro checks
    obtain ⟨w,u⟩ := (checks_iff p cones skew).mp checks
    obtain ⟨c,b,_,r⟩ := d.constrained (p := p) (h := h) cones law u i lit
    exact ⟨c,b,fun y a => (r y a).1⟩
  rintro ⟨c,_,e⟩
  let D := cones.units p
  have a (y) (u : y ∈ S.zone) : D.rate y = (Real.sqrt c)⁻¹ := by
    classical
    change (if y ∈ S.zone then (Real.sqrt (C.factor g y))⁻¹ else 1) = _
    rw [if_pos u,e y u]
  apply (checks_iff p cones skew).mpr
  refine ⟨fun y => 2*j*(q y)^2 / κ,fun y u v w => ?_⟩
  apply mul_left_cancel₀ coupling
  have z := LocalFrame.ImageInKernel.constant_grad p D a u
  rw [(d.still_stress h p cones law u z).2]
  field_simp

theorem checks_energy (checks : Checks C B) (i : x ∈ S.zone) (lit : q x ≠ 0)
    (v z : W) (future : Future v) (unit : g.tensor v v = 1) (unit' : g.tensor z z = 1)
    (line : ∃ c : ℝ, 0 < c ∧ z = c • C.matrix x v) :
    Future z ∧ 0 < S.matter q x v v ∧
    (C.Calibrated g ↔ κ * stress g (B (C.atPoint x)) z z = 2*j * S.matter q x v v) := by
  obtain ⟨w,u⟩ := (checks_iff p cones skew).mp checks
  obtain ⟨c,b,_,r⟩ := d.constrained (p := p) (h := h) cones law u i lit
  obtain ⟨f,_,a⟩ := d.one_energy (p := p) (κ := κ) (T := fun y => stress g (B y))
    cones u ⟨c,b,r⟩ i lit v future unit
  rw [cones.only_unit p i unit unit' line]
  exact ⟨f,a⟩

end Solution
end Sheet
end
end Radar.Optics
