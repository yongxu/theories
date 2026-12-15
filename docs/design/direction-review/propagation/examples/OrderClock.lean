import FourCones
import GenericClock
import FluxClock

/-! Given a smooth map preserving and reflecting endpoint order,
test equality of the two metrics on the image with signed flux
at each event and one positive reading in matched units. -/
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


variable {L : ℝ} (p : g.Basis3 e a b) (order : C.SameOrder g)
  (law : (H.patch h).Einstein r s t (H.ricci h) (fun y => stress g (B y)) κ L)
  (skew : ∀ y ∈ S.zone, Skew g (B (C.atPoint y)))

namespace Solution
variable (d : S.Solution m q j Λ)
include d p order law skew

theorem order_clock (coupling : κ ≠ 0) (i : x ∈ S.zone) (lit : q x ≠ 0)
    (v z : W) (future : Future v) (unit : g.tensor v v = 1) (unit' : g.tensor z z = 1)
    (line : ∃ c : ℝ, 0 < c ∧ z = c • C.matrix x v) :
    C.Calibrated g ↔ Checks C B ∧
      κ * stress g (B (C.atPoint x)) z z = 2*j * S.matter q x v v := by
  obtain ⟨_,control⟩ := d.chronology i lit
  have cones := order.four_cones p control.tight
  have read (a : Checks C B) := (d.checks_energy h p cones law skew a i lit
    v z future unit unit' line).2.2
  constructor
  · intro u
    have a := (d.checks_constant h p cones law skew coupling i lit).mpr
      ⟨1,zero_lt_one,u.tick⟩
    exact ⟨a,(read a).mp u⟩
  exact fun a => (read a.1).mpr a.2

end Solution
end Sheet
end
end Radar.Optics
