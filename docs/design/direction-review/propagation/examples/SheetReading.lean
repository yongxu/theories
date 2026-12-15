import SheetSingle
import ChosenBundles
import UnitTangent

/-! A positive energy comparison expressed entirely with local
unit velocities. Each of the nine directions needs only one
successful infinitesimal balance at each event. -/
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
  {q : (ℝ × V) → ℝ} {j Λ : ℝ} {r s t : V} (h : g.Basis3 r s t)
  {H : LocalFrame Z (ℝ × V)} {C : Overlap (S.frame m) H}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Solution
variable (d : S.Solution m q j Λ) (p : g.Basis3 e a b) (cones : C.SameCones g)
include d cones p

variable {T : Field Z V} {w : (ℝ × V) → ℝ}
  (K : Horizon.Constants) (couple : K.coupling = 2*j)
  (smooth : (H.patch h).Smooth T) (law : H.Chosen h T K)
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
  (dark : ∀ y ∈ S.zone, q y = 0 → w y = 0)
include couple smooth law align dark

theorem one_comparison (i : x ∈ S.zone) (lit : q x ≠ 0) (v z : W)
    (future : Future v) (unit : g.tensor v v = 1) (unit' : g.tensor z z = 1)
    (line : ∃ c : ℝ, 0 < c ∧ z = c • C.matrix x v) :
    Future z ∧ 0 < S.matter q x v v ∧
    (C.Calibrated g ↔ T (C.atPoint x) z z = S.matter q x v v) := by
  have n := (LocalFrame.chosen_iff h K smooth).mp law
  rw [couple] at n
  have weights := d.direction (p := p) (h := h) cones n align dark i lit
  obtain ⟨f,_,a⟩ := d.one_energy (p := p) cones align weights i lit v future unit
  rw [cones.only_unit p i unit unit' line]
  simpa only [mul_right_inj' (mul_pos zero_lt_two d.positive).ne'] using And.intro f a

end Solution
end Sheet
end
end Radar.Optics
