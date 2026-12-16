import SheetRigidity
import ChosenBundles

/-! At the same coupling the nine limits calibrate the
clocks and measured stress. The two-form has a shared absolute
calibration, but no metric scale or timelike motion is matched. -/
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

open Horizon
variable (same : C.SameField g (S.emitter q) B)
include same

theorem calibrated (i : x ∈ S.zone) (lit : q x ≠ 0)
    (law : (H.patch h).Nine r s t (H.ricci h) (fun y => stress g (B y)) (2*j)) :
    C.Calibrated g := by
  refine ⟨cones,fun y a => ?_⟩
  rw [d.factor (p := p) (h := h) cones same law i lit y a]
  exact div_self (mul_pos zero_lt_two d.positive).ne'

theorem from_limits (i : x ∈ S.zone) (lit : q x ≠ 0)
    (K : Constants) (couple : K.coupling = 2*j)
    (smooth : (H.patch h).Smooth (fun y => stress g (B y)))
    (law : H.Chosen h (fun y => stress g (B y)) K) :
    C.Calibrated g ∧ ∀ y ∈ S.zone, ∀ u v,
      stress g (B (C.atPoint y)) (C.matrix y u) (C.matrix y v) = S.matter q y u v := by
  have n := (LocalFrame.chosen_iff h K smooth).mp law
  rw [couple] at n
  have a := d.calibrated (p := p) (h := h) cones same i lit n
  exact ⟨a,fun _ u => a.energy_tensor p same u⟩

end Solution
end Sheet
end
end Radar.Optics
