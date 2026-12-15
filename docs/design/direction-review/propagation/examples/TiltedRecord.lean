import TiltedPair
import SheetTravel

/-! Matching a whole observation region. A lower bound on the
phases is enough, for example any compact record or every
experiment after a single event, even of unbounded duration. -/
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

def indistinguishable (R : Set (W)) (A : (S.frame start).Units) (B : W → (Op)) :=
  ∀ y ∈ R, y ∈ S.zone → ∀ᶠ u in 𝓝 y, u ∈ S.zone ∧
    A.frame.vec u = (S.frame start).vec u ∧ B u = S.emitter (S.strength glow) u

theorem bounded (n : S.active = 2) (R : Set (W)) (bound : BddBelow (S.α '' R)) :
    ∃ d o x, 0 < d ∧ x ∈ S.zone ∧ S.α x < -d ∧
      Difference S p d x (gauge S o d p) (total S o d) ∧
      indistinguishable S R (gauge S o d p) (total S o d) := by
  obtain ⟨b,h⟩ := bound
  let d := 1+|b|
  have t : 0 < d := add_pos_of_pos_of_nonneg one_pos (abs_nonneg b)
  let x := S.pointAt (-d-1) 1
  have i : x ∈ S.zone := S.at_positive _ one_pos
  have u : S.α x < -d := by rw [show S.α x = -d-1 from S.at_phase _ _];linarith
  obtain ⟨o,r⟩ := at_any S d p n t i u
  refine ⟨d,o,x,t,i,u,r,?_⟩
  intro y j k
  apply r.same y k
  have h' : b ≤ S.α y := h (Set.mem_image_of_mem S.α j)
  unfold d
  linarith [neg_le_abs b]

theorem future_bound (one : S.k.1 = 1) (x : W) :
    BddBelow (S.α '' {y | LocalFrame.Joined S.zone ((S.frame start).causal g) x y}) := by
  refine ⟨S.α x,?_⟩
  rintro _ ⟨y,h,rfl⟩
  exact S.ordered start one h

end SideWave
end
end Radar.Optics
