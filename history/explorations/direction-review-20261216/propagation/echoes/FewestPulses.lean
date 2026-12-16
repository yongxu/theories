import SingleClock
import TwoFit

/-! For the specified observations, the third pulse is essential.
Dropping any one of the three admits an inertial explanation.
The explanations need not use the same transponder. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
open Ruler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)

def PossiblePair (s j u k : ℝ) :=
  ∃ R : Clock (curved p).flat.frame p, R.Free ∧
    Echo (waiting p) R s j ∧ Echo (waiting p) R u k

include h in
theorem three_needed :
    let T := arrival d
    ((falling p 0).Free ∧ (falling p (mirror d)).Free ∧
      ThreeReplies p (falling p 0) (falling p (mirror d)) d) ∧
    (∀ (A : Ruler W), ∀ C R : Clock A.flat.frame p, C.Free → R.Free → ¬ ThreeReplies p C R d) ∧
    ((waiting p).Free ∧ PossiblePair p (-T) 0 (-d) d ∧
      PossiblePair p (-T) 0 0 T ∧ PossiblePair p (-d) d 0 T) := by
  have m := sooner h
  have x := h.1
  have y := h.2
  have a := later_than_first h
  have i : -arrival d ∈ spanTime := by constructor <;> linarith
  have j : (0:ℝ) ∈ spanTime := by constructor <;> norm_num
  have s : -d ∈ spanTime := by constructor <;> linarith
  have t : d ∈ spanTime := by constructor <;> linarith
  have v : arrival d ∈ spanTime := by constructor <;> linarith
  refine ⟨⟨falling_free p _,falling_free p _,three_curved p h⟩,
    fun _ _ _ f r => no_three_flat p h f r,
    inertial_free p _ _,two_fit p i j s t ?_ ?_ ?_ x,two_fit p i j j v ?_ ?_ ?_ ?_,
    two_fit p s t j v ?_ ?_ ?_ a⟩ <;> linarith

end
end Radar.Gradiometer
