import FifthTide
import SheetHeld

/-! Exact compatibility of five local curvature readings with a
smooth rescaling of a flat metric. The dynamic pulses give a strict
failure, including at every event of the intermediate dark gap. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Control
variable {n a b z : ℝ × V}

variable {e i j : V} (p : g.Basis3 e i j)

theorem test_iff (t : Frame g v n a b) (r : Sheet.Sample) (f : ℝ) :
    (∃ A : Ruler (ℝ × V), (0 : W) ∈ A.region ∧ A.rate 0 = 1 ∧
      fderiv ℝ A.rate 0 = 0 ∧ fitsFour p A 0 v n a b r ∧
      tide (A.frame.riem p 0) g (Sheet.boost v b) n = f) ↔ f = r.aside+r.axial-r.main := by
  constructor
  · rintro ⟨A,h,_,_,q,rfl⟩
    exact fifth p t r h q
  intro q
  obtain ⟨A,h,s,u,m⟩ := imitate p t r
  exact ⟨A,h,s,u,m,(fifth p t r h m).trans q.symm⟩

variable [FiniteDimensional ℝ V] {S : Sheet g} (s : S.Rider v) (d : S.Second b)
include s d

theorem live_test {j : ℝ} (p : 0 < j) (h : x ∈ S.zone) (k : 0 ≤ S.α x) :
    let r := S.read (Sheet.engine j) (S.strength flashes) x v b
    r.aside+r.axial-r.main < S.tide (Sheet.engine j) x (Sheet.boost v b) (S.turn v) := by
  have t := true_fifth s d (Sheet.engine j) (Mass.fromPulse j smooth_flashes)
    0 (S.strength flashes) h (fun _ _ _ => rfl)
  apply sub_pos.mp
  rw [t]
  exact div_pos (mul_pos (by norm_num) (Mass.amount_pos p flashes k))
    (pow_pos (show 0 < S.β x from h) _)

end Control
end
end Radar.Optics
