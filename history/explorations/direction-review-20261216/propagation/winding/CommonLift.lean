import ClockLift
import Unreflected

/-! Combine the outbound path of one pulse, a segment on the
transponder, and a later inbound path. A mismatch of lifts would
give a direct null return to the emitting observer. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {D : Type*} [Group D] {A : Ruler (ℝ × V)}
variable (Q : Cover A g D) {x y z : ℝ × V}
  {C R : Clock A.flat.frame p} {s u j k r v : ℝ}

namespace Cover
variable {Q} {h n : D}

private theorem unique_path (no : ¬ Q.SelfReturn C u k)
    (start : u ∈ C.duration) (finish : k ∈ C.duration) (uk : u ≤ k)
    (a : s ∈ C.duration) (b : j ∈ C.duration) (us : u ≤ s) (jk : j ≤ k)
    (m : r ∈ R.duration) (o : v ∈ R.duration) (rv : r ≤ v)
    (outward : LocalFrame.Joined A.flat.region (A.flat.frame.causal g)
      (C.pos s) ((Q.step h).atPoint (R.pos r)))
    (back : LocalFrame.Joined A.flat.region (A.flat.frame.causal g)
      (R.pos v) ((Q.step n).atPoint (C.pos j))) : h*n = 1 := by
  have tail := back.join (carries_path (Q.metric n).future (C.reach b finish jk))
  have line := carries_path (Q.metric h).future ((R.reach m o rv).join tail)
  rw [← Q.mul h n _ (C.inside _ finish)] at line
  exact clean no start finish uk (((C.reach start a us).join outward).join line)

theorem Trip.unwrap (a : Q.Trip C R s r j) (no : ¬ Q.SelfReturn C u k)
    (start : u ∈ C.duration) (finish : k ∈ C.duration) (uk : u ≤ k)
    (us : u ≤ s) (jk : j ≤ k) (o : v ∈ R.duration) (rv : r ≤ v)
    (back : LocalFrame.Joined A.flat.region (A.flat.frame.causal g)
      (R.pos v) ((Q.step n).atPoint (C.pos k))) :
    First (C.pos s) (Q.lift n⁻¹ R) r ∧ First ((Q.lift n⁻¹ R).pos r) C j := by
  obtain ⟨h,outward⟩ := a.2.1.2.1
  obtain ⟨w,own⟩ := a.2.2.2.1
  have eq₁ : h*n = 1 := unique_path no start finish uk a.1 finish us le_rfl a.2.1.1 o rv
    outward back
  have eq₂ : h*w = 1 := unique_path no start finish uk a.1 a.2.2.1 us jk a.2.1.1 a.2.1.1 le_rfl
    outward own
  have q : h = n⁻¹ := mul_right_cancel (eq₁.trans (inv_mul_cancel n).symm)
  have agree : w = n := mul_left_cancel (eq₂.trans eq₁.symm)
  rw [q] at outward
  rw [agree] at own
  exact ⟨a.2.1.at_image outward,a.2.2.from_image a.2.1.1 own⟩

end Cover
end
end Radar.Gradiometer
