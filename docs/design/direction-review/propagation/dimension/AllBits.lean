import OneCode
import IndexedLabels

/-! Every entry sits exactly on the stable boundary. An arbitrary
number of anchors passes at every scale on the very same clock. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W}
  {P : Grid 3 → T → Port S} {M : Medium L P} (clock : M.clock = delay)
include clock

theorem cell {X Y : ℤ × Grid 3} (i k : ℕ) {s : ℝ} (pos : 0 < s)
    (time : (Y.1:ℝ)-X.1 = s * distance k)
    (space : grid 3 (Y.2-X.2) = s • line i k ∨ grid 3 (Y.2-X.2) = -(s • line i k))
    {m : ℕ} (hm : 0 < m) :
    (M.SendsBy X Y m ↔ k.testBit i = true) ∧
    (M.ReturnsBy X Y m ↔ k.testBit i = true) := by
  have e : ‖grid 3 (Y.2-X.2)‖ = (Y.1:ℝ)-X.1 := by
    rcases space with u | u <;>
      simp only [u,norm_neg,norm_smul_of_nonneg pos.le,length,time]
  have r : honored (grid 3 (Y.2-X.2)) ↔ k.testBit i = true := by
    rcases space with u | u
    · rw [u,policy.rescale _ pos.ne',honor_iff]
    rw [u,policy.minus,policy.rescale _ pos.ne',honor_iff]
  obtain ⟨a,b⟩ := policy.read _ M clock e hm
  exact ⟨a.trans r,b.trans r⟩

theorem all_sizes (n : ℕ) :
    ∃ (p : Fin n → ℤ × Grid 3) (y z : Set (Fin n) → ℤ × Grid 3),
      ∀ m : ℕ, 0 < m → Table M.SendsBy p y z m ∧ Table M.ReturnsBy p y z m := by
  choose k ok using digits n
  obtain ⟨s,x,u,d,pos,px,pu,pd⟩ := labels Fin.val k
  let p := fun i => ((0:ℤ),x i)
  let y := fun A => (d A,-u A)
  let z := fun A => (-d A,-u A)
  refine ⟨p,y,z,fun m hm => ?_⟩
  have receive (A) (i) := cell (X := p i) (Y := y A) clock i.val (k A) pos
    (by simp [p,y,pd])
    (Or.inr (by rw [line,smul_add];simp [p,y,pu,px];abel)) hm
  have send (A) (i) := cell (X := z A) (Y := p i) clock i.val (k A) pos
    (by simp [p,z,pd])
    (Or.inl (by rw [line,smul_add];simp [p,z,pu,px])) hm
  exact ⟨fun A i => ⟨(receive A i).1.trans (ok A i),(send A i).1.trans (ok A i)⟩,
    fun A i => ⟨(receive A i).2.trans (ok A i),(send A i).2.trans (ok A i)⟩⟩

end
end Relay.Deadline
