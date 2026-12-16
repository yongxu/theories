import OneMoreStart
import RemainingField

/-! The relay criterion with an actual amount. The old structural
test identifies which next receivers are available. The amount
decides whether the corresponding action occurs. -/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {m b : I} {v : Values I}

def structural (h : Hub s m) (bm : b ≠ m) : Pulse I K where
  before := s
  src := m
  dst := b
  after := step s m b
  real := ⟨react_iff.mpr ⟨h.forward bm,.inr (h.unit _ bm),rfl⟩,
    (h.changes (h.forward bm)).mpr rfl⟩

theorem candidate (h : Hub s m) (bm : b ≠ m) (i : I) :
    responds (packetLeft (structural h bm)) (step s m b i) ↔ i ≠ b ∧ i ≠ m := by
  let e := structural h bm
  change responds (packetLeft e) (e.after i) ↔ _
  rw [heard,opens_iff]
  exact (h.fresh bm).trans (and_iff_right rfl)

theorem triggeredBy (h : Hub s m) (bm : b ≠ m) (nz : v m ≠ 0) (i : I) :
    let r := starts s m b v
    attempt r i ≠ r ↔
      v b + v m ≠ 0 ∧ responds (packetLeft (structural h bm)) (step s m b i) := by
  rw [candidate h bm]
  exact restartIff h bm nz i

/-- When the amount is not zero the change is an actual Follows
event of the earlier theory, from precisely this first event. -/
theorem used (h : Hub s m) (bm : b ≠ m) (nz : v m ≠ 0) (i : I)
    (go : attempt (starts s m b v) i ≠ starts s m b v) :
    ∃ f : Pulse I K, triggered (structural h bm) f ∧ f.dst = i ∧
      f.after = (attempt (starts s m b v) i).stock := by
  obtain ⟨ne,ib,im⟩ := (restartIff h bm nz i).mp go
  have on := h.forward bm
  have avail : pass s v m b b ≠ 0 := by rwa [(passes_unit v on.1 on.2.1).2]
  refine ⟨structural (h.moves bm) ib,⟨rfl,rfl,(candidate h bm i).mpr ⟨ib,im⟩⟩,rfl,?_⟩
  rw [first on nz,reached h bm im ib v avail]
  rfl

end Division.Return.Amount
