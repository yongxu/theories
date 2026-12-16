import RecordUse
import Receipts

/-!
The running learner supplies both records through check.py. At use time
the two histories are indistinguishable. Conditions c are guaranteed.
A permitted action is a mask. The named term must be one whole recorded
support contained in that mask. A union need not itself be a term.
-/

namespace SecondUse
open OtherUse RecordUse LaterChoice Delivered
open Support (Mask)

def records (b : Bool) : Record := if b then later else earlier
def read : Bool → Unit := fun _ => ()

def common (c : Mask) := [4, 5, 6] ⊆ c ∨ [9, 10, 11, 12] ⊆ c

theorem choices (c : Mask) :
    (CanAdapt read (acceptable records c) ↔ 1 ∈ c ∨ 3 ∈ c ∨ common c) ∧
    (CanReport read (acceptable records c) ↔ (1 ∈ c ∧ 3 ∈ c) ∨ common c) := by
  have fwd : covers c earlier later = true ↔ 3 ∈ c ∨ common c := by
    simp [earlier, later, covers, responds, Support.present, common, List.cons_subset]
  have rev : covers c later earlier = true ↔ 1 ∈ c ∨ common c := by
    simp [earlier, later, covers, responds, Support.present, common, List.cons_subset]
  unfold read records
  rw [(twoHistory earlier later c).1, (twoHistory earlier later c).2, fwd, rev]
  grind

/-- On the same masks one can demand an actual term that gives the
positive response. A single permit suffices to force the difference. -/
theorem nameOne (c : Mask) :
    CanCarry read (acceptable records c) Prod.fst (named records c) ↔ common c := by
  constructor
  · intro h
    let x : Mask := [0,1,3] ++ c
    have hit (i : Bool) : acceptable records c i x := by
      refine ⟨fun _ e => List.mem_append.mpr (.inr e), ?_⟩
      cases i <;> simp [records, earlier, later, responds, Support.present, x]
    obtain ⟨f, hf⟩ := h (· = x)
    have both (i : Bool) : (f ()).1 = x ∧ named records c i (f ()) :=
      hf i ⟨x, rfl, hit i⟩
    obtain ⟨hx, _, fits, a, ha, sub, _⟩ := both false
    obtain ⟨b, hb, _, up⟩ := (both true).2.2.2
    have ab := List.Subset.trans sub up
    have ax : a ⊆ x := hx ▸ List.Subset.trans sub fits
    simp [records, earlier, later] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [List.cons_subset, x] at ab ax
    · exact .inl (by simpa [List.cons_subset] using ax)
    · exact .inr (by simpa [List.cons_subset] using ax)
  · intro h
    have shared : ∃ t : Mask, t ⊆ c ∧ ∀ i, t ∈ records i := by
      rcases h with h | h
      · exact ⟨_, h, fun i => by cases i <;> decide⟩
      · exact ⟨_, h, fun i => by cases i <;> decide⟩
    obtain ⟨t, sub, both⟩ := shared
    rw [nameIff]
    rintro _ U ⟨i, hi⟩ _
    exact ⟨i, hi, fun _ _ => ⟨t, fun _ e => List.mem_append.mpr (.inr (sub e)),
      fun j _ => ⟨t, both j, List.Subset.refl _, List.Subset.refl _⟩⟩⟩

#print axioms choices
#print axioms nameOne
end SecondUse
