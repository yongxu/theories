import FaultWindow

/-!
# The unused reading at a calibrated two-site switch

A fixed Boolean rule need not have been exercised on all four readouts
of its two raw sites. Name both possible actions on the unused one.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open FixedContact (small)
open Relay (Stage)

def gate (j : Int) (unused : Bool) (s : State) : Bool :=
  if s (-6) then unused && (s j != small true false j)
  else s j == small true false j

def sees (j : Int) : Int → Prop := fun i => i = -6 ∨ i = j

theorem reads (j : Int) (b : Bool) : Reads (sees j) (gate j b) := by
  intro s t h
  unfold gate
  rw [h _ (.inl rfl),h _ (.inr rfl)]

theorem calibrated {j : Int} (h : extra j) (b : Bool) : Timely (gate j b) := by
  apply (marksIff _).mpr
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- After naming the obligatory site first, all timely rules are covered. -/
theorem describe {j : Int} {g : Gate} (r : Reads (sees j) g) (h : Timely g) :
    extra j ∧ ∃ b, g = gate j b := by
  have v := (twoSites (-6) j).mp ⟨g,r,h⟩
  have ok : extra j := v.elim (fun p => p.2) (fun p => False.elim (by
    have := p.2
    unfold extra at this
    omega))
  let blank : State := fun i => if i = -6 then true else !(small true false i)
  refine ⟨ok,g blank,?_⟩
  have matchAt (s t : State) (a : s (-6) = t (-6)) (b : s j = t j) :
      g s = g t := by
    apply r
    rintro i (rfl | rfl)
    · exact a
    · exact b
  obtain ⟨a,b,c,_,_⟩ := (marksIff _).mp h
  have sig : small false true j = !(small true false j) ∧
      small true true j = small true false j ∧ blank j = !(small true false j) := by
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  funext s
  unfold gate
  by_cases eq : s j = small true false j
  · rw [eq]
    cases f : s (-6)
    · rw [matchAt s (small true false) f eq,c]
      simp
    · rw [matchAt s (small true true) f (eq.trans sig.2.1.symm),b]
      simp
  · have e : s j = !(small true false j) := by
      revert eq
      cases s j <;> cases small true false j <;> decide
    rw [e]
    cases f : s (-6)
    · rw [matchAt s (small false true) f (e.trans sig.1.symm),a]
      cases small true false j <;> rfl
    · rw [matchAt s blank f (e.trans sig.2.2.symm)]
      cases small true false j <;> simp

def hardened (j : Int) (b : Bool) := j = -9 ∨ b = true

/-- On the normal five pictures the last input combination does not
occur, including at intermediate times during repairs. -/
theorem unseen {j : Int} (h : extra j) (p : Place) :
    p.look (-6) = true → p.look j = small true false j := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases p <;> decide

theorem earlierChoice : sense = gate (-7) false := by
  funext s
  change (!s (-7) && !s (-6)) =
    (if s (-6) then false && (s (-7) != false) else s (-7) == false)
  cases s (-6) <;> cases s (-7) <;> rfl

#print axioms reads
#print axioms calibrated
#print axioms describe
#print axioms unseen
#print axioms earlierChoice

end ReturnFuel.Rebuild.Fault
