import PassJustTheHit

/-! Connect the receiver properties directly to the possible
executions. The background can vary from one schedule to another.
The specified record is the sole input, not the schedule. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

open InTime.AtTheReceiver
noncomputable section
variable {B : Type*}

def fromOrder (way : Bool) (field : Timing → Background) (read : ℤ → B) (ij : Timing) :=
  read (reading way (pulseAt (bits ij).1) (pulseAt (bits ij).2) (field ij))

theorem fieldDropsOut (way : Bool) (field : Timing → Background) (read : ℤ → B) (ij : Timing) :
    fromOrder way field read ij = written way (fun _ => 0) read (bits ij) := by
  simp only [fromOrder,written,arrives,received]

theorem reach (test : B → State M → Prop) (way : Bool) (field : Timing → Background)
    (read : ℤ → B) :
    (∀ ij, test (fromOrder way field read ij) (actual ij)) ↔
      ∀ k, test (written way (fun _ => 0) read k) (delivered stock goal k) := by
  simp only [fieldDropsOut,liveHistories]
  constructor
  · intro ok k
    obtain ⟨ij,rfl⟩ := everyResult k
    exact ok ij
  exact fun ok ij => ok (bits ij)

def handles (D : B → Bool → Plan M) (send : B → Bool → Bool → Bool)
    (E : Bool → Bool → Plan M) (r : B) (t : State M) :=
  ∀ i, let p := D r i
       let mid := finish t 2 p
       let q := E (!i) (send r i (firstRead t p))
       fulfills (own stock goal i) t (goal i) 2 p ∧
       fulfills (own stock goal (!i)) mid (goal (!i)) 2 q ∧
       finish mid 2 q = insert (goal (!i)) (insert (goal i) t)

theorem bothOnSite (way : Bool) (field : Timing → Background) (read : ℤ → B) :
    (∃ D send E, ∀ ij, handles D send E (fromOrder way field read ij) (actual ij)) ↔
      way = true ∧ read 0 ≠ read 1 ∧ read 0 ≠ read (-1) ∧ read 1 ≠ read (-1) := by
  rw [← forBoth way (fun _ => 0) read]
  simp only [reach]
  rfl

theorem noUpdate (way : Bool) (field : Timing → Background) (read : ℤ → B) :
    ¬∃ D E : B → Bool → Plan M, ∀ ij, let r := fromOrder way field read ij
                                     let t := actual ij
                                     ∀ i, fulfills (own stock goal i) t (goal i) 2 (D r i) ∧
                                       fulfills (own stock goal (!i)) (finish t 2 (D r i))
                                         (goal (!i)) 2 (E r i) := by
  rintro ⟨D,E,h⟩
  have staleNow : stale stock goal (written way (fun _ => 0) read) := by
    refine ⟨D,E,?_⟩
    intro k
    obtain ⟨ij,rfl⟩ := everyResult k
    have ok := h ij
    rw [fieldDropsOut,liveHistories] at ok
    exact ok
  exact stillHidden way (fun _ => 0) read
    ((everyIff paired (empty_subset _)).mpr ((unupdated paired).mp staleNow))

/-- Change the physical coupling. With the second hit twice as
strong, the delivered value alone distinguishes all four worlds. -/
def louder (k : History) := reading true (pulseAt k.1) (2*pulseAt k.2) 0

theorem weightMatters :
    Several.informed stock goal (fun _ => stock) stock louder := by
  rw [everyIff paired (Subset.refl _)]
  intro k m eq
  simp only [louder,received,if_true] at eq
  exact (by decide : ∀ k m : History, 2*pulseAt k.2 - pulseAt k.1 =
    2*pulseAt m.2 - pulseAt m.1 → k = m) k m eq

end

end JointDecision.Attempts.Futures.Handoff.Four
