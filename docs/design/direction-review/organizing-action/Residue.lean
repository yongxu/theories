import Range

/-! What can accumulate under a completely uninformative range of
workloads? Keep the previous proofs' physical starts and handoffs. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts
open Dao.Core.Continuation

def cycles (u v : H) (d : Nat) : Nat → Pages
  | 0 => blank
  | k+1 => rest (rest (cycles u v d k) u d) v d

/-- Repeating lengths a+1,a never distinguishes the two rules by
work-port observations. The residue nevertheless grows by one per
pair unless it gets service. -/
theorem accumulation {u v : H} {a : Nat} (hu : size u = a+1)
    (hv : size v = a) (d k : Nat) :
    counts (cycles u v d (k+1)) = (a, if d = 0 then k+1 else 0) := by
  have step (p : Pages) (small : size p.previous ≤ a) :
      counts (rest (rest p u d) v d) = (a,size p.next + 1 - d) := by
    have e := rest_counts p u d
    simp only [counts,Prod.mk.injEq] at e
    rw [rest_counts,e.1,e.2,Prod.mk.injEq]
    omega
  induction k with
  | zero =>
    rw [cycles,cycles,step _ (by change 0 ≤ a; omega), show size blank.next = 0 by rfl]
    split <;> simp <;> omega
  | succ k ih =>
    simp only [counts,Prod.mk.injEq] at ih
    rw [cycles,step _ (by omega),ih.2]
    split <;> simp <;> omega

/-- After k unserviced pairs, cleaning only at the end of pair k+1
costs k+1 beats to restore the same future as an uncontaminated v. -/
theorem catch_up {u v : H} {a : Nat} (hu : size u = a+1)
    (hv : size v = a) (k d : Nat) :
    Same pass reads (rest (pass (cycles u v 0 k) u) v d) (pass blank v) ↔ k+1 ≤ d := by
  have e := accumulation hu hv 0 k
  rw [cycles] at e
  change counts (pass (pass (cycles u v 0 k) u) v) = (a,k+1) at e
  rw [handoff,Prod.mk.injEq] at e
  rw [timely]
  omega

/-- If both pages spend an equal number of beats, a correct new
reference is damaged as soon as there is anything in it. -/
def both (p : Pages) (h : H) (d : Nat) : Pages :=
  let out := pass p h
  ⟨drain out.previous d, drain out.next d⟩

theorem lose_new (p : Pages) (h : H) (d : Nat) (clean : size p.next = 0)
    (active : 0 < size h) (time : 0 < d) :
    ¬ Same pass reads (both p h d) (pass blank h) := by
  intro eq
  have a := first_page (sameNow eq)
  have b := handoff p h
  have c := handoff blank h
  simp only [counts,Prod.mk.injEq,show size blank.next = 0 by rfl] at b c
  simp only [both,drain_size] at a
  omega

/-- A separate trace receives a pulse from the active work port.
When both ports are silent only an unmatched event is sent. -/
def contact (r : H) (p : Option Bool) := inject r (match p with
  | some b => single b
  | none => quiet)

/-- A sign difference can affect a later completion. A silent receiver
would mask it if one counted only its silence after contact. -/
theorem downstream {p q : Option Bool} (ne : p ≠ q) (live : p ≠ none)
    (live' : q ≠ none) (r : H) (start : outside r = 1 ∨ outside r = -1) :
    ¬ (port (contact r p) = none ↔ port (contact r q) = none) := by
  cases p with
  | none => contradiction
  | some b =>
    cases q with
    | none => contradiction
    | some c =>
      simp only [contact,read_outside,sign_none,inject_outside]
      cases b <;> cases c <;> first | contradiction |
        (simp only [show value (single false) = -1 by rfl,show value (single true) = 1 by rfl]
         omega)

theorem silent_receiver {p q : Option Bool} (live : p ≠ none) (live' : q ≠ none)
    (r : H) (start : outside r = 0) :
    port (contact r p) = none ↔ port (contact r q) = none := by
  cases p with
  | none => contradiction
  | some b =>
    cases q with
    | none => contradiction
    | some c =>
      simp only [contact,read_outside,sign_none,inject_outside,start]
      cases b <;> cases c <;> decide

/-- Couple a distinguishing four-episode experiment to a receiver.
Both histories use the same receiver, at the same beat. -/
theorem fourth_contact (d : Nat) (u v x y r : H) (spill : size v + d < size u)
    (long : size x + 2 ≤ size y) (ready : size r = 1) :
    let p := rest (rest (rest blank u d) v d) x d
    let q := fresh (fresh (fresh blank u) v) x
    let i := size x + 1
    ¬ (port (contact r (view p y i)) = none ↔ port (contact r (view q y i)) = none) := by
  have live (p : Pages) : view p y (size x + 1) ≠ none :=
    fun e => by have := (first_silence ..).mp e; omega
  apply downstream _ (live _) (live _)
  · unfold size at ready; omega
  · apply Ne.symm
    apply exposes _ _ _ _ _ _ long
    · simp only [(new_fields ..).1,(new_fields ..).2,Nat.zero_add]
    · simp only [(rest_fields ..).1,(rest_fields ..).2, show size blank.next = 0 by rfl]
      omega

end Organizing.Ports.Drafts
