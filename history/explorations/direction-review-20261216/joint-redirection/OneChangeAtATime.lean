import VisibleAfterTheirOwnCalls

/-! Throughout each successful inquiry the same one of the two partners stays. The choice depends on the law. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

def partner (p : Bool) (l : Trio) := if p then l.far else l.near

def throughout (A : Effects) (l : Trio) : List (Bool × Slot) → Bool
  | [] => (partner A.first l).isSome
  | (b,s)::rest => (partner A.first l).isSome && throughout A (act A l (pick b s l)) rest

theorem during (A : Effects) (l : Trio) (plan : List (Bool × Slot))
    (h : throughout A l plan) (n : ℕ) :
    (partner A.first (finalView A l (plan.take n))).isSome := by
  induction plan generalizing l n with
  | nil => rw [List.take_nil];exact h
  | cons s plan ih =>
    rcases s with ⟨b,s⟩
    rw [throughout,Bool.and_eq_true] at h
    cases n with
    | zero => exact h.1
    | succ n => exact ih _ h.2 n

theorem everyTime (p q b c : Bool) :
    throughout ⟨p,q,b,b⟩ start four ∧
    throughout ⟨p,q,b,b⟩ start (three c) ∧
    throughout ⟨p,q,b,c⟩ start (three false) := by
  cases p <;> cases q <;> cases b <;> cases c <;> decide

theorem samePartner {a : Lot G} {plan : List (Bool × Slot)}
    (on : AtTwo a.stock x y z) (init : view a x y z = start) (R : Rule G)
    (reset : Call G → Bool)
    (h : throughout (real R reset a.stock x y z) start plan) (n : ℕ) :
    let t := session R reset x y z a (plan.take n)
    a.stock.erase (if R a.stock (x,y) then y else z) ⊆ t.stock := by
  obtain ⟨kept,read⟩ := completeRun on (plan.take n) R reset
  have here := during _ _ _ h n
  rw [init] at read
  rw [← read] at here
  dsimp only [partner,real] at here
  dsimp only
  intro i hi
  obtain ⟨ne,old⟩ := mem_erase.mp hi
  split at here
  next yes =>
    rw [if_pos yes] at ne
    by_cases ez : i = z
    · subst i;exact present_iff.mp here
    exact (kept.rest i ne ez).mpr old
  next no =>
    rw [if_neg no] at ne
    by_cases ey : i = y
    · subst i;exact present_iff.mp here
    exact (kept.rest i ey ne).mpr old

def unmarked : Trio := ⟨fresh,some fresh,some fresh⟩

/-- Clearing d's previous record does not affect either experiment.
The first contact delivers a negative bit even to a fresh d. -/
theorem fromFresh (A : Effects) (p : List (Bool × Slot)) :
    finalView A unmarked ((true,first)::p) = finalView A start ((true,first)::p) := by
  rfl

/-- Only the partner may solicit the second pairing. -/
def ifPresent : Slot := {byU := fun _ => true}

theorem noEmptyCalls (A : Effects) (l : Trio) (p : List (Bool × Slot)) :
    finalView A l ((true,ifPresent)::p) = finalView A l ((true,other)::p) := by
  rcases l with ⟨x,y,z⟩
  cases y <;> cases z <;> rfl

theorem fourByInvitation (A : Effects) (l : Trio) :
    finalView A l [(true,first),(true,ifPresent),(true,ifPresent),(true,last)] =
      finalView A l four := by
  rw [progress,noEmptyCalls,progress,noEmptyCalls]
  rfl

theorem threeByInvitation (A : Effects) (l : Trio) (b : Bool) :
    finalView A l [(true,first),(true,ifPresent),(b,either)] =
      finalView A l (three b) := by
  rw [progress,noEmptyCalls]
  rfl

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
