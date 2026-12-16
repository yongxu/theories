import GoingFirstInTheOtherDirection
import OneChangeAtATime

/-! If D is known to restart on retention, the third slot never draws two competing offers. -/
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

namespace Necessity

def apart (A : Effects) (l : Trio) : List Slot → Bool
  | [] => true
  | s::p => !(s.first l && s.other l) && apart A (act A l (choose s l)) p

theorem apartNext {A : Effects} {l : Trio} {s : Slot} {p : List Slot}
    (ok : apart A l (s::p)) :
    ¬(s.first l ∧ s.other l) ∧ apart A (act A l (choose s l)) p := by
  simp only [apart,Bool.and_eq_true] at ok
  exact ⟨fun h => by simp [h.1,h.2] at ok,ok.2⟩

theorem middleApart (l : Trio) (p : List Slot) (ok : apart hold l p) : separate l p := by
  induction p generalizing l with
  | nil => trivial
  | cons s p ih => exact ⟨(apartNext ok).1,ih _ (apartNext ok).2⟩

theorem priorityCannotMatter (A : Effects) (l : Trio) (q : List (Bool × Slot))
    (ok : apart A l (q.map Prod.snd)) :
    finalView A l q = finalView A l (withFirst (q.map Prod.snd)) := by
  induction q generalizing l with
  | nil => rfl
  | cons x q ih =>
    rcases x with ⟨b,s⟩
    have facts := apartNext (s := s) (p := q.map Prod.snd) ok
    have eq : pick b s l = choose s l := by
      cases b
      · exact equalPriority facts.1
      rfl
    rw [progress,eq]
    exact ih _ facts.2

theorem eitherOrder {A : Effects} {l : Trio} {q : List (Bool × Slot)}
    (ok : apart A l (q.map Prod.snd)) :
    finalView A l q = finalView A l (withOther (q.map Prod.snd)) := by
  let p := q.map Prod.snd
  have hs : (withOther p).map Prod.snd = p := by simp [withOther,Function.comp_def]
  have eq := priorityCannotMatter A l (withOther p) (by rw [hs]; exact ok)
  rw [hs] at eq
  exact (priorityCannotMatter _ _ _ ok).trans eq.symm

theorem startsOver (p q r : Bool) :
    apart ⟨p,q,r,true⟩ start [first,other,either] := by
  cases p <;> cases q <;> cases r <;> decide

theorem fourQuiet (A : Effects) :
    apart A start [first,other,other,last] := by
  rcases A with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem orderOfThree (p q r b c h : Bool) :
    let A := Effects.mk p q r r
    let offers := [(b,first),(c,other),(h,either)]
    check (finalView A start offers) p ∧ throughout A start offers := by
  cases p <;> cases q <;> cases r <;> revert b c h <;> decide

end Necessity

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
