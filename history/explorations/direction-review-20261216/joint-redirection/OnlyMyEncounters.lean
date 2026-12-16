import WhichIntermediatesWork
import LocalExecution

/-! A local record starts empty. Only a genuine contact leaves a role at its operands. Losing and regaining a product does not bring back the old record. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Roles
abbrev Word := List Bool
/-- False is the left operand, true the right. -/
def note (s : State G) (x y a : G) (l : Word) : Word :=
  if enabled s x y then
    if a = x then l ++ [false] else
    if a = y then l ++ [true] else
    if a = x*y then [] else l
  else l

def localWord (s : State G) (a : G) (l : Word) : Script G → Word
  | [] => l
  | (x,y)::L => localWord (step s x y) a (note s x y a l) L

def hear (s : State G) (log : G → Word) (L : Script G) (a : G) :=
  localWord s a (log a) L

theorem hearing (s : State G) (log : G → Word) (L K : Script G) :
    hear s log (L ++ K) = hear (run s L) (hear s log L) K := by
  funext a
  unfold hear
  generalize log a = l
  induction L generalizing s l with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    exact ih _ _

variable {Q : Type*}
structure Reader (Q : Type*) where
  start : Q
  next : Q → Bool → Q
  offer : Q → Bool

def runLocal (d : Reader Q) (s : State G) (a : G) (v : Q) : Script G → Q
  | [] => v
  | (x,y)::L =>
    let v' := if enabled s x y then
      if a = x then d.next v false else
      if a = y then d.next v true else
      if a = x*y then d.start else v
    else v
    runLocal d (step s x y) a v' L

def voice (d : Reader Q) (l : Word) := d.offer (l.foldl d.next d.start)

/-- Full words are a proof device. The executing site need only carry
one state and update it on its own contacts and re-creation. -/
theorem noLog (d : Reader Q) (s : State G) (a : G) (l : Word) (L : Script G) :
    runLocal d s a (l.foldl d.next d.start) L =
      (localWord s a l L).foldl d.next d.start := by
  induction L generalizing l s with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [runLocal,localWord,← ih]
    simp only [note]
    split_ifs <;> simp [List.foldl_append]

def emit (fire : Word → Bool) (s : State G) (log : G → Word) (a : G) : Option G :=
  if a ∈ s ∧ fire (log a) then some a else none

def alone (fire : Word → Bool) (s : State G) (log : G → Word) (k : G) :=
  k ∈ s ∧ fire (log k) ∧ ∀ a ∈ s, a ≠ k → fire (log a) = false

omit [Group G] in
theorem routes {log : G → Word} {fire : Word → Bool} {k : G} {good : Option G → Prop}
    (one : alone fire s log k) (works : good (some k)) :
    InTime.Missing.served good (fun _ => False) (emit fire s log) := by
  refine .inr ⟨k,k,id,if_pos ⟨one.1,one.2.1⟩,works,fun a _ diff => ?_⟩
  exact if_neg fun h => Bool.false_ne_true ((one.2.2 a h.1 diff).symm.trans h.2)

omit [Group G] in
theorem forced {log : G → Word} {fire : Word → Bool} {k : G} {good : Option G → Prop}
    (ok : InTime.Missing.served good (fun _ => False) (emit fire s log))
    (need : ¬good none) (which : ∀ a ∈ s, good (some a) → a = k) : alone fire s log k := by
  obtain ⟨i,a,_,call,valid,others⟩ := ok.resolve_left fun h => need h.1
  unfold emit at call
  split at call
  next h =>
    obtain rfl := Option.some.inj call
    have e := which _ h.1 valid
    subst k
    refine ⟨h.1,h.2,fun j here ne => ?_⟩
    have off := others j id ne
    by_contra hp
    simp [emit,here,Bool.eq_true_of_not_eq_false hp] at off
  contradiction

end Handoff.Roles

end JointDecision.Attempts.Futures
