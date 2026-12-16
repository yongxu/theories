import LiveEnds
import Responses

/-! Feeding a pair from outside and asking that pair to use a live invitation
have different responses. The final question in both tests is membership.
Refused attempts are silent and consume no invitation. We compare possibilities,
without any deadline, or any assumption about who can choose the whole word. -/
set_option autoImplicit false

namespace Composite.Ties
open Dao.Core.Continuation

variable {H : Type*} [Group H] [DecidableEq H]

def present (x : H) (s : Scene H) : Prop := x ∈ s.here

/-- All externally supplied words, including the empty one, distinguish
exactly the current sets of names. -/
theorem external_iff {s t : Scene H} :
    Same act present s t ↔ s.here = t.here := by
  constructor
  · intro h
    exact Finset.ext fun x => sameNow h x
  · apply sameOfClosed (fun (x y : Scene H) => x.here = y.here)
    · intro x y e z
      change x.here = y.here at e
      unfold present
      rw [e]
    · intro x y e a
      change x.here = y.here at e
      rw [matter, matter, e]

def ifInvited (s : Scene H) (e : Call H) : Script H :=
  if Ready s e then [e] else []

abbrev attempt (s : Scene H) (e : Call H) :=
  Organizing.run act ifInvited s e

theorem attempt_eq (s : Scene H) (e : Call H) :
    attempt s e = if Ready s e then act s e else s := by
  by_cases h : Ready s e <;> simp [attempt, Organizing.run, ifInvited, h]

/-- A valid local script runs unchanged. -/
theorem attempt_local (s : Scene H) (l : Script H) (ok : Local s l) :
    l.foldl attempt s = sceneAfter s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, attempt_eq, if_pos ok.1, sceneAfter]
    exact ih _ ok.2

/-- Conversely, erasing refused attempts gives a real local script with the
very same final scene. The shorter script need not take the same time. -/
theorem erase_refusals (s : Scene H) (l : Script H) :
    ∃ r, Local s r ∧ sceneAfter s r = l.foldl attempt s := by
  induction l generalizing s with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons e l ih =>
    rw [List.foldl_cons, attempt_eq]
    split
    · rename_i ready
      obtain ⟨r, ok, h⟩ := ih (act s e)
      exact ⟨e :: r, ⟨ready, ok⟩, h⟩
    · exact ih s

/-- Interleaving the two families of tests includes using only invitations. -/
theorem only_attempts {s t : Scene H}
    (h : Same (extendStep act attempt) (extendAsk present present) s t) :
    Same attempt present s t :=
  sameOfClosed (Same (extendStep act attempt) (extendAsk present present))
    (fun _ _ e p => sameNow e (.inr p))
    (fun _ _ e a => sameStep e (.inr a)) s t h

end Composite.Ties
