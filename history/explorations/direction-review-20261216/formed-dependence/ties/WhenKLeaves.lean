import WhatJCanKnow
import AChangeAtThePeer

/-! One positive notice is enough here. Arbitrarily many rounds of
rereading the entire surviving component are not always enough when
the potential witness is also lost. -/
namespace Composite.Ties
variable {H : Type*} [Group H] [DecidableEq H]

/-- Increasing snapshots. Zero already includes all incident edges.
No history from the other side of a severed edge is included. -/
def heard (s : Scene H) (e : Call H) : Nat → Scene H
  | 0 => view s (pair e)
  | n+1 => view s (names (heard s e n))

theorem settled_names {s : Scene H} {e : Call H} {r : State H}
    (a : two s e = r) (b : near s r = r) (n : Nat) :
    names (heard s e (n+1)) = r := by
  induction n with
  | zero => exact a
  | succ _ ih => rw [heard,ih]; exact b

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties Finset

/-- The only way to release a call by a single external disappearance
is for U to go. Only J receives the notice, directly from K. -/
theorem exactly_U (d : Bool) (p : G) (e : Call G) :
    Notified (linked d) p e ↔ p = U ∧ e = firstPair d := by
  constructor
  · intro h
    obtain ⟨a,_,t,b,_,_,_,c⟩ := linked_report h
    have f := ready_iff.mp a
    rw [(first_chance d).2.2.2.2.2.1,mem_singleton] at f
    refine ⟨?_,f⟩
    change t ∈ ({(J,true,K),(traceItem d,false,T)} : Finset (Later G)) at b
    change Ties.place t.2.1 p t.2.2 ∈ ({(U,K)} : Finset (Call G)) at c
    rw [mem_singleton] at c
    rw [mem_insert,mem_singleton] at b
    rcases b with rfl|rfl
    · exact congrArg Prod.fst c
    · exact ((by decide : T ≠ U) (congrArg Prod.fst c)).elim
  · rintro ⟨rfl,rfl⟩
    cases d <;> decide

theorem signal (d : Bool) :
    notices (linked d) U = {(J,true,K)} ∧ notices (linked d) K = ∅ ∧
    released (linked d) U = {firstPair d} ∧
    Ends true (remove (linked d) U) 3 (result d) := by
  rw [(first_chance d).2.2.2.2.2.2.1]
  refine ⟨?_,?_,?_,recovered d⟩ <;> cases d <;> decide

/-- Keep both would-be participants. Independently retain or remove T,
K and the disputed U. These are interventions on the same scene. -/
def subset (d keepT keepK keepU : Bool) : Site :=
  let a := if keepT then linked d else remove (linked d) T
  let b := if keepK then a else remove a K
  if keepU then b else remove b U

def firstView (d keepT : Bool) : Site :=
  ⟨{J,traceItem d},∅,∅,{firstPair d},if keepT then {(traceItem d,false,T)} else ∅⟩

def horizon (d keepT : Bool) : Site :=
  {firstView d keepT with
    here := if keepT then {J,traceItem d,T} else {J,traceItem d}}

theorem when_K_leaves (d t u : Bool) (n : Nat) :
    Ties.heard (subset d t false u) (firstPair d) n =
      if n = 0 then firstView d t else horizon d t := by
  let s := subset d t false u
  have k : view s (pair (firstPair d)) = firstView d t := by
    unfold s; cases d <;> cases t <;> cases u <;> simp only [scene_eq] <;> decide
  cases n with
  | zero => exact k
  | succ n =>
    have a : view s (names (firstView d t)) = horizon d t := by
      unfold s; cases d <;> cases t <;> cases u <;> simp only [scene_eq] <;> decide
    have b : view s (names (horizon d t)) = horizon d t := by
      unfold s; cases d <;> cases t <;> cases u <;> simp only [scene_eq] <;> decide
    rw [if_neg (Nat.succ_ne_zero _)]
    change Ties.heard s (firstPair d) (n+1) = _
    induction n with
    | zero => rw [Ties.heard,Ties.heard,k,a]
    | succ _ ih => rw [Ties.heard,ih,b]

theorem just_when (d t k : Bool) (n : Nat) :
    Ties.heard (subset d t k true) (firstPair d) n ≠
    Ties.heard (subset d t k false) (firstPair d) n ↔ k ∧ 0 < n := by
  cases k with
  | false => simp [when_K_leaves]
  | true =>
    cases n with
    | zero =>
      simp only [Ties.heard,ne_eq,scene_eq]
      cases d <;> cases t <;> decide
    | succ n =>
      have fixed (u : Bool) :
          names (Ties.heard (subset d t true u) (firstPair d) (n+1)) = (subset d t true u).here := by
        apply settled_names <;> cases d <;> cases t <;> cases u <;> decide
      refine ⟨fun _ => ⟨rfl,Nat.zero_lt_succ _⟩,?_⟩
      intro _ eq
      have a : U ∈ (subset d t true true).here := by cases d <;> cases t <;> decide
      rw [← fixed true,eq,fixed] at a
      exact (by cases d <;> cases t <;> decide : U ∉ (subset d t true false).here) a

end Composite.Possibility.Four.Echo.Linked
