import WhatProtectionCanHide

/-! The same participant asks twice. After its second attempt, at most one of the two partners has been absent. The third attempt restores whatever went missing, without needing the rule for the second pair. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

/-- At the initial state, both the potential product and its two
parents already exist. All three contacts have x on the left. -/
def askAgain (x y z : G) : Plan G :=
  .ask x y (.ask x z (returnIfNeeded x z) (returnIfNeeded x y)) .stop

theorem returns (on : enabled s x y) (now : x*y ∈ s) (R : Rule G) :
    applyRule R (applyRule R s (x,y)) (x,y) = s := by
  cases h : R s (x,y)
  · have move : applyRule R s (x,y) = step s x y := by simp [applyRule,h]
    rw [move]
    have gone : x*y ∉ step s x y := by rw [step,if_pos on,target]; exact fun a => a now
    simpa only [Composite.undo] using
      (show applyRule R (step s x y) (x,y) = step (step s x y) x y by simp [applyRule,gone])
  have idle : applyRule R s (x,y) = s := if_pos ⟨on,now,h⟩
  rw [idle,idle]

theorem everyoneButOne (on : enabled s x y) (R : Rule G) :
    s.erase (x*y) ⊆ applyRule R s (x,y) := by
  unfold applyRule
  split
  · exact erase_subset ..
  rw [step,if_pos on,Composite.flip]
  split
  · exact Subset.refl _
  exact Subset.trans (erase_subset ..) (subset_insert ..)

def held (R : Rule G) (P s : State G) (n : ℕ) (p : Plan G) :=
  safeguards R P s (route R s n p) ∧ leaves R s n p = s

theorem firstMissing (on : enabled s x y) (prod : x*y = z) (here : z ∈ s)
    (take : R s (x,y) = false) :
    let p := askAgain x y z
    held R (s.erase z) s 3 p ∧ reads R s 3 p = [true,false,true] ∧
    route R s 3 p = [(x,y),(x,z),(x,y)] := by
  have first : applyRule R s (x,y) = s.erase z := by
    simp [applyRule,take,step,on,prod,here,Composite.flip]
  have off : ¬enabled (s.erase z) x z := fun a => (mem_erase.mp a.2.1).1 rfl
  have second : applyRule R (s.erase z) (x,z) = s.erase z := by simp [applyRule,step,off]
  have last := returns on (prod.symm ▸ here) R
  have same := (stillEnabled R s x y).mpr on
  rw [first] at last same
  simp only [held,reads,leaves,askAgain,returnIfNeeded,route,first,second,last,if_pos on,if_neg off,
    safeguards,Concern.Arrangements.follow,hits,decide_eq_true on,decide_eq_false off,
    decide_eq_true same,Subset.refl,erase_subset]
  exact ⟨⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩,trivial,trivial⟩

theorem secondExposed (on : enabled s x y) (prod : x*y = z) (here : z ∈ s)
    (back : x*z = y) (preserve : R s (x,y) = true) :
    let p := askAgain x y z
    held R (s.erase y) s 3 p ∧ reads R s 3 p = [true,true,true] ∧
    route R s 3 p = [(x,y),(x,z),(x,z)] := by
  have first : applyRule R s (x,y) = s := if_pos ⟨on,prod.symm ▸ here,preserve⟩
  have can : enabled s x z := ⟨on.1,here,prod ▸ (new_partners on.2.2).1⟩
  have last := returns can (back.symm ▸ on.2.1) R
  have again := (stillEnabled R s x z).mpr can
  have other := everyoneButOne can R
  rw [back] at other
  simp only [held,reads,leaves,askAgain,returnIfNeeded,route,first,last,if_pos on,if_pos can,
    safeguards,Concern.Arrangements.follow,hits,decide_eq_true on,decide_eq_true can,
    decide_eq_true again,other,erase_subset]
  exact ⟨⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩,trivial,trivial⟩

theorem privateAnswer (on : enabled s x y) (prod : x*y = z) (here : z ∈ s)
    (back : x*z = y) (R : Rule G) :
    let p := askAgain x y z
    (held R (s.erase z) s 3 p ∨ held R (s.erase y) s 3 p) ∧
    alwaysLeft x (route R s 3 p) ∧
    reads R s 3 p = [true,R s (x,y),true] := by
  cases answer : R s (x,y)
  · obtain ⟨kept,saw,path⟩ := firstMissing on prod here answer
    exact ⟨.inl kept,by simp [path,alwaysLeft],saw⟩
  obtain ⟨kept,saw,path⟩ := secondExposed on prod here back answer
  exact ⟨.inr kept,by simp [path,alwaysLeft],saw⟩

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
