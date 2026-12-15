import TheEighthCall
import WhatMustBeAddressed

/-! Protect every item present, including the newly received partner, from the moment of handoff. Both questions are later than the cut. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

def pairOf (i : Bool) : M × M := if i then (a,h) else (b,g)
def tryHere (i : Bool) : Plan M :=
  probeThenMake tool (goal i) (pairOf i).1 (pairOf i).2

theorem fromHere (i : Bool) {t : State M} (old : between stock (options goal) t) :
    endsAt (insert tool t) (insert tool t) (insert (goal i) (insert tool t)) 2 (tryHere i) := by
  apply useNewContact paired.origins (member _ i) old
  · decide
  · cases i <;> decide
  · cases i <;> decide
  cases i <;> decide

theorem noMessages (i : Bool) (ij : Early) :
    let t := beforeLast ij
    let mid := finish t 2 (tryHere i)
    endsAt t t (insert (goal i) t) 2 (tryHere i) ∧
    endsAt mid mid (insert (goal (!i)) (insert (goal i) t)) 2 (tryHere (!i)) := by
  have ok := inRange stock goal (bits ij.val)
  have next : between stock (options goal) (insert (goal i) (delivered stock goal (bits ij.val))) :=
    ⟨ok.1.trans (subset_insert ..),insert_subset (mem_union_right _ (member goal i)) ok.2⟩
  dsimp only
  rw [(onlyThePartner ij).1,liveHistories,(fromHere i ok).2]
  exact ⟨fromHere i ok,by rw [insert_comm (goal i) tool];exact fromHere (!i) next⟩

/-- One more call after the handoff can itself recreate the missing
partner. One more still can return it after the question. -/
def rebuild (i : Bool) := after [(g,f)] (tryHere i)
def returnIt (i : Bool) : Plan M := after [(g,f)]
  (.ask tool (goal i) (fixed [(tool,goal i),(g,f)]) (fixed [pairOf i,(g,f)]))

theorem oneAndTwoMore (i : Bool) (ij : Early) :
    let t := actual ij.val
    let mid := finish t 3 (rebuild i)
    endsAt t t (insert tool (insert (goal i) t)) 3 (rebuild i) ∧
    endsAt mid mid (insert (goal (!i)) mid) 2 (tryHere (!i)) ∧
    endsAt t t (insert (goal i) t) 4 (returnIt i) := by
  have before := noMessages i ij
  have back : step (actual ij.val) g f = beforeLast ij := by
    have eq := (onlyThePartner ij).2.2.2.1
    rw [← eq,Composite.undo]
  have sub : actual ij.val ⊆ beforeLast ij := by rw [(onlyThePartner ij).1];exact subset_insert ..
  have last : endsAt (actual ij.val) (actual ij.val) (insert (goal i) (actual ij.val)) 4
      (returnIt i) := by
    rw [liveHistories]
    have tab : ∀ h : History, ∀ j : Bool,
        let t := delivered stock goal h
        t ⊆ finish t 1 (returnIt j) ∧ t ⊆ finish t 2 (returnIt j) ∧
        t ⊆ finish t 3 (returnIt j) ∧ finish t 4 (returnIt j) = insert (goal j) t := by decide
    obtain ⟨a₁,a₂,a₃,eq⟩ := tab (bits ij.val) i
    refine ⟨throughDeadline fun j b => ?_,eq⟩
    interval_cases j
    · exact Subset.refl _
    · exact a₁
    · exact a₂
    · exact a₃
    rw [eq]
    exact subset_insert ..
  dsimp only at before ⊢
  have mid : finish (actual ij.val) 3 (rebuild i) = insert (goal i) (beforeLast ij) := by
    rw [rebuild,finish,after,path,ite_self,run,back]
    exact before.1.2
  rw [mid]
  rw [endsAt,mid,rebuild,after,path,ite_self,keptDuring,back]
  refine ⟨⟨⟨Subset.refl _,throughDeadline fun _ t => sub.trans (keptAt before.1.1 t)⟩,
    by rw [(onlyThePartner ij).1,insert_comm]⟩,?_,last⟩
  simpa only [before.1.2] using before.2

end JointDecision.Attempts.Futures.Handoff.Four
