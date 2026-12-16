import WhatIsImplicit

/-! Two properties of the common material are often missed.
A two-attempt choice must allow each partner to be removed from
the smaller delivery directly. Anything that disappeared had to
be made from the material encountered along the way. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset JointDecision.Hidden.Delivery
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G} {a b z : G}

omit [DecidableEq G] in
theorem canMake.under (h : canMake s a) (sub : s ⊆ t) : canMake t a := by
  obtain ⟨x,m,y,n,act,e⟩ := h
  exact ⟨x,sub m,y,sub n,act,e⟩

theorem usable.under (h : usable s a z) (sub : s ⊆ t) : usable t a z := by
  obtain ⟨c,x,m,k,e⟩ := h
  exact ⟨c.under (erase_subset_erase a sub),x,sub m,k,e⟩

theorem mustHaveMade {L : Script G} (before : a ∈ s) (lost : a ∉ run s L) :
    canMake (seen s L) a := by
  induction L generalizing s with
  | nil => exact (lost before).elim
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    by_cases has : a ∈ step s x y
    · exact (ih has lost).under subset_union_right
    obtain ⟨on,e⟩ := productOfDrop before has
    exact (e ▸ byThis on : canMake s a).under subset_union_left

theorem directRemoval (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b) (out : z ∉ s)
    (ok : choose s s (insert z s) a b 2) : canMake s a := by
  obtain ⟨tree,left,right⟩ := ok
  cases tree with
  | stop =>
    have m : a ∈ finish s 2 .stop := ma
    rw [left] at m;exact (notMem_erase _ _ m).elim
  | ask x y hit miss =>
    rw [finish,path,run] at left right
    have off := (mustSeparate (x := x) (y := y) out ma mb (notMem_erase _ _)
      (fun h => out (erase_subset _ _ h)) (notMem_erase _ _)
      (mem_erase.mpr ⟨ne.symm,mb⟩) (fun h => out (erase_subset _ _ h))
      ⟨_,size _ 1 _,right⟩ ⟨_,size _ 1 _,left⟩).2.1
    rw [if_neg off,step,if_neg off] at left
    have gone : a ∉ finish s 1 miss := by rw [finish,left];exact notMem_erase _ _
    cases miss with
    | stop => exact (gone ma).elim
    | ask i j _ _ =>
      obtain ⟨on,e⟩ := productOfDrop (x := i) (y := j) ma gone
      exact e ▸ byThis on

theorem bothDirect (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b) (out : z ∉ s)
    (ok : eitherChoice s s (insert z s) a b 2) :
    canMake s a ∧ canMake s b ∧ usable s a z ∧ usable s b z :=
  ⟨directRemoval ma mb ne out ok.1,directRemoval mb ma ne.symm out ok.2,
   necessaryRecord ma mb ne out (exchange ok).1,necessaryRecord mb ma ne.symm out (exchange ok).2⟩

end JointDecision.Attempts.Futures
