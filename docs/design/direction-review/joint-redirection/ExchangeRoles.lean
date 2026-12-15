import WhichEventWasTheRecord

/-! For a partner involved in every conflict, interchanging its
promise with loss of the record preserves the *entire* extension
graph, not merely the results of selected tests. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Intrinsic Intrinsic.System
universe u
variable {E : Type u} {W : Family E} {i : Issue E}

open Classical

def relabel (i : Issue E) (r : Request E) : Request E :=
  fun a => r (Equiv.swap none i a)

theorem renamed (k : omitOne W i) (x : Stage W) : W.possible (relabel i x.val) := by
  by_cases miss : ¬x.val none
  · apply passes k
    rw [relabel,Equiv.swap_apply_right];exact miss
  by_cases other : ¬x.val i
  · apply passes (show omitOne W none from W.informed)
    rw [relabel,Equiv.swap_apply_left];exact other
  apply W.relax x.property
  intro a m
  by_cases z : a = none
  · rw [z];exact of_not_not miss
  by_cases j : a = i
  · rw [j];exact of_not_not other
  rwa [relabel,Equiv.swap_apply_of_ne_of_ne z j] at m

def change (k : omitOne W i) (x : Stage W) : Stage W :=
  ⟨_,renamed k x⟩

theorem twice (k : omitOne W i) (x : Stage W) : change k (change k x) = x := by
  apply Subtype.ext
  funext a
  exact congrArg x.val (Equiv.swap_apply_self none i a)

theorem changeNext (k : omitOne W i) {x y : Stage W} (next : (order W).step x y) :
    (order W).step (change k x) (change k y) := by
  obtain ⟨a,n,h⟩ := next
  let p := Equiv.swap none i
  have rev (j) : p (p j) = j := Equiv.swap_apply_self none i j
  refine ⟨p a,?_,fun b => ?_⟩
  · change ¬x.val (p (p a));rw [rev];exact n
  change y.val (p b) ↔ x.val (p b) ∨ b = p a
  rw [h]
  exact or_congr_right ⟨fun e => (rev b).symm.trans (congrArg p e),
    fun e => (congrArg p e).trans (rev a)⟩

def exchange (k : omitOne W i) : Equiv.Perm (Stage W) :=
  ⟨change k,change k,twice k,twice k⟩

def preserves {S : Type u} (D : System S) (p : Equiv.Perm S) :=
  p D.root = D.root ∧ ∀ x y, D.step x y ↔ D.step (p x) (p y)

theorem sameGraph (k : omitOne W i) : preserves (order W) (exchange k) := by
  refine ⟨rfl,fun x y => ⟨changeNext k,?_⟩⟩
  intro h
  have back := changeNext k (x := change k x) (y := change k y) h
  rwa [twice,twice] at back

def admitOne (W : Family E) (i : Issue E) : Stage W := ⟨_,W.single i⟩

theorem changed (k : omitOne W i) : exchange k (erased W) = admitOne W i := by
  apply Subtype.ext
  funext j
  apply propext
  change (Equiv.swap none i j = none) ↔ j = i
  constructor
  · intro h
    have r := congrArg (Equiv.swap none i) h
    rwa [Equiv.swap_apply_self,Equiv.swap_apply_left] at r
  rintro rfl
  exact Equiv.swap_apply_right ..

end JointDecision.Attempts.Futures.Handoff
