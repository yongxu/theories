import HiddenMove

/-!
# A second error when joint compatibility needs larger tests

Can a short test reject a rule that respects the actual obligations?
For k > 0, every failure of the k+1 condition permits this, even with
only one channel action. It arises from protecting a combination which
was already impossible. A joint witness at the source rules it out.
-/

namespace Overcheck

open Possibility Intrinsic Intrinsic.System
open FuturePolicy Responsible HiddenMove Horizon Dao.Core.Handoff

universe u v
variable {S : Type u} {E : Type v} {D : System S} {a : E → S}

/-- If every individual item can still be reached after every finite
prefix, realize a given finite collection by extending successively. -/
theorem gather (xs : List E)
    (all : ∀ x, D.Reach D.root x → ∀ e ∈ xs, D.Bounded x (a e)) :
    Can D a D.root xs := by
  induction xs with
  | nil => exact ⟨_,.refl _,fun _ h => nomatch h⟩
  | cons e xs ih =>
    obtain ⟨x,start,old⟩ := ih (fun x r f m => all x r f (.tail e m))
    obtain ⟨t,xt,et⟩ := all x start e (.head _)
    refine ⟨t,start.trans xt,?_⟩
    intro f mem
    cases mem with
    | head => exact et
    | tail _ m => exact (old _ m).trans xt

/-- No event representation or finite basis is required here. -/
theorem falseAlarm {k : Nat} (positive : 0 < k) (bad : ¬ Helly D a (k+1)) :
    ∃ xs y, D.Reach D.root y ∧ Checks D a D.root xs (k+1) ∧
      ¬ Can D a D.root xs ∧ ¬ Checks D a y xs k := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro xs all
  apply Classical.byContradiction
  intro never
  apply never
  apply gather
  intro x start e m
  have later : Checks D a x xs k := Classical.byContradiction
    (fun no => none ⟨xs,x,start,all,never,no⟩)
  have sub : [e] ⊆ xs := by
    intro f mem
    cases mem with
    | head => exact m
    | tail _ impossible => nomatch impossible
  obtain ⟨t,xt,hit⟩ := later [e] sub positive
  exact ⟨t,xt,hit e (.head _)⟩

/-- With a true joint witness at every protected source, no such
false rejection is possible, even in the absence of a Helly bound. -/
theorem witnessed {R : Type u} (want : R → S → List E → Prop)
    (real : ∀ d s xs, want d s xs → Can D a s xs)
    (k : Nat) (d : R) (s t : S) :
    protect D a want d s t → inspect D a want k d s t := by
  intro ok xs needed _ us sub _
  obtain ⟨u,tu,hit⟩ := ok xs needed (real d s xs needed)
  exact ⟨u,tu,fun e m => hit _ (sub m)⟩

/-- Same one-action channel, any finite physical continuation. The
full policy exists while its inspection fails at depth one. -/
theorem rejected {k : Nat} (positive : 0 < k) (bad : ¬ Helly D a (k+1)) :
    ∃ (L : Channel S PUnit PUnit PUnit) (X : Range S)
      (want : PUnit.{u+1} → S → List E → Prop),
      Physical D L ∧ Menu L requests ∧
      (∃ rule, Serves L requests (protect D a want) X rule) ∧
      ¬ through L requests (inspect D a want k) 1 X := by
  obtain ⟨xs,y,reach,ok,no,cut⟩ := falseAlarm positive bad
  let edge (s t : S) := s = D.root ∧ t = y
  let all : Range S := ⟨fun _ => True,D.root,trivial⟩
  let want (_ : PUnit.{u+1}) (s : S) (us : List E) := s = D.root ∧ us = xs
  have stay : HiddenMove.Closed edge all := fun _ _ _ _ => trivial
  refine ⟨channel edge,all,want,?_,?_,?_,?_⟩
  · rintro d s b t (eq | ⟨a',b'⟩)
    · exact eq ▸ Intrinsic.System.Reach.refl s
    · rw [a',b']
      exact reach
  · exact fun _ _ _ => ⟨[⟨⟩],fun ⟨⟩ _ => .head _⟩
  · apply (policyIff _ _ _ _).mp
    apply (responsibleIff _ _ stay (protect D a want ⟨⟩)).mpr
    rintro s _ t _ us ⟨rfl,rfl⟩ possible
    exact (no possible).elim
  · intro passes
    have first : advance (channel edge) requests (inspect D a want k) (fun _ => True) all := passes
    obtain ⟨_,_,safe,_⟩ := first ⟨⟩ trivial
    exact cut (safe D.root trivial y (.inr ⟨rfl,rfl⟩) xs ⟨rfl,rfl⟩ ok)

#print axioms gather
#print axioms falseAlarm
#print axioms witnessed
#print axioms rejected

end Overcheck
