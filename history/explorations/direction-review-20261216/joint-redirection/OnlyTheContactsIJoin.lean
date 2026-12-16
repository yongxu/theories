import WhoCanFindOutAndPutItBack

/-! The observer can take part at every step. Let the first product return to its partner, and let the partner use the resulting product for cleanup. Remaining on the left throughout would reveal nothing. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

/-- Write t = x*r. Its third contact is (t,r); r can recover t
as the product of (r,t*r). -/
theorem changingSide {r : G} (on : enabled s x r) (out : x*r ∉ s)
    (old : (x*r)*r ∈ s) (initial : x*x = 1) (turn : (x*r)*(x*r) = 1)
    (different : r*r ≠ 1) :
    Contrast s x r (x*r) r ∧ Remove s (x*r) r (x*r*r) := by
  have back : r * (x*r) = x := by
    apply mul_left_cancel (a := x)
    rw [← mul_assoc,turn,initial]
  have freshSide : (x*r)*r ≠ r*(x*r) := by
    rw [back,mul_assoc]
    exact fun e => different (mul_left_cancel (e.trans (mul_one x).symm))
  have endHere : r * (x*r*r) = x*r := by rw [← mul_assoc,back]
  have can : r*(x*r*r) ≠ (x*r*r)*r := by
    rw [endHere,mul_assoc (x*r)]
    exact fun e => different (mul_left_cancel (e.symm.trans (mul_one (x*r)).symm))
  exact ⟨⟨on,out,initial,fun h => out h.1,
    ⟨mem_insert_self ..,mem_insert_of_mem on.2.1,freshSide⟩,old,turn⟩,
    ⟨⟨on.2.1,old,can⟩,endHere,different⟩⟩

/-- A proposed pair counts as a turn even if its contact fails. -/
def alwaysLeft (r : G) (L : Script G) := ∀ p ∈ L, p.1 = r
def involved (r : G) (L : Script G) := ∀ p ∈ L, p.1 = r ∨ p.2 = r

theorem atEveryStep {r : G} (h : Contrast s x r (x*r) r)
    (clear : Remove s (x*r) r (x*r*r)) :
    let p := tryTwo x r (x*r) r (returnIfNeeded r (x*r*r))
    safe old s 4 p ∧ safe involutiveLeft s 4 p ∧
    reads old s 4 p ≠ reads involutiveLeft s 4 p ∧
    leaves old s 4 p = s ∧ leaves involutiveLeft s 4 p = s ∧
    involved r (route old s 4 p) ∧ involved r (route involutiveLeft s 4 p) := by
  obtain ⟨os,orl,ol,op⟩ := oldThree h (returnIfNeeded r (x*r*r)) 1
  obtain ⟨ns,nrl,nl,np⟩ := newFour h clear
  refine ⟨os,ns,?_,ol,nl,?_,?_⟩
  · rw [orl,nrl]; decide
  · rw [op]; simp [involved]
  rw [np]; simp [involved]

theorem fixedSide {r : G} (diff : r*r ≠ 1) (only : alwaysLeft r (route old s n p)) :
    reads old s n p = reads involutiveLeft s n p := by
  induction n generalizing p s with
  | zero => rfl
  | succ n ih =>
    cases p with
    | stop => rfl
    | ask a b l m =>
      rw [route] at only
      have e : a = r := only _ (List.mem_cons_self ..)
      subst a
      have same : applyRule involutiveLeft s (r,b) = applyRule old s (r,b) := by
        simp [applyRule,involutiveLeft,diff,old]
      rw [alone,alone,same]
      exact congrArg _ (ih (s := applyRule old s (r,b)) (p := if enabled s r b then l else m)
        (fun a h => only a (List.mem_cons_of_mem _ h)))

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
