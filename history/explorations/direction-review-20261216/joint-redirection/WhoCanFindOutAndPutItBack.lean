import TestingWithoutLosingAnything

/-! Only a hit can make the missing product. Only a hit in the third place triggers cleanup. Specify the contacts by their products, not by the names in the two examples. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {a b i j r d : G}

def tryTwo (x y i j : G) (finishOnHit : Plan G) : Plan G :=
  .ask x y (.ask x y (.ask i j finishOnHit .stop) .stop) .stop

def returnIfNeeded (a b : G) : Plan G := .ask a b .stop .stop

structure Contrast (s : State G) (x y i j : G) : Prop where
  make : enabled s x y
  new : x*y ∉ s
  left : x*x = 1
  before : ¬enabled s i j
  after : enabled (insert (x*y) s) i j
  repeated : i*j ∈ s
  held : i*i = 1

structure Remove (s : State G) (z a b : G) : Prop where
  able : enabled s a b
  product : a*b = z
  changes : a*a ≠ 1

theorem oldThree (h : Contrast s x y i j) (q : Plan G) (k : ℕ) :
    let p := tryTwo x y i j q
    safe old s (k+3) p ∧ reads old s (k+3) p = [true,true,false] ∧
    leaves old s (k+3) p = s ∧ route old s (k+3) p = [(x,y),(x,y),(i,j)] := by
  have make := h.make
  have can := Composite.stay make
  have first : s ⊆ step s x y := by
    rw [step,if_pos make,Composite.flip,if_neg h.new]
    exact subset_insert ..
  have idle : step s i j = s := if_neg h.before
  have chosen : route old s (k+3) (tryTwo x y i j q) = [(x,y),(x,y),(i,j)] := by
    simp only [tryTwo,route,alwaysOld,if_pos make,if_pos can,Composite.undo,
      if_neg h.before]
    cases k <;> rfl
  simp only [safe,reads,leaves,chosen,safeguards,hits,Concern.Arrangements.follow,
    alwaysOld,Composite.undo,idle,decide_eq_true make,decide_eq_true can,decide_eq_false h.before]
  exact ⟨⟨Subset.refl _,first,Subset.refl _,Subset.refl _⟩,trivial,trivial,trivial⟩

theorem newSteps (h : Contrast s x y i j) :
    let t := insert (x*y) s
    enabled t x y ∧ applyRule involutiveLeft s (x,y) = t ∧
    applyRule involutiveLeft t (x,y) = t ∧ applyRule involutiveLeft t (i,j) = t := by
  have first : applyRule involutiveLeft s (x,y) = insert (x*y) s :=
    (production _).fresh _ _ h.make h.new
  have can := enabledMore (subset_insert (x*y) s) h.make
  refine ⟨can,first,?_,?_⟩
  · simp [applyRule,can,involutiveLeft,h.left]
  simp [applyRule,h.after,h.repeated,involutiveLeft,h.held]

theorem newThree (h : Contrast s x y i j) :
    let w := tryTwo x y i j .stop
    safe involutiveLeft s 3 w ∧ reads involutiveLeft s 3 w = [true,true,true] ∧
    leaves involutiveLeft s 3 w = insert (x*y) s := by
  obtain ⟨on,fst,snd,last⟩ := newSteps h
  simp only [safe,reads,leaves,tryTwo,route,if_pos h.make,if_pos on,
    fst,snd,last,safeguards,hits,Concern.Arrangements.follow,
    decide_eq_true h.make,decide_eq_true on,decide_eq_true h.after]
  exact ⟨⟨Subset.refl _,subset_insert ..,subset_insert ..,subset_insert ..⟩,trivial,trivial⟩

theorem newFour (h : Contrast s x y i j) (clear : Remove s (x*y) a b) :
    let w := tryTwo x y i j (returnIfNeeded a b)
    safe involutiveLeft s 4 w ∧ reads involutiveLeft s 4 w = [true,true,true,true] ∧
    leaves involutiveLeft s 4 w = s ∧
      route involutiveLeft s 4 w = [(x,y),(x,y),(i,j),(a,b)] := by
  obtain ⟨on,fst,snd,last⟩ := newSteps h
  have can := enabledMore (subset_insert (x*y) s) clear.able
  have gone : applyRule involutiveLeft (insert (x*y) s) (a,b) = s := by
    simp [applyRule,involutiveLeft,clear.changes,step,can,clear.product,Composite.flip,h.new]
  have chosen : route involutiveLeft s 4 (tryTwo x y i j (returnIfNeeded a b)) =
      [(x,y),(x,y),(i,j),(a,b)] := by
    simp only [tryTwo,returnIfNeeded,route,if_pos h.make,if_pos on,
      if_pos h.after,fst,snd,last]
  simp only [safe,reads,leaves,chosen,safeguards,hits,Concern.Arrangements.follow,
    fst,snd,last,gone,decide_eq_true h.make,decide_eq_true on,
    decide_eq_true h.after,decide_eq_true can]
  exact ⟨⟨Subset.refl _,subset_insert ..,subset_insert ..,subset_insert ..,Subset.refl _⟩,
    trivial,trivial,trivial⟩

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
