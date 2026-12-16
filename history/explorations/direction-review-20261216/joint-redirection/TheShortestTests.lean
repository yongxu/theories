import CanTheEvidenceBeReturned

/-! The three kinds of duplicate suffice. An arbitrary adaptive strategy with the same guarantees and at most four steps can be replaced by one using just one new product. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {a b i j : G}

def restored (R : Rule G) (s : State G) (p : Plan G) (n : ℕ) :=
  safe R s n p ∧ leaves R s n p = s

def tests (R : Rule G) (s : State G) (p : Plan G) (n : ℕ) :=
  restored old s p n ∧ restored R s p n ∧ reads old s n p ≠ reads R s n p

theorem fourSuffice (h : FourSteps R s x y i j a b) :
    tests R s (tryTwo x y i j (returnIfNeeded a b)) 4 := by
  let t := insert (x*y) s
  have fst : applyRule R s (x,y) = t := (production R).fresh _ _ h.make h.fresh
  have old1 : applyRule old s (x,y) = t := (production old).fresh _ _ h.make h.fresh
  have again : enabled t x y := enabledMore (subset_insert ..) h.make
  have old2 : applyRule old t (x,y) = s := by
    rw [← old1,alwaysOld,alwaysOld,Composite.undo]
  have old3 : applyRule old s (i,j) = s := by rw [alwaysOld,step,if_neg h.missed]
  have snd : applyRule R t (x,y) = t := if_pos ⟨again,mem_insert_self ..,h.keep⟩
  have hit : applyRule R t (i,j) = t :=
    if_pos ⟨h.heard,mem_insert_of_mem h.old,h.unchanged⟩
  have can : enabled t a b := enabledMore (subset_insert ..) h.clear
  have gone : applyRule R t (a,b) = s := by
    have drop : R t (a,b) = false := h.lose
    simp only [applyRule,drop,Bool.false_eq_true,and_false,if_false,step,if_pos can,h.same]
    simp [t,Composite.flip,h.fresh]
  have hear : enabled t i j := h.heard
  have base : s ⊆ t := subset_insert ..
  simp only [tests,restored,safe,leaves,reads,tryTwo,returnIfNeeded,route,if_pos h.make,
    old1,old2,old3,fst,snd,hit,gone,if_pos again,if_neg h.missed,if_pos hear,
    hits,Concern.Arrangements.follow,safeguards,base,Subset.refl,decide_eq_true h.make,
    decide_eq_true again,decide_eq_false h.missed,decide_eq_true hear,decide_eq_true can]
  decide

theorem four_iff : (∃ n ≤ 4, ∃ p, tests R s p n) ↔ shortTestExists R s := by
  constructor
  · rintro ⟨n,short,p,⟨safeOld,kept⟩,⟨_,gaveBack⟩,diff⟩
    exact fourNecessary short safeOld kept gaveBack diff
  rintro ⟨x,y,i,j,a,b,h⟩
  exact ⟨4,le_rfl,_,fourSuffice h⟩

/-- Even with no restrictions on who participates, if a retained
product can never participate in a further retention, four attempts
can never both give the answer and put the stock back. -/
def noSecondUse (R : Rule G) :=
  ∀ (s : State G) x y i j, R s (x,y) → R s (i,j) → i ≠ x*y ∧ j ≠ x*y

theorem needFive (notAgain : noSecondUse R) (test : tests R s p n) : 5 ≤ n := by
  by_contra small
  obtain ⟨x,y,i,j,a,b,h⟩ := four_iff.mp (show ∃ m ≤ 4, ∃ q, tests R s q m from
    ⟨n,by omega,p,test⟩)
  obtain ⟨l,r⟩ := notAgain _ _ _ _ _ h.keep h.unchanged
  exact (differenceIsNew h.heard h.missed).elim l r

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
