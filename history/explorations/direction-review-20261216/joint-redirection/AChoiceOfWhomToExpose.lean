import WhatProtectionCanHide

/-! An unknown law may retain all duplicates above the starting size and only a commuting class of products at exactly that size. For a plan that must return the stock, a single fixed exception then cannot provide evidence. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {C : G → Bool} {N : ℕ}

def selective (N : ℕ) (C : G → Bool) : Rule G :=
  fun s p => decide (N < s.card) || (decide (s.card = N) && C (p.1*p.2))

def abelian (C : G → Bool) := ∀ x y, C x → C y → x*y = y*x

theorem pastLimit (above : N < t.card) (C : G → Bool) (x y : G) :
    t ⊆ applyRule (selective N C) t (x,y) := by
  by_cases on : enabled t x y
  · by_cases here : x*y ∈ t
    · simp [applyRule,on,here,selective,above]
    rw [(production _).fresh _ _ on here]
    exact subset_insert ..
  simp [applyRule,step,on]

theorem withinLimit (finish : (leaves (selective N C) t n p).card ≤ N) :
    t.card ≤ N := by
  induction n generalizing p t with
  | zero => exact finish
  | succ k ih =>
    cases p with
    | stop => exact finish
    | ask x y l r =>
      by_contra! above
      have later := ih (t := applyRule (selective N C) t (x,y))
        (p := if enabled t x y then l else r) finish
      exact (not_lt_of_ge later) (lt_of_lt_of_le above (card_le_card (pastLimit above C x y)))

def coupled (N : ℕ) (C : G → Bool) (s t : State G) :=
  s = t ∨ ∃ z, z ∈ t ∧ C z ∧ t.card = N ∧ s = t.erase z

theorem sameNow (top : t.card ≤ N) :
    coupled N C (applyRule old t (x,y)) (applyRule (selective N C) t (x,y)) := by
  rw [alwaysOld]
  unfold applyRule
  split
  next h =>
    have eq : t.card = N ∧ C (x*y) = true := by
      simpa [selective,not_lt.mpr top] using h.2.2
    exact .inr ⟨_,h.2.1,eq.2,eq.1,by rw [step,if_pos h.1,Composite.flip,if_pos h.2.1]⟩
  exact .inl rfl

/-- Once the two paths differ, the smaller contains exactly the
protected items. The other cannot add a second exception, or erase
the one item that could distinguish it. -/
theorem quietStep (room : N ≤ P.card + 1)
    (zIn : z ∈ t) (tag : C z) (full : t.card = N) (inside : P ⊆ t.erase z)
    (can : enabled t x y)
    (keep : P ⊆ applyRule (selective N C) t (x,y))
    (endAt : (applyRule (selective N C) t (x,y)).card ≤ N) :
    applyRule (selective N C) t (x,y) = t ∧ C (x*y) = true ∧ x*y ∈ t := by
  have equal : P = t.erase z := by
    apply eq_of_subset_of_card_le inside
    rw [card_erase_of_mem zIn,full]
    omega
  have insideT : P ⊆ t := Subset.trans inside (erase_subset ..)
  have found : x*y ∈ t := by
    by_contra out
    rw [(production _).fresh _ _ can out,card_insert_of_notMem out,full] at endAt
    omega
  have pos : C (x*y) = true := by
    by_contra bad
    have no := Bool.eq_false_iff.mpr bad
    have erase : applyRule (selective N C) t (x,y) = step t x y := by
      simp [selective,applyRule,full,no]
    rw [erase] at keep
    have diff : x*y ≠ z := fun h => Bool.noConfusion (no.symm.trans (h.symm ▸ tag))
    exact notTheProduct can keep insideT (equal.symm ▸ mem_erase.mpr ⟨diff,found⟩)
  exact ⟨if_pos ⟨can,found,by simp [selective,full,pos]⟩,pos,found⟩

theorem pairedStep (comm : abelian C) (room : N ≤ P.card + 1)
    (linked : coupled N C s t) (inside : P ⊆ s) (top : t.card ≤ N)
    (keepOld : P ⊆ applyRule old s (x,y))
    (keep : P ⊆ applyRule (selective N C) t (x,y))
    (endAt : (applyRule (selective N C) t (x,y)).card ≤ N) :
    (enabled s x y ↔ enabled t x y) ∧
      coupled N C (applyRule old s (x,y)) (applyRule (selective N C) t (x,y)) := by
  rcases linked with rfl | ⟨z,here,tag,full,rfl⟩
  · exact ⟨Iff.rfl,sameNow top⟩
  by_cases yes : enabled t x y
  · obtain ⟨same,member,found⟩ := quietStep room here tag full inside yes keep endAt
    have l : x ≠ z := by
      rintro rfl
      exact (new_partners yes.2.2).1 (comm _ _ tag member)
    have r : y ≠ z := by
      rintro rfl
      exact (new_partners yes.2.2).2 (comm _ _ member tag)
    have on : enabled (t.erase z) x y :=
      ⟨mem_erase.mpr ⟨l,yes.1⟩,mem_erase.mpr ⟨r,yes.2.1⟩,yes.2.2⟩
    have equal : P = t.erase z := by
      apply eq_of_subset_of_card_le inside
      rw [card_erase_of_mem here,full]
      omega
    rw [alwaysOld] at keepOld
    have use : x*y = z := by
      by_contra h
      exact notTheProduct on keepOld inside (equal.symm ▸ mem_erase.mpr ⟨h,found⟩)
    refine ⟨iff_of_true on yes,.inl ?_⟩
    rw [same,alwaysOld,step,if_pos on,use,Composite.flip,if_neg (show z ∉ t.erase z by simp),
      insert_erase here]
  have miss : ¬enabled (t.erase z) x y := fun h => yes (enabledMore (erase_subset ..) h)
  refine ⟨iff_of_false miss yes,?_⟩
  simp only [applyRule,miss,yes,false_and,if_false,step]
  exact .inr ⟨z,here,tag,full,rfl⟩

theorem paired (comm : abelian C) (room : N ≤ P.card + 1)
    (linked : coupled N C s t)
    (keepOld : safeguards old P s (route old s n p))
    (keep : safeguards (selective N C) P t (route (selective N C) t n p))
    (endAt : (leaves (selective N C) t n p).card ≤ N) :
    reads old s n p = reads (selective N C) t n p := by
  induction n generalizing s t p with
  | zero => rfl
  | succ k ih =>
    cases p with
    | stop => rfl
    | ask x y l r =>
      rw [route,safeguards] at keepOld keep
      have small : (leaves (selective N C) (applyRule (selective N C) t (x,y)) k
        (if enabled t x y then l else r)).card ≤ N := endAt
      obtain ⟨same,after⟩ := pairedStep comm room linked keepOld.1 (withinLimit endAt)
        (atStart keepOld.2) (atStart keep.2) (withinLimit small)
      simp only [alone,same]
      have rest := keepOld.2
      simp only [same] at rest
      exact congrArg _ (ih after rest keep.2 small)

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
