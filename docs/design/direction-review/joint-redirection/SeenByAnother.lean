import WhatWasPresent

/-! What can someone who arrives later distinguish using only the
next hit or miss? Within one reversible component, the complete table
of one-call answers separates the states. We need no list of the
materials and no observation of which earlier removals were made. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t u : State G} {z : G}

def sameHits (s t : State G) := ∀ x y, enabled s x y ↔ enabled t x y
def connected (s t : State G) := ∃ L, run s L = t

theorem connected.symm : connected s t → connected t s := by
  rintro ⟨L,rfl⟩
  exact ⟨L.reverse,rewind ..⟩

theorem connected.trans : connected s t → connected t u → connected s u := by
  rintro ⟨L,rfl⟩ ⟨R,rfl⟩
  exact ⟨L ++ R,Composite.append ..⟩

theorem connected.after (p : Plan G) (n : ℕ) : connected s (finish s n p) :=
  ⟨_,rfl⟩

/-- A present item invisible to all current contacts cannot
disappear. Everything later formed still commutes with it. -/
theorem isolated (has : z ∈ s) (quiet : ∀ x ∈ s, x*z = z*x) (L : Script G) :
    z ∈ run s L := by
  induction L generalizing s with
  | nil => exact has
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    rw [run]
    by_cases on : enabled s x y
    · have cx := quiet x on.1
      have cy := quiet y on.2.1
      have ne : z ≠ x*y := by
        rintro rfl
        exact (new_partners on.2.2).1 cx
      refine ih ((notChanged s ne).mpr has) ?_
      intro u h
      by_cases e : u = x*y
      · rw [e,mul_assoc,cy,← mul_assoc,cx,mul_assoc]
      exact quiet _ ((notChanged s e).mp h)
    rw [step,if_neg on]
    exact ih has quiet

theorem remembered (way : connected s t) (has : z ∈ s) (gone : z ∉ t) :
    ∃ x, enabled s x z ∧ ¬enabled t x z := by
  obtain ⟨L,rfl⟩ := way
  by_contra! no
  apply gone (isolated has _ L)
  intro x h
  by_contra neq
  exact gone (no x ⟨h,has,neq⟩).2.1

theorem equalOfHits (way : connected s t) : sameHits s t ↔ s = t := by
  refine ⟨fun agree => ?_, by rintro rfl; exact fun _ _ => Iff.rfl⟩
  ext z
  constructor
  · intro h
    by_contra no
    obtain ⟨x,on,off⟩ := remembered way h no
    exact off ((agree x z).mp on)
  intro h
  by_contra no
  obtain ⟨x,on,off⟩ := remembered way.symm h no
  exact off ((agree x z).mpr on)

end JointDecision.Attempts.Futures
