import WhatTheQuestionDisturbs

/-! No test or record is specified. A nonconstant target can only
be served by a contact with an optional item whose presence tracks
that target. Opposite answers can cost a lost old opportunity. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

def possible (T : State G → Prop) (P R : State G) (z : G) :=
  ∃ p, ∀ t, T t → meets P R t z p

def sameOn (T : State G → Prop) (z w : G) :=
  ∀ t, T t → (z ∈ t ↔ w ∈ t)

def oppositeOn (T : State G → Prop) (z w : G) :=
  ∀ t, T t → (z ∈ t ↔ w ∉ t)

def criterion (s H P R : State G) (T : State G → Prop) (z : G) :=
  (∀ t, T t → z ∈ t) ∨ (∀ t, T t → z ∉ t) ∨
    ∃ w ∈ H, ∃ r ∈ actsWith s w, r ∉ P ∧
      (sameOn T z w ∨ (oppositeOn T z w ∧ r ∉ R))

theorem needsRelation (m : Alternatives s H) (hz : z ∈ H)
    (fits : ∀ t, T t → between s H t) (ok : possible T P R z) :
    criterion s H P R T z := by
  obtain ⟨tree,joint⟩ := ok
  by_cases all : ∀ t, T t → z ∈ t
  · exact .inl all
  by_cases none : ∀ t, T t → z ∉ t
  · exact .inr (.inl none)
  push Not at all none
  obtain ⟨a,ha,gone⟩ := all
  obtain ⟨b,hb,found⟩ := none
  cases tree with
  | stop => exact (gone (joint a ha).1.1).elim
  | ask x y p q =>
    have tracks : ∀ t, T t → ∀ v, T v → (enabled t x y ↔ enabled v x y) →
        (z ∈ t ↔ z ∈ v) := fun t ht v hv =>
      firstAnswer (independent m hz (fits t ht) (fits v hv))
        (joint t ht).1.1 (joint v hv).1.1
    have diff : ¬(enabled a x y ↔ enabled b x y) :=
      fun eq => gone ((tracks a ha b hb eq).mpr found)
    have proof (i j : State G) (hi : T i) (hj : T j)
        (hit : enabled i x y) (miss : ¬enabled j x y) :
        criterion s H P R T z := by
      obtain ⟨w,hw,cost,signal⟩ := exposes m (fits _ hi) (fits _ hj) hit miss
      have old := (mem_filter.mp cost).1
      have pay := mustPayHere (joint i hi) hit ((fits _ hi).1 old)
        (fun e => disjoint_left.mp m.apart old (e ▸ hz))
      refine .inr (.inr ⟨w,hw,x*y,cost,pay.1,?_⟩)
      have change : ¬(z ∈ i ↔ z ∈ j) := by
        intro same
        have linked (t : State G) (h : T t) : z ∈ t ↔ z ∈ i := by
          by_cases call : enabled t x y
          · exact tracks t h i hi (iff_of_true call hit)
          exact (tracks t h j hj (iff_of_false call miss)).trans same.symm
        exact gone ((linked _ ha).mpr ((linked _ hb).mp found))
      by_cases present : z ∈ i
      · have absent : z ∉ j := fun yes => change (iff_of_true present yes)
        left
        intro t ht
        rw [← signal t (fits _ ht)]
        by_cases call : enabled t x y
        · exact (tracks _ ht i hi (iff_of_true call hit)).trans (iff_of_true present call)
        exact (tracks _ ht j hj (iff_of_false call miss)).trans (iff_of_false absent call)
      right
      have there : z ∈ j := Classical.byContradiction fun no => change (iff_of_false present no)
      refine ⟨?_,pay.2 present⟩
      intro t ht
      rw [← signal t (fits _ ht)]
      by_cases call : enabled t x y
      · exact (tracks _ ht i hi (iff_of_true call hit)).trans
          (iff_of_false present (not_not.mpr call))
      exact (tracks _ ht j hj (iff_of_false call miss)).trans (iff_of_true there call)
    by_cases on : enabled a x y
    · exact proof a b ha hb on (fun e => diff (iff_of_true on e))
    exact proof b a hb ha (Classical.byContradiction fun e => diff (iff_of_false on e)) on

end JointDecision.Attempts.Futures.Handoff.Several
