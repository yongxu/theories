import ExistingContacts

/-! Asking separately about old links changes what a single
concession can achieve. This is not a double count of (x,y) and (y,x):
even the unordered endpoints in the two witnesses differ. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {d : Scene s} {x : G} {W : Scene s → Prop}

theorem twoLinks (cost : costly d) (act : x ∈ actsWith s d.goal) :
    ∃ i j : Link s, i ≠ j ∧ touches i x ∧ touches j x := by
  obtain ⟨closed,_,_⟩ := (lossExactly (Subset.refl _) d.absent d.attainable).mp cost
  obtain ⟨here,live⟩ := mem_filter.mp act
  obtain ⟨l,r⟩ := closed x here live
  let i : Link s := ⟨{x,x*d.goal},original.mpr
    ⟨_,_,rfl,here,l,(new_partners live).1⟩⟩
  let j : Link s := ⟨{x,d.goal*x},original.mpr
    ⟨_,_,rfl,here,r,(new_partners live.symm).2.symm⟩⟩
  refine ⟨i,j,?_,mem_insert_self ..,mem_insert_self ..⟩
  intro same
  have m : x*d.goal ∈ i.val := by simp [i]
  rw [same] at m
  have eq := (mem_insert.mp m).resolve_left (different live).1.symm
  exact live (mem_singleton.mp eq)

def relations (W : Scene s → Prop) := guarantees W (touches (s := s))

theorem visibleInRelations (w : W d) (cost : costly d) :
    fixedByStructure (relations W) := by
  apply (recognizableByCoverage _ _).mpr
  intro omitted
  refine ⟨d,w,cost,?_⟩
  intro x m
  obtain ⟨i,j,ne,l,r⟩ := twoLinks cost m
  by_cases hit : i = omitted
  · subst omitted;exact ⟨j,Ne.symm ne,r⟩
  exact ⟨i,hit,l⟩

theorem sameFullDifferentParts (cost : costly d) :
    ¬fixedByStructure (individual (one d)) ∧ fixedByStructure (relations (one d)) ∧
    ∀ l r : Plan G,
      (keptDuring s s (path s d.limit l) ∧
       keptDuring s (insert d.goal s) (path (insert d.goal s) d.limit r)) ↔
      (∀ k ≤ d.limit, ∀ i : Link s, able (finish s k l) i) ∧
      (∀ k ≤ d.limit, ∀ i : Link s, able (finish (insert d.goal s) k r) i) :=
  ⟨oneNotEnough cost,visibleInRelations (W := one d) rfl cost,bothStarts d⟩

end JointDecision.Attempts.Futures.Handoff
