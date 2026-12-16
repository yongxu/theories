import WhatEachPlanLeaves

/-! A participant identity is required only up to differences in
what can actually be kept. Here the number of distinct maximal
responses is exactly the number of participating operations. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Blind
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {d : Scene s} {B : Type v}

/-- A table supplies a plan for each realizable bundle. No
opportunity is lost on either branch unless the request allows it. -/
def sufficientTable (d : Scene s) (f : B → Plan G) :=
  ∀ q, admits d q → ∃ b, succeeds d (f b) ∧ ∀ i, q i → kept d (f b) i

theorem tableIff (cost : costly d) (f : B → Plan G) :
    sufficientTable d f ↔
      ∀ x : Partner d, ∃ b, succeeds d (f b) ∧ kept d (f b) = rest x := by
  constructor
  · intro h x
    obtain ⟨b,ok,preserved⟩ := h _ (largest cost x).property
    exact ⟨b,ok,maximal cost x ok preserved⟩
  intro all q good
  obtain ⟨x,inc⟩ := (classification cost q).mp good
  obtain ⟨b,ok,eq⟩ := all x
  exact ⟨b,ok,by rw [eq];exact inc⟩

theorem sameIdentity (cost : costly d) {x y : Partner d} (e : rest x = rest y) :
    x = y := leavesOnlyOne cost (fun _ h => by rw [← e]; exact h)

theorem necessarySize (cost : costly d) {f : B → Plan G} (h : sufficientTable d f) :
    ∃ g : Partner d → B, Function.Injective g := by
  choose g yes using (tableIff cost f).mp h
  refine ⟨g,fun x y e => sameIdentity cost ?_⟩
  exact (yes x).2.symm.trans ((congrArg (fun i => kept d (f i)) e).trans (yes y).2)

theorem enough (cost : costly d) :
    ∃ f : Partner d → Plan G, sufficientTable d f ∧ ∀ i, reunited d (f i) := by
  choose f meets using physically cost
  exact ⟨f,(tableIff cost f).mpr (fun x => ⟨x,(meets x).1.succeeds,(meets x).2⟩),
    fun i => (meets i).1⟩

/-- Can two *distinct* observed patterns lose a common old contact?
The labels of the materials are not used in this comparison. -/
def overlap {I : Type u} (a b : I → Prop) :=
  a ≠ b ∧ ∃ i, ¬a i ∧ ¬b i

theorem concur (cost : costly d) (x y : Partner d) :
    overlap (rest x) (rest y) ↔ enabled s x.val.val y.val.val := by
  constructor
  · rintro ⟨diff,i,l,r⟩
    have ne : x.val.val ≠ y.val.val :=
      fun h => diff (congrArg _ (show x = y from Subtype.ext (Subtype.ext h)))
    have eq := determined ne i (Classical.byContradiction l) (Classical.byContradiction r)
    obtain ⟨a,b,h,_,_,act⟩ := original.mp i.property
    have L : x.val.val ∈ ({a,b} : State G) := by rw [← h,eq]; simp
    have R : y.val.val ∈ ({a,b} : State G) := by rw [← h,eq]; simp
    simp only [mem_insert,mem_singleton] at L R
    refine ⟨x.val.property,y.val.property,?_⟩
    rcases L with j|j <;> rcases R with k|k <;> rw [j,k]
    · exact (ne (j.trans k.symm)).elim
    · exact act
    · exact act.symm
    exact (ne (j.trans k.symm)).elim
  intro live
  let i : Link s := ⟨{x.val.val,y.val.val},original.mpr ⟨_,_,rfl,live⟩⟩
  exact ⟨fun eq => live.2.2 (by rw [sameIdentity cost eq]),i,
    fun h => h (mem_insert_self ..),fun h => h (by simp [around,touches,i])⟩

end JointDecision.Attempts.Futures.Handoff.Blind
