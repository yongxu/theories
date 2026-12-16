import UntilItActs

/-! Both responses can be delayed. Compare the guarantee on every
finite prefix, not just the special schedule that fires them back
to back. The lengths here count contacts, not elapsed time. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def delayLimit (u : Bool) : Nat := if u then 5 else 4

set_option maxRecDepth 2500 in
theorem kept (u : Bool) :
    Pending (retained u) (secondAction u) (delayed u) ∧
    born (retained u) (secondAction u) = together := by
  cases u <;> simp only [scene_eq] <;> decide

theorem exact_finish (u : Bool) : Finishes (retained u) 11 (finalSet true ∪ finalSet false) := by
  obtain ⟨a,b⟩ := kept u
  have c : 10 + (harvest (born (retained u) (secondAction u))).card =
      weight (born (retained u) (secondAction u)) := by
    rw [b]
    exact beyond_both.2.2.2.2
  have q := a.finishes c
  rw [b,beyond_both.2.1] at q
  exact q

theorem after_first (u : Bool) (l : Script G) :
    (SharedRun twoOpen twoOpen.calls (firstAction u :: l) ↔ Ties.Local (retained u) l) ∧
    (Ties.Local (retained u) l →
      shareAfter twoOpen twoOpen.calls (firstAction u :: l) =
        (sceneAfter (retained u) l,(sceneAfter (retained u) l).calls)) := by
  have a : Stable (retained u) := .inr ⟨_,_,(kept u).1⟩
  have h := (actual_first u).1
  rw [SharedRun,shareAfter,(retained_only u).1,(retained_only u).2.1,
    and_iff_right (show Lit twoOpen twoOpen.calls (firstAction u) from ⟨h,h.1⟩)]
  exact a.coincide l

set_option maxRecDepth 2500 in
theorem lag (u : Bool) :
    (∀ l, SharedRun twoOpen twoOpen.calls (firstAction u :: l) → secondAction u ∉ l →
      l.length ≤ delayLimit u ∧ Ready (sceneAfter (retained u) l) (secondAction u)) ∧
    ∃ l, SharedRun twoOpen twoOpen.calls (firstAction u :: l) ∧
      secondAction u ∉ l ∧ l.length = delayLimit u := by
  simp only [(after_first _ _).1]
  exact (kept u).1.max_delay (by cases u <;> decide)

/-- Without any assumption that the second contact will be chosen
next (or chosen at all), every partial run has a completion. -/
theorem any_interleaving (u : Bool) {l : Script G}
    (h : SharedRun twoOpen twoOpen.calls (firstAction u :: l)) :
    l.length ≤ 11 ∧
    (Quiet (shareAfter twoOpen twoOpen.calls (firstAction u :: l)).1 ↔ l.length = 11) ∧
    ∃ r, SharedRun twoOpen twoOpen.calls (firstAction u :: (l ++ r)) ∧
      Quiet (shareAfter twoOpen twoOpen.calls (firstAction u :: (l ++ r))).1 ∧
      (l ++ r).length = 11 := by
  have k := (after_first u l).1.mp h
  have g := exact_finish u
  obtain ⟨_,r,c,v,_⟩ := g l k
  rw [(after_first u l).2 k]
  refine ⟨(g.bound k).1,(g.bound k).2,r,(after_first _ _).1.mpr c.1,?_,v⟩
  rw [(after_first _ _).2 c.1]; exact c.2

theorem both_regardless (u : Bool) {l : Script G}
    (h : SharedRun twoOpen twoOpen.calls (firstAction u :: l))
    (q : Quiet (shareAfter twoOpen twoOpen.calls (firstAction u :: l)).1) :
    let endAt := (shareAfter twoOpen twoOpen.calls (firstAction u :: l)).1
    (firstAction u :: l).length = 12 ∧ secondAction u ∈ l ∧
    endAt.here = finalSet true ∪ finalSet false ∧
    U ∈ endAt.here ∧ D ∈ endAt.here ∧ C ∈ endAt.here ∧ Y ∈ endAt.here := by
  have k := (after_first u l).1.mp h
  have n := ((any_interleaving u h).2.1).mp q
  have m : secondAction u ∈ l := by
    by_contra v
    have b := ((lag u).1 l h v).1
    have z : delayLimit u < 11 := by cases u <;> decide
    omega
  rw [(after_first u l).2 k] at q ⊢
  have f := ((exact_finish u).maximal ⟨k,q⟩).2
  obtain ⟨_,_,a,b,_,c,_⟩ := final_calculation true
  have d := (final_calculation false).2.2.2.2.2.2.mpr rfl
  dsimp only
  rw [f]
  exact ⟨congrArg Nat.succ n,m,rfl,mem_union_left _ a,mem_union_left _ b,
    mem_union_left _ (c.mpr rfl),mem_union_right _ d⟩

end Composite.Possibility.Four.Echo.Linked.Crossing
