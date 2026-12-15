import WithNothingNewToSee

/-! For hidden reachability we can erase withdrawals and repeated
births. The remaining actions are an actual subsequence, not just
an expression giving the same product. Equal final inventories
or preservation of future *requests* are not asserted. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s t : Scene H} {f g : Call H} {n : Nat} {l : Script H}

omit [DecidableEq H] in
theorem actors_also (d : s.here ⊆ t.here) (h : enabled s.here g.1 g.2) :
    enabled t.here g.1 g.2 := ⟨d h.1,d h.2.1,h.2.2⟩

theorem grow_here (h : enabled s.here g.1 g.2) (v : child g ∉ s.here) :
    (act s g).here = insert (child g) s.here := by rw [act,if_pos h,if_neg v];rfl

theorem extends_here (u : Plant s l) : s.here ⊆ (sceneAfter s l).here := by
  induction l generalizing s with
  | nil => exact Subset.rfl
  | cons g l ih =>
    refine Subset.trans ?_ (ih u.2.2)
    rw [grow_here u.1 u.2.1];exact subset_insert ..

theorem leaves_something_new (d : s.here ⊆ t.here) (q : ¬(act s g).here ⊆ t.here) :
    enabled s.here g.1 g.2 ∧ child g ∉ t.here := by
  constructor
  · by_contra h; rw [act,if_neg h] at q; exact q d
  · intro z
    apply q
    rw [act]
    split
    · split
      · exact Subset.trans (erase_subset _ _) d
      · exact insert_subset z d
    · exact d

theorem keep_fresh (a : Made s) (h : enabled s.here f.1 f.2) (w : Unnoticed f n s l)
    (b : Made t) (d : s.here ⊆ t.here) (k : atRange t f n = atRange s f n) :
    ∃ j, j.Sublist l ∧ Plant t j ∧ Unnoticed f n t j ∧
      (sceneAfter s l).here ⊆ (sceneAfter t j).here := by
  induction l generalizing s t with
  | nil => exact ⟨[],.slnil,trivial,trivial,d⟩
  | cons g l ih =>
    have m := a.after g
    have z := same_actors a m h w.1
    by_cases q : (act s g).here ⊆ t.here
    · obtain ⟨j,u,r,y,v⟩ := ih m z w.2 b q (k.trans w.1.symm)
      exact ⟨j,u.cons g,r,y,v⟩
    obtain ⟨p,x⟩ := leaves_something_new d q
    have v : child g ∉ s.here := fun r => x (d r)
    have p' := actors_also d p
    have u : ¬among g (reach t f n) := by
      rw [same_range a b h k]
      exact (unseen_fresh a h p v).mp w.1
    have r := (unseen_fresh b (actors_also d h) p' x).mpr u
    have e : (act s g).here ⊆ (act t g).here := by
      rw [grow_here p v,grow_here p' x];exact insert_subset_insert _ d
    obtain ⟨j,c,o,y,v'⟩ := ih m z w.2 (b.after g) e (r.trans (k.trans w.1.symm))
    exact ⟨g::j,c.cons_cons g,⟨p',x,o⟩,⟨r,y⟩,v'⟩

theorem births_enough (a : Made s) (h : enabled s.here f.1 f.2)
    (w : Unnoticed f n s l) :
    ∃ j, j.Sublist l ∧ Plant s j ∧ Unnoticed f n s j ∧
      (sceneAfter s l).here ⊆ (sceneAfter s j).here :=
  keep_fresh a h w a Subset.rfl rfl

end Composite.Ties.Return.Interval
