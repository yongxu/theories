import KeptApart

/-! Apply the port test at the time a mark is issued. Old marks
and those passed on directly by a marked contact are unchanged.
In particular this is not a rule for safe use after an arbitrary delay. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
  {p : H} {b : Marks H} {l : Script H}

def onLoss (s : Scene H) (b : Marks H) (p : H) :=
  (b.filter fun e => ¬touches p e) ∪ selective s p

abbrev forward (s : Scene H) (b : Marks H) (e : Call H) := dispatch onLoss s b e

theorem fewer (s : Scene H) (b : Marks H) (p : H) :
    onLoss s b p ⊆ sever s b p := by
  intro e u
  rcases mem_union.mp u with a|a
  · obtain ⟨h,t⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_union_left _ h,t⟩
  · have k := (pass_exact.mp a).1
    rw [sever,empty_union] at k
    obtain ⟨h,t⟩ := mem_filter.mp k
    exact mem_filter.mpr ⟨mem_union_right _ h,t⟩

theorem fewer_each (s : Scene H) (b : Marks H) (e : Call H) :
    forward s b e ⊆ conduct s b e := by
  unfold forward conduct dispatch
  split
  · split
    · exact fewer ..
    · exact Subset.refl _
  · exact Subset.refl _

theorem move_all (h : Ready s e) : forward s s.calls e = (act s e).calls := by
  apply Subset.antisymm
  · exact (fewer_each ..).trans (after_action (Subset.refl _) _)
  rw [forward,dispatch,act,if_pos h.2,if_pos h.2]
  simp only [if_pos h.1]
  split
  · exact subset_union_left
  · exact Subset.refl _

def marksAfter (s : Scene H) (b : Marks H) : Script H → Marks H
  | [] => b
  | f::r => marksAfter (act s f) (forward s b f) r

theorem dormant (h : Cold s l) : marksAfter s ∅ l = ∅ := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    have q := fewer_each s ∅ f
    rw [quiet_conduct h.1,subset_empty] at q
    rw [marksAfter,q,ih h.2]

def Fires (s : Scene H) (b : Marks H) : Script H → Prop
  | [] => True
  | f::r => Lit s b f ∧ Fires (act s f) (forward s b f) r

def Over (s : Scene H) (b : Marks H) (l : Script H) :=
  Fires s b l ∧ options (sceneAfter s l) ∩ marksAfter s b l = ∅

theorem internal_iff (s : Scene H) (l : Script H) :
    Fires s s.calls l ↔ Local s l := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    rw [Fires,Local]
    constructor
    · rintro ⟨⟨h,_⟩,u⟩
      rw [move_all h] at u
      exact ⟨h,(ih _).mp u⟩
    · rintro ⟨h,u⟩
      rw [move_all h]
      exact ⟨⟨h,h.1⟩,(ih _).mpr u⟩

theorem over_iff (h : b = s.calls) (l : Script H) : Over s b l ↔ Complete s l := by
  rw [h,Over,internal_iff,Complete]
  apply and_congr_right
  intro a
  have g : marksAfter s s.calls l = (sceneAfter s l).calls := by
    clear h
    induction l generalizing s with
    | nil => rfl
    | cons e l ih => rw [marksAfter,move_all a.1,sceneAfter,ih a.2]
  rw [g,Quiet,options,inter_eq_left.mpr (filter_subset _ _)]

theorem not_started {p : H} (h : selective s p = ∅)
    (f : Fires (remove s p) (onLoss s ∅ p) l) : l = [] := by
  cases l
  · rfl
  · have a := f.1.2
    simp [onLoss,h] at a

end Composite.Ties
