import ActOnTheReport
import LostParent

/-! What a *whole* contact order can or cannot change.
A sufficient structural condition: no waiting ends, no product is a
participant of another call, and no surviving birth at which that
product had a co-parent taking part in the call. Different calls may
share participants or products. Orientations need not be symmetric. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e f : Call H}

def Settling (s : Scene H) :=
  s.later = ∅ ∧
  (∀ e ∈ s.calls, ∀ f ∈ s.calls, ¬ touches (child e) f) ∧
  (∀ e ∈ s.calls, ∀ f ∈ s.parents, touches (child e) f → ¬ touches (otherEnd (child e) f) e)

instance (s : Scene H) : Decidable (Settling s) := by unfold Settling; infer_instance

theorem Settling.none (a : Settling s) (h : e ∈ s.calls) : joins s e = ∅ := by
  have k : s.parents.filter (fun f => touches (child e) f ∧
      touches (otherEnd (child e) f) e) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f b
    obtain ⟨p,t,u⟩ := mem_filter.mp b
    exact a.2.2 e h f p t u
  simp [joins,k]

theorem Settling.unchanged (a : Settling s) (h : Ready s e) (g : f ∈ s.calls) :
    enabled (act s e).here f.1 f.2 ↔ enabled s.here f.1 f.2 := by
  have b := a.2.1 e h.1 f g
  rw [matter,step,if_pos h.2]
  simp only [enabled,other _ (show f.1 ≠ e.1*e.2 from fun u => b (.inl u)),
    other _ (show f.2 ≠ e.1*e.2 from fun u => b (.inr u))]

theorem Settling.change (a : Settling s) (h : Ready s e) :
    (act s e).later = ∅ ∧
    (act s e).parents ⊆ insert e s.parents ∧
    (act s e).calls = if child e ∈ s.here then s.calls else s.calls.erase e := by
  have b : s.calls.filter (fun f => ¬touches (child e) f) = s.calls :=
    filter_true_of_mem (a.2.1 e h.1)
  rw [act,if_pos h.2]
  split
  · simp only [cut,a.none h.1,remove,filter_empty,image_empty,union_empty,a.1,b,
      and_true,true_and]
    exact (filter_subset _ _).trans (subset_insert _ _)
  · simp [born,a.1]

theorem Settling.remains (a : Settling s) (h : Ready s e) : Settling (act s e) := by
  obtain ⟨c,p,k⟩ := a.change h
  have sub : (act s e).calls ⊆ s.calls := by
    rw [k]; split
    · exact Subset.refl _
    · exact erase_subset _ _
  refine ⟨c,fun f b g t => a.2.1 f (sub b) g (sub t),?_⟩
  intro f b g t u
  rcases mem_insert.mp (p t) with rfl|v
  · exact (a.2.1 f (sub b) g h.1 u).elim
  exact a.2.2 f (sub b) g v u

theorem Settling.available (a : Settling s) (h : Ready s e) :
    options (act s e) =
      if child e ∈ s.here then options s else (options s).erase e := by
  have expand {t : Scene H} (f : Call H) : f ∈ options t ↔
      f ∈ t.calls ∧ enabled t.here f.1 f.2 := ready_iff.symm
  ext f
  rw [expand,(a.change h).2.2]
  split
  · rw [expand]; exact and_congr_right (fun b => a.unchanged h b)
  · rw [mem_erase,mem_erase,expand,and_assoc]
    exact and_congr_right (fun _ => and_congr_right (fun b => a.unchanged h b))

/-- The current set of components together with every product still on offer. -/
def harvest (s : Scene H) := s.here ∪ (options s).image child
def weight (s : Scene H) := s.here.card + 2 * (options s).card

theorem Settling.step_law (a : Settling s) (h : Ready s e) :
    harvest (act s e) = harvest s ∧ weight (act s e) + 1 = weight s := by
  have k := ready_iff.mp h
  unfold harvest weight
  rw [a.available h,matter,step,if_pos h.2]
  change flip (child e) s.here ∪ _ = _ ∧ (flip (child e) s.here).card + _ + 1 = _
  unfold flip
  split
  next p =>
    refine ⟨?_,?_⟩
    · have u := mem_image_of_mem child k
      ext x
      simp only [mem_union,mem_erase]
      grind
    · have q := card_erase_add_one p
      omega
  next p =>
    refine ⟨?_,?_⟩
    · have u : insert (child e) (((options s).erase e).image child) = (options s).image child := by
        rw [← image_insert,insert_erase k]
      rw [insert_union,← union_insert, u]
    · rw [card_insert_of_notMem p]
      have q := card_erase_add_one k
      omega

end Composite.Ties
