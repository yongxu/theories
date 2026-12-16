import WhatTheOrderCosts

/-! A sufficient certificate against creating a new invitation even when some calls can remove other calls. It needs no assumption that all callers survive. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

/-- A product may itself be an endpoint. Forbid just the two incidences
needed to make an invitation at a loss, also on any new parent pair. -/
def NoFurtherOffers (s : Scene H) :=
  s.later = ∅ ∧
  ∀ f ∈ s.calls, ∀ g ∈ s.parents ∪ s.calls, touches (child f) g →
    ¬touches (otherEnd (child f) g) f

instance (s : Scene H) : Decidable (NoFurtherOffers s) := by
  unfold NoFurtherOffers; infer_instance

theorem Settling.fits (k : Settling s) : NoFurtherOffers s := by
  refine ⟨k.1,fun f m g n h => ?_⟩
  rcases mem_union.mp n with p|p
  · exact k.2.2 f m g p h
  exact (k.2.1 f m g p h).elim

theorem NoFurtherOffers.noJoin (a : NoFurtherOffers s) (m : e ∈ s.calls) :
    joins s e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j p
  obtain ⟨q,h,v⟩ := mem_filter.mp (mem_product.mp p).1
  exact a.2 e m j.1 (mem_union_left _ q) h v

theorem NoFurtherOffers.afterOne (a : NoFurtherOffers s) (r : Ready s e) :
    let t := act s e
    t.later = ∅ ∧ t.calls ⊆ s.calls ∧ t.parents ⊆ insert e s.parents ∧
    t.cuts ⊆ insert e s.cuts := by
  dsimp only
  rw [act,if_pos r.2]
  split
  · simp only [cut,a.noJoin r.1,remove,filter_empty,image_empty,union_empty,a.1]
    exact ⟨trivial,filter_subset _ _,(filter_subset _ _).trans (subset_insert _ _),filter_subset _ _⟩
  · simp only [born,a.1,filter_empty,image_empty,union_empty]
    exact ⟨trivial,erase_subset _ _,Subset.refl _,(erase_subset _ _).trans (subset_insert _ _)⟩

theorem NoFurtherOffers.next (a : NoFurtherOffers s) (r : Ready s e) :
    NoFurtherOffers (act s e) := by
  obtain ⟨later,u,v,_⟩ := a.afterOne r
  refine ⟨later,fun f m g n => a.2 f (u m) g ?_⟩
  rcases mem_union.mp n with p|p
  · rcases mem_insert.mp (v p) with rfl|q
    · exact mem_union_right _ r.1
    exact mem_union_left _ q
  exact mem_union_right _ (u p)

theorem NoFurtherOffers.bound (a : NoFurtherOffers s) (z : Local s l) :
    let t := sceneAfter s l
    t.calls ⊆ s.calls ∧ t.cuts ⊆ s.cuts ∪ s.calls ∧
      t.here ⊆ s.here ∪ s.calls.image child := by
  induction l generalizing s with
  | nil =>
    exact ⟨Subset.refl _,subset_union_left,subset_union_left⟩
  | cons e l ih =>
    obtain ⟨r,p⟩ := z
    obtain ⟨_,less,_,cuts⟩ := a.afterOne r
    obtain ⟨c,d,i⟩ := ih (a.next r) p
    refine ⟨c.trans less,d.trans ?_,i.trans ?_⟩
    · intro f k
      rcases mem_union.mp k with m|m
      · rcases mem_insert.mp (cuts m) with rfl|h
        · exact mem_union_right _ r.1
        exact mem_union_left _ h
      exact mem_union_right _ (less m)
    · intro y k
      rcases mem_union.mp k with m|m
      · by_cases eq : y = child e
        · exact mem_union_right _ (mem_image.mpr ⟨e,r.1,eq.symm⟩)
        rw [matter,step,if_pos r.2] at m
        exact mem_union_left _ ((other _ eq).mp m)
      obtain ⟨g,v,h⟩ := mem_image.mp m
      exact mem_union_right _ (mem_image.mpr ⟨g,less v,h⟩)

end Composite.Ties.Returns
