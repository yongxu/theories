import TwoWholeFamilies

/-! A positive request at time two can force actual possession
at time zero. Neither the recipients nor the theorem take possession
of the initial stock for granted. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t g : State G} {n : ℕ}

/-- Even with full knowledge, each absent item has to be made. -/
theorem needTime (h : within s g n) : (g \ s).card ≤ n := by
  obtain ⟨L,k,goal⟩ := h
  obtain ⟨M,grow,len,eq⟩ := harvest (Subset.refl s) L
  have sub : g ⊆ run s M := by rw [eq]; exact (goal.trans (endSub ..)).trans subset_union_right
  obtain ⟨b,c⟩ := sizeOf grow
  have fits := card_le_card (sdiff_subset_sdiff sub (Subset.refl s))
  rw [card_sdiff_of_subset c] at fits
  omega

theorem serves.each (h : serves s t g n) : within s g n ∧ within t g n := by
  obtain ⟨_,left,right⟩ := h
  exact ⟨⟨_,size ..,left⟩,⟨_,size ..,right⟩⟩

omit [Group G] in
/-- Four disjoint pairs of new items cannot each have one
representative among only three new items. -/
theorem onePairAbsent {d e f g : State G} (out : Disjoint t (d ∪ e ∪ f ∪ g))
    (apart : Disjoint d e ∧ Disjoint (d ∪ e) f ∧ Disjoint (d ∪ e ∪ f) g)
    (small : (s \ t).card ≤ 3) :
    Disjoint d s ∨ Disjoint e s ∨ Disjoint f s ∨ Disjoint g s := by
  by_contra! bad
  have pos {u : State G} (notEmpty : ¬Disjoint u s) : 0 < (u ∩ s).card :=
    card_pos.mpr (not_disjoint_iff_nonempty_inter.mp notEmpty)
  have h1 := pos bad.1
  have h2 := pos bad.2.1
  have h3 := pos bad.2.2.1
  have h4 := pos bad.2.2.2
  have sub : (d ∪ e ∪ f ∪ g) ∩ s ⊆ s \ t := fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun m => disjoint_left.mp out m (mem_inter.mp h).1⟩
  have count := card_le_card sub
  have split (u v : State G) (h : Disjoint u v) :
      ((u ∪ v) ∩ s).card = (u ∩ s).card + (v ∩ s).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint
      (h.mono inter_subset_left inter_subset_left)]
  rw [split _ _ apart.2.2,split _ _ apart.2.1,split _ _ apart.1] at count
  omega

end JointDecision.Attempts.Futures
