import WhichRecordRemains

/-! The response at v is the same in both histories. The two actors
that will remove y have identical incident records at decision time. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {w : Trial H} (h : Valid w)
  {q : H} (k : Pairing w q) (recent i : Bool)
include h k

omit h in
theorem Pairing.carrying_q : (w.x,q) ∈ w.neighbors q recent := by
  apply mem_insert_of_mem
  exact (w.kept_iff ..).mpr ⟨(w.residual_iff ..).mpr (.inr ⟨_,k.meets.1,rfl⟩),
    .inr (fun e => k.apart (congrArg Prod.snd e))⟩

theorem Valid.shares_here : eligible i (w.onDeck q recent) q w.last := by
  obtain ⟨x,_,z,_⟩ := h.lies_apart k.meets.1
  have m := k.carrying_q recent
  have u : (w.x,q) ∈ (w.onDeck q recent).parents :=
    (h.deck_parents k recent _).mpr (.inr (.inr m))
  refine ⟨by simp [last,in_place,Ne.symm x,Ne.symm z],?_⟩
  split
  · exact ⟨_,u,.inr rfl,by simp [otherEnd,Ne.symm x,last,in_place]⟩
  · refine ⟨(w.x,q),mem_filter.mpr ⟨u,?_⟩,.inr rfl⟩
    rw [h.leave]
    exact h.neighbor_free k recent _ m

theorem Valid.still_happens :
    enabled (w.edge q recent).here (w.retell q).reply.1 (w.retell q).reply.2 ∧
    child (w.retell q).reply ∈ (w.edge q recent).here ∧
    Visible (bare (w.edge q recent).here (w.edge q recent).parents) (w.retell q).reply := by
  have a : (w.left {q}).here ⊆ (w.edge q recent).here :=
    erase_subset_erase _ (subset_insert _ _)
  have b := h.can_enter k.meets (p := {q}) (mem_singleton_self _)
  refine ⟨⟨a b.1,a b.2.1,b.2.2⟩,a (h.candidate_left _ k.member).1,?_⟩
  intro _ _
  have d : w.together q ∈ (view (bare (w.edge q recent).here (w.edge q recent).parents)
      (pair (w.retell q).reply)).parents :=
    mem_filter.mpr ⟨mem_insert_self ..,.inr (.inl (mem_insert_of_mem (mem_singleton_self _)))⟩
  have y : child (w.retell q).reply ∈ family (w.together q) :=
    mem_insert_of_mem (mem_insert_self ..)
  exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨_,d,y⟩))))

theorem Valid.common_opening :
    go (full i) (w.onDeck q recent) w.last = (w.edge q recent,{(w.retell q).reply}) := by
  have t : (w.onDeck q recent).parents.filter (fun f => touches (child w.last) f ∧
      eligible i (w.onDeck q recent) (otherEnd (child w.last) f) w.last) = {(w.v,q)} := by
    ext f
    rw [mem_filter,h.deck_parents k recent,h.leave,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|m,p,y⟩
      · rfl
      · rw [show otherEnd w.v w.first = w.x from away _ h.separate.2.2.1 rfl] at y
        exact (y.1 ((in_place ..).mpr (.inl rfl))).elim
      · exact ((h.neighbor_free k recent _ m).1 p).elim
    · rintro rfl
      exact ⟨.inl rfl,.inl rfl,by simpa [otherEnd] using h.shares_here k recent i⟩
  have v : offered i (w.onDeck q recent) w.last = {(w.retell q).reply} := by
    rw [offered,t,h.leave]
    simp [substitute,otherEnd,place,child,retell,reply]
  obtain ⟨a,b,_⟩ := h.earlier_break k recent
  obtain ⟨c,n,l⟩ := w.empty_deck q recent
  rw [go,only_immediate _ _ c n l,h.deck_clears k]
  exact congrArg (Prod.mk _) (a_single_reply i v a b (by
    rw [h.deck_clears k]; exact (h.still_happens k recent).1))

theorem Valid.their_view :
    view (w.edge q false) (pair (w.retell q).reply) =
      view (w.edge q true) (pair (w.retell q).reply) := by
  have n : w.x*w.strike q ≠ w.v*q := by
    intro u
    exact k.meets.2.1 (mem_union_right _ (mem_image.mpr ⟨_,k.member,u⟩))
  have v : w.x*w.strike q ≠ q := fun e => (h.off k.member).2.2.2.2 (e.symm ▸ k.meets.1)
  have a : w.x ∉ pair (w.retell q).reply := by
    simp [pair,retell,reply,Ne.symm k.meets.outside.1,Ne.symm (h.lies_apart k.meets.1).1]
  have b : w.strike q ∉ pair (w.retell q).reply := by
    have z : w.strike q ≠ w.v*q := fun y => k.meets.outside.2.2.2 (y ▸ k.member)
    simp [pair,retell,reply,z,Ne.symm k.apart]
  have z : child (w.x,w.strike q) ∉ pair (w.retell q).reply := by
    simp [pair,retell,reply,n,v,child]
  apply (scene_eq ..).mpr
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  ext f
  simp only [view,mem_filter,edge,neighbors,mem_insert,kept_iff,Bool.false_eq_true]
  grind

end Composite.Ties.Return.Trial
