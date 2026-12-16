import JustBeforeItGoes

/-! The alternative tests make the same new encounter available
on every admissible history. Neither scans the family of candidate
parents. All comparisons involving it are in the proof. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {w : Trial H} (h : Valid w) (i : Bool)

omit [Group H] in
theorem shoot_iff (w : Trial H) (f : Call H) :
    f ∈ w.shoots w.qs ↔ ∃ q ∈ w.qs, f = (w.x,q) := by
  simp [shoots,eq_comm]

include h

theorem Valid.lies_apart {q : H} (g : q ∈ w.qs) :
    q ≠ w.x ∧ q ≠ w.u ∧ q ≠ w.z ∧ q ≠ w.v ∧ q ≠ w.a ∧ q ≠ w.b := by
  obtain ⟨_,_,_,x,_,_,z,_,_,_,u⟩ := h.separate
  have m {p : H} (n : p ∉ w.qs) : q ≠ p := fun v => n (v ▸ g)
  exact ⟨m x,m u,m z,m h.distinctV,m h.distinctA,m h.distinctB⟩

theorem Valid.right_here : eligible i w.board w.k w.last := by
  obtain ⟨x,_,z,_⟩ := h.lies_apart h.selected
  have f : (w.x,w.k) ∈ w.board.parents :=
    (board_iff ..).mpr (.inr (.inr ((residual_iff ..).mpr (.inr ⟨_,h.selected,rfl⟩))))
  refine ⟨by simp [last,in_place,Ne.symm x,Ne.symm z],?_⟩
  split
  · exact ⟨(w.x,w.k),f,.inr rfl,by simp [otherEnd,Ne.symm x,last,in_place]⟩
  · refine ⟨(w.x,w.k),mem_filter.mpr ⟨f,?_⟩,.inr rfl⟩
    rw [h.leave]
    exact h.unaffected _ ((residual_iff ..).mpr (.inr ⟨_,h.selected,rfl⟩))

theorem Valid.none_else (s : Scene H)
    (m : s.parents ⊆ w.board.parents) (f : Call H) (p : f ∈ s.parents)
    (n : touches (child w.last) f) (a : eligible i s (otherEnd (child w.last) f) w.last) :
    f = (w.v,w.k) := by
  rw [h.leave] at a n
  rcases (board_iff ..).mp (m p) with r|rfl|b
  · exact r
  · have k : otherEnd w.v w.first = w.x := away _ h.separate.2.2.1 rfl
    rw [k] at a
    exact (a.1 ((in_place ..).mpr (.inl rfl))).elim
  · exact ((h.unaffected _ b).1 n).elim

theorem Valid.sole : offered i w.board w.last = {w.reply} := by
  have m : w.board.parents.filter (fun f => touches (child w.last) f ∧
      eligible i w.board (otherEnd (child w.last) f) w.last) = {(w.v,w.k)} := by
    ext f
    rw [mem_filter,mem_singleton]
    refine ⟨fun g => h.none_else i _ (Subset.refl _) _ g.1 g.2.1 g.2.2,?_⟩
    rintro rfl
    rw [h.leave]
    exact ⟨(board_iff ..).mpr (.inl rfl),.inl rfl,by simpa [otherEnd] using h.right_here i⟩
  rw [offered,m,image_singleton,h.leave]
  simp [substitute,place,otherEnd,child,h.parent,reply]

theorem Valid.no_origin :
    offered i w.noOrigin w.last = ∅ ∧ departing i w.noOrigin w.last = ∅ := by
  have p : w.noOrigin.parents ⊆ w.board.parents := subset_insert _ _
  have m : w.noOrigin.parents.filter (fun f => touches (child w.last) f ∧
      eligible i w.noOrigin (otherEnd (child w.last) f) w.last) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f g
    obtain ⟨k,t,u⟩ := mem_filter.mp g
    have v := h.none_else i _ p _ k t u
    subst f
    have b : (w.v,w.k) = w.first ∨ (w.v,w.k) ∈ w.residual := mem_insert.mp k
    rcases b with y|j
    · have n : touches w.x (w.v,w.k) := y.symm ▸ (show touches w.x w.first from
        (in_place ..).mpr (.inl rfl))
      exact n.elim (Ne.symm h.separate.2.2.1) (h.lies_apart h.selected).1
    · rw [h.leave] at t
      exact (h.unaffected _ j).1 t
  have d : offered i w.noOrigin w.last = ∅ := by rw [offered,m,image_empty]
  exact ⟨d,by simp [departing,d]⟩

theorem Valid.at_loss :
    enabled w.waiting.here w.u w.k ∧ w.x ∈ w.waiting.here ∧
    Visible w.waiting w.reply := by
  obtain ⟨_,_,x,_,_,_,_,_,_,u,_⟩ := h.separate
  have v := (h.lies_apart h.selected).2.2.2.1
  refine ⟨⟨mem_erase.mpr ⟨u,by simp [in_board]⟩,
    mem_erase.mpr ⟨v,by simp [in_board,h.selected]⟩,h.can_answer⟩,
    mem_erase.mpr ⟨x,by simp [in_board]⟩,?_⟩
  intro _ _
  rw [show child w.reply = w.x from h.later]
  have c : (w.x,w.k) ∈ (view w.waiting (pair w.reply)).parents := by
    apply mem_filter.mpr
    exact ⟨(residual_iff ..).mpr (.inr ⟨_,h.selected,rfl⟩),.inr (.inl (by simp [pair,reply]))⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨(w.x,w.k),c,by simp [family,pair]⟩))))

theorem Valid.both_tests :
    departing i w.board w.last = {w.reply} ∧
    departing i w.noOrigin w.last = ∅ ∧
    act w.board w.last = act w.noOrigin w.last := by
  refine ⟨a_single_reply i (h.sole i) h.last_ready.1 h.last_ready.2.1 ?_,
    (h.no_origin i).2,h.one_scene.1.trans h.one_scene.2.symm⟩
  rw [h.one_scene.1]
  exact h.at_loss.1

theorem Valid.no_later_reader (policy : Scene H → Finset (Call H)) :
    ¬ (policy (act w.board w.last) = departing i w.board w.last ∧
       policy (act w.noOrigin w.last) = departing i w.noOrigin w.last) := by
  obtain ⟨a,b,c⟩ := h.both_tests i
  rw [c,a,b]
  rintro ⟨j,k⟩
  exact (singleton_ne_empty w.reply) (j.symm.trans k)

end Composite.Ties.Return.Trial
