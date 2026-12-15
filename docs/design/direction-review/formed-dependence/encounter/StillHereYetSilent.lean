import OneMoreBirth

/-! The other request expires even though the underlying pair is
still live. If it is kept for this one step, the two results can
coexist. Specify exactly where the extra permission is used. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def more (q : H) : Surround H :=
  ⟨insert (w.x*q*q) (w.side q).items,insert (w.secondPair q) (w.side q).links⟩

variable {w} {q : H} (h : Valid w) (g : w.Added q) (n : w.x*q*q ∉ w.board.here)
include h g n

theorem Valid.extra_free : (w.more q).Free w.x ∧ (w.more q).Free w.u := by
  obtain ⟨_,x,u,_⟩ := h.off_to_the_side g
  have m : ∀ p ∈ w.board.here, w.x*q ≠ p → q ≠ p → (w.side q).Free p →
      (w.more q).Free p := by
    intro p k a b c
    have y : w.x*q*q ≠ p := fun e => n (e.symm ▸ k)
    refine ⟨fun e => (mem_insert.mp e).elim (Ne.symm y) c.1,?_⟩
    intro f t
    rcases mem_insert.mp t with rfl|v
    · exact ⟨fun e => e.elim a b,y⟩
    · exact c.2 _ v
  exact ⟨m _ (by simp [in_board]) (h.off g.there).2.2.1 (h.lies_apart g.there).1 x,
    m _ (by simp [in_board]) (h.off g.there).1 (h.lies_apart g.there).2.1 u⟩

theorem Valid.next_is_fresh : child (w.secondPair q) ∉ ((w.side q).put w.latched).here := by
  have k : w.x*q ≠ w.a :=
    fun t => h.newParent q g.there (by simp [t,readyPool,pool,initial])
  intro m
  rcases mem_union.mp m with t|t
  · exact n (mem_erase.mp (mem_erase.mp t).2).2
  · exact k (mul_right_cancel (mem_singleton.mp t))

theorem Valid.cut_short :
    go (full false) ((w.side q).put w.latched) (w.secondPair q) =
      ((w.more q).put w.latched,∅) := by
  have y := h.next_is_fresh g n
  have k : enabled ((w.side q).put w.latched).here (w.secondPair q).1 (w.secondPair q).2 :=
    (w.side q).enabled_still (h.can_second g.there)
  have m : ¬touches w.relay.1 (w.secondPair q) := by
    intro b
    rcases b with t|t
    · exact g.other (mul_left_cancel t)
    · exact (h.off h.selected).2.2.2.2 ((show q = w.x*w.k from t) ▸ g.there)
  have e : w.answer ≠ w.secondPair q :=
    fun t => m (t ▸ (show touches w.relay.1 w.answer from (in_place ..).mpr (.inl rfl)))
  have d : born ((w.side q).put w.latched) (w.secondPair q) = (w.more q).put w.latched := by
    have a : w.secondPair q ∉ ({w.answer} : Marks H) := by simpa using Ne.symm e
    have t : w.secondPair q ∉ ({w.reply} : Marks H) := by
      exact fun i => (h.off g.there).1 (congrArg Prod.fst (mem_singleton.mp i))
    simp only [born,Surround.put,more,show w.latched.cuts = {w.reply} from rfl,
      show w.latched.later = {w.relay} from rfl,show w.latched.calls = {w.answer} from rfl,
      erase_eq_of_notMem t,erase_eq_of_notMem a,union_insert,filter_singleton,m,
      not_false_eq_true,if_false,if_true,image_empty,union_empty]
    rfl
  rw [go,new_birth _ _ _ y,act,if_pos k,if_neg y,d]
  have u : options ((w.more q).put w.latched) ⊆ ((w.side q).put w.latched).calls :=
    fun _ b => (ready_iff.mpr b).1
  rw [if_pos (show (full false).tryNew = true from rfl),sdiff_eq_empty_iff_subset.mpr u]

theorem Valid.idle :
    let s := (w.more q).put w.latched
    w.x ∉ s.here ∧ w.u ∈ s.here ∧ w.x*q*q ∈ s.here ∧ Ready s w.answer ∧
    Stopped (s,∅) ∧
    Forced (full false) (s,{w.answer}) [w.answer,w.answer,w.reply]
      ((w.more q).put w.finished,∅) := by
  obtain ⟨x,u⟩ := h.extra_free g n
  exact ⟨fun m => (mem_union.mp m).elim h.left_at_x.2.2.2.2.1 x.1,
    mem_union_left _ h.left_at_x.1,mem_union_right _ (mem_insert_self ..),
    ⟨mem_singleton_self _,(w.more q).enabled_still h.removes_u.1⟩,rfl,h.rest _ _ x u⟩

end Composite.Ties.Return.Trial
