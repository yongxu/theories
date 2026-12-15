import IfTheRequestWaits

/-! Same contacts, same inventories, same live records, different
current requests under a single fixed rule. In one order the extra
product was made before the withdrawal of v. In the other order
making it was itself a response to the withdrawal of x. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def early (q : H) := go (full false) ((w.more q).put w.board) w.last
def firstWindow (q : H) := go (full false) ((w.more q).put w.waiting) w.reply

variable {w} {q : H} (h : Valid w) (g : w.Added q) (n : w.x*q*q ∉ w.board.here)
include h g n

theorem Valid.free_at_v : (w.more q).Free w.v := by
  have a := (h.off_to_the_side g).1
  have m : w.x*q*q ≠ w.v := fun t => n (by rw [t]; simp [in_board])
  refine ⟨fun t => (mem_insert.mp t).elim (Ne.symm m) a.1,?_⟩
  intro f k
  rcases mem_insert.mp k with rfl|b
  · exact ⟨fun t => t.elim (h.off g.there).2.1 (h.lies_apart g.there).2.2.2.1,m⟩
  · exact a.2 f b

theorem Valid.moved_earlier {qs : List H} (d : qs.Nodup) (t : qs.toFinset = w.qs) :
    let word := w.prepare qs ++ [(w.a,q)]
    let start := Ties.start w.initial
    Planted start word ((w.side q).put w.board) ∧
    Planted start (word ++ [w.secondPair q]) ((w.more q).put w.board) := by
  have x := h.prepared_side g d t
  have a : enabled ((w.side q).put w.board).here (w.secondPair q).1 (w.secondPair q).2 := by
    have u := h.can_second g.there
    exact (w.side q).enabled_still (e := w.secondPair q)
      ⟨(mem_erase.mp (mem_erase.mp u.1).2).2,
        (mem_erase.mp (mem_erase.mp u.2.1).2).2,u.2.2⟩
  have y : child (w.secondPair q) ∉ ((w.side q).put w.board).here := by
    intro b
    rcases mem_union.mp b with k|k
    · exact n k
    · exact h.next_is_fresh g n (mem_union_right _ k)
  refine ⟨x,x.more ?_⟩
  have u := add_one (p := ((w.side q).put w.board).parents) (e := w.secondPair q) a rfl y
  simpa only [Surround.put,more,union_insert,board,bare,secondPair,child] using u

theorem Valid.same_scene :
    Trace (process (full false)) (w.early q) [w.reply] (w.firstWindow q) ∧
    Trace (process (full false)) (w.shortStart q) [w.reply,w.secondPair q] (w.stayed q,∅) ∧
    (w.firstWindow q).1 = w.stayed q ∧
    Ready (w.stayed q) w.answer ∧
    Enabled (process (full false)) (w.firstWindow q) w.answer ∧
    ¬Enabled (process (full false)) (w.stayed q,∅) w.answer := by
  have u := h.the_same_two_actions g n
  have v := h.more_wake (w.more q) false (h.extra_free g n).1
  have b : enabled ((w.more q).put w.waiting).here w.reply.1 w.reply.2 :=
    (w.more q).enabled_still h.at_loss.1
  refine ⟨?_,u.1,congrArg Prod.fst v,(h.idle g n).2.2.2.1,?_,?_⟩
  · rw [early,h.same_break _ _ (h.free_at_v g n)]
    exact .cons ⟨mem_singleton_self _,b,rfl⟩ (.nil _)
  · rw [firstWindow,permits]
    have m := congrArg Prod.snd v
    change wake _ _ _ = _ at m
    rw [m]; exact mem_union_right _ (mem_singleton_self _)
  · exact fun ⟨_,m,_⟩ => (notMem_empty _ m).elim

theorem Valid.present_is_insufficient (judge : Scene H → Prop) :
    let yes := w.firstWindow q
    let no : Window H := (w.stayed q,∅)
    ¬ ((judge yes.1 ↔ Enabled (process (full false)) yes w.answer) ∧
      (judge no.1 ↔ Enabled (process (full false)) no w.answer)) := by
  obtain ⟨_,_,m,_,p,r⟩ := h.same_scene g n
  dsimp only
  rintro ⟨a,b⟩
  have y := a.mpr p
  rw [m] at y
  exact r (b.mp y)

end Composite.Ties.Return.Trial
