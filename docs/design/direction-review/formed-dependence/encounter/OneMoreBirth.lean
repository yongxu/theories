import WhenTheTestsDiverge

/-! Just one more real birth before the departure of v. No old birth
is deleted or relabelled. The two tests allow different next steps. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def side (q : H) : Surround H := ⟨{w.a*q},{(w.a,q)}⟩

structure Added (q : H) : Prop where
  there : q ∈ w.qs
  other : q ≠ w.k
  interacts : w.a*q ≠ q*w.a
  fresh : w.a*q ∉ w.board.here

variable {w} {q : H} (h : Valid w) (g : w.Added q)

include g
theorem Added.free {u : H} (m : u ∈ w.board.here) (a : w.a ≠ u) (t : q ≠ u) :
    (w.side q).Free u := by
  have n : w.a*q ≠ u := fun y => g.fresh (y.symm ▸ m)
  simp [Surround.Free,side,n,Ne.symm n,a,t,touches,child]

include h

theorem Valid.off_to_the_side :
    (w.side q).Free w.v ∧ (w.side q).Free w.x ∧ (w.side q).Free w.u ∧
      ¬ touches w.a w.reply := by
  obtain ⟨x,u,_,v,_⟩ := h.lies_apart g.there
  have n : w.u ≠ w.a := fun e => h.freshU (by simp [e,pool,initial])
  exact ⟨g.free (by simp [in_board]) (Ne.symm h.va) v,
    g.free (by simp [in_board]) (Ne.symm h.separate.1) x,
    g.free (by simp [in_board]) (Ne.symm n) u,
    fun t => t.elim n (h.lies_apart h.selected).2.2.2.2.1⟩

theorem Valid.prepared_side {qs : List H} (n : qs.Nodup) (d : qs.toFinset = w.qs) :
    Planted (Ties.start w.initial) (w.prepare qs ++ [(w.a,q)]) ((w.side q).put w.board) := by
  have a : enabled w.board.here w.a q := ⟨by simp [in_board],by simp [in_board,g.there],
    g.interacts⟩
  have t := add_one (p := w.board.parents) (e := (w.a,q)) a rfl g.fresh
  apply (h.prepared n d).more
  simpa only [side,Surround.put,union_singleton,board,bare] using t

theorem Valid.what_it_adds (i : Bool) :
    departing i ((w.side q).put w.waiting) w.reply =
      if i then ∅ else {w.secondPair q} := by
  obtain ⟨_,b,_,z⟩ := h.off_to_the_side g
  have p : ∀ y ∈ w.qs, (w.side q).supports i y w.reply ↔ y = q ∧ i = false := by
    intro y k
    have a := Ne.symm (h.lies_apart k).2.2.2.2.1
    cases i <;> simp [Surround.supports,side,show touches y (w.a,q) ↔ q = y from
      or_iff_right a,otherEnd,Ne.symm a,z,eq_comm]
  ext f
  rw [h.more_exact _ i b]
  constructor
  · rintro ⟨y,k,_,s,rfl⟩
    obtain ⟨rfl,rfl⟩ := (p y k).mp s
    exact mem_singleton_self _
  · cases i
    · simp only [Bool.false_eq_true,if_false,mem_singleton]
      exact fun r => ⟨q,g.there,g.other,(p q g.there).mpr ⟨rfl,rfl⟩,r⟩
    · exact fun t => (notMem_empty _ t).elim

theorem Valid.by_identifying :
    let s := (w.side q).put w.board
    Forced (full true) (go (full true) s w.last)
      w.round ((w.side q).put w.finished,∅) := by
  obtain ⟨v,x,u,_⟩ := h.off_to_the_side g
  dsimp only
  rw [h.same_break _ _ v]
  exact .one rfl ((w.side q).enabled_still h.at_loss.1)
    (h.after_choice _ _ x u (h.what_it_adds g true))

theorem Valid.by_presence :
    go (full false) ((w.side q).put w.waiting) w.reply =
    ((w.side q).put w.latched,{w.secondPair q,w.answer}) := by
  rw [h.more_wake _ _ (h.off_to_the_side g).2.1,h.what_it_adds g]
  simp

end Composite.Ties.Return.Trial
