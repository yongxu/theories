import GrowTheChoices

/-! Which links survive the first loss? Compare two states right
before v disappears. Supplying u separately or making it via v,k
will leave identical *post*-loss scenes under the old update. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

omit [DecidableEq H] [Group H] in
theorem in_place (d : Bool) (p x y : H) :
    touches p (place d x y) ↔ x = p ∨ y = p := by
  cases d <;> simp [place,touches,or_comm]

omit [Group H] in
theorem away {p x y : H} (d : Bool) (n : x ≠ y) (k : y = p) :
    otherEnd p (place d x y) = x := by
  subst p
  cases d <;> simp [place,otherEnd,n]

omit [Group H] in
theorem partner {x y : H} (d : Bool) (n : x ≠ y) :
    otherEnd x (place d x y) = y := by
  cases d <;> simp [place,otherEnd,Ne.symm n]

namespace Trial
variable (w : Trial H)
def residual := insert (w.a,w.b) (w.shoots w.qs)
def noOrigin : Scene H := {w.board with parents := w.made w.qs}
def waiting : Scene H := ⟨w.board.here.erase w.v,w.residual,{w.last},∅,∅⟩

omit [Group H] in
theorem residual_iff (f : Call H) :
    f ∈ w.residual ↔ f = (w.a,w.b) ∨ ∃ q ∈ w.qs, f = (w.x,q) := by
  simp [residual,shoots,eq_comm]

theorem board_iff (f : Call H) :
    f ∈ w.board.parents ↔ f = (w.v,w.k) ∨ f = w.first ∨ f ∈ w.residual := by
  simp only [board,made,bare,residual,mem_insert]

theorem in_board (x : H) :
    x ∈ w.board.here ↔ x = w.u ∨ x = w.z ∨ x = w.x ∨ x = w.a ∨ x = w.b ∨ x = w.v ∨
      x ∈ w.qs ∨ ∃ q ∈ w.qs, w.x*q = x := by
  simp only [board,bare,now,pool,initial,children,mem_insert,mem_union,mem_image]
  tauto

variable {w} (h : Valid w)
include h

theorem Valid.separate :
    w.x ≠ w.a ∧ w.x ≠ w.b ∧ w.x ≠ w.v ∧ w.x ∉ w.qs ∧
    w.z ≠ w.x ∧ w.z ≠ w.v ∧ w.z ∉ w.qs ∧
    w.u ≠ w.x ∧ w.u ≠ w.z ∧ w.u ≠ w.v ∧ w.u ∉ w.qs := by
  have a := h.freshX
  have b := h.freshZ
  have c := h.freshU
  simp only [pool,initial,mem_insert] at a b c
  tauto

theorem Valid.off {q : H} (g : q ∈ w.qs) :
    w.x*q ≠ w.u ∧ w.x*q ≠ w.v ∧ w.x*q ≠ w.x ∧ w.x*q ≠ w.z ∧ w.x*q ∉ w.qs := by
  have m := h.newParent q g
  simp only [readyPool,pool,initial,mem_insert] at m
  tauto

theorem Valid.last_ready :
    enabled w.board.here w.last.1 w.last.2 ∧ child w.last ∈ w.board.here ∧
    Visible w.board w.last := by
  have b : w.v ∈ w.board.here := by simp [in_board]
  refine ⟨orient w.d (by simp [in_board]) (by simp [in_board]) h.last_acts,h.leave.symm ▸ b,?_⟩
  intro _ _
  rw [h.leave]
  have x : w.x ∈ pair w.last := by
    unfold last; cases w.d <;> simp [place,pair]
  have y : w.first ∈ (view w.board (pair w.last)).parents := by
    apply mem_filter.mpr
    refine ⟨(board_iff _ _).mpr (.inr (.inl rfl)),?_⟩
    unfold first; cases w.d
    · exact .inr (.inl x)
    · exact .inl x
  have c : w.v ∈ family w.first := by
    unfold first; cases w.d <;> simp [family,pair,place]
  exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨w.first,y,c⟩))))

theorem Valid.unaffected (f : Call H) (n : f ∈ w.residual) :
    ¬touches w.v f ∧ child f ≠ w.v := by
  obtain ⟨_,_,k,_⟩ := h.separate
  rcases (residual_iff _ _).mp n with rfl|⟨q,g,rfl⟩
  · exact ⟨by simp [touches,Ne.symm h.va,Ne.symm h.vb],fun p => k (h.start.symm.trans p)⟩
  · exact ⟨by simp [touches,k,show q ≠ w.v from fun e => h.distinctV (e ▸ g)],
      (h.off g).2.1⟩

theorem Valid.collapse (s : Scene H) (m : s.here = w.board.here)
    (p : s.parents = w.board.parents ∨ s.parents = w.noOrigin.parents)
    (c : s.cuts = ∅) (o : s.calls = ∅) (k : s.later = ∅) :
    act s w.last = w.waiting := by
  have n : ¬touches w.v w.last := by
    obtain ⟨_,_,a,_,_,b,_⟩ := h.separate
    simp [last,in_place,a,b]
  have y : s.parents.filter (fun f => ¬touches w.v f ∧ child f ≠ w.v) = w.residual := by
    ext f
    have u : touches w.v w.first := (in_place _ _ _ _).mpr (.inr rfl)
    have b : touches w.v (w.v,w.k) := .inl rfl
    rw [mem_filter]
    have t : f ∈ w.residual → ¬touches w.v f ∧ child f ≠ w.v := h.unaffected f
    have z : f ∈ w.noOrigin.parents ↔ f = w.first ∨ f ∈ w.residual := mem_insert
    rcases p with g|g
    · rw [g,board_iff]; grind
    · rw [g,z]; grind
  have r : joins s w.last = ∅ := by simp [joins,c]
  rw [act,m,if_pos h.last_ready.1,if_pos h.last_ready.2.1]
  simp [cut,remove,h.leave,r,y,c,o,k,n,m,waiting,filter_singleton]

theorem Valid.one_scene :
    act w.board w.last = w.waiting ∧ act w.noOrigin w.last = w.waiting :=
  ⟨h.collapse w.board rfl (.inl rfl) rfl rfl rfl,
    h.collapse w.noOrigin rfl (.inr rfl) rfl rfl rfl⟩

end Trial
end Composite.Ties.Return
