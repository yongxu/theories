import AnIdenticalView

/-! Removing y erases both the shared witness and the historical
difference. Before the erasure, only one x,y link can respond. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def apart (q : H) : Scene H :=
  ⟨((w.richness q).erase w.v).erase (w.strike q),w.kept q false,
    {(w.retell q).reply,w.last},∅,∅⟩

variable {w} (h : Valid w) {q : H} (k : Pairing w q) (recent i : Bool)
include h k

theorem Valid.no_old_link :
    let y := w.strike q
    (w.neighbors q recent).filter (fun f => ¬touches y f ∧ child f ≠ y) = w.kept q false := by
  dsimp only
  ext f
  rw [mem_filter,neighbors,mem_insert,kept_iff,kept_iff]
  have m : touches (w.strike q) (w.together q) := .inl rfl
  have n : touches (w.strike q) (w.x,w.strike q) := .inr rfl
  constructor
  · rintro ⟨rfl|⟨v,_⟩,u,_⟩
    · exact (u m).elim
    · exact ⟨v,.inr (fun t => u (t.symm ▸ n))⟩
  · rintro ⟨a,x⟩
    have t : f ≠ (w.x,w.strike q) := x.resolve_left Bool.false_ne_true
    refine ⟨.inr ⟨a,.inr t⟩,?_⟩
    obtain ⟨y,_,_,_,b,c⟩ := h.lies_apart k.member
    rcases (w.residual_iff _).mp a with rfl|⟨s,g,rfl⟩
    · exact ⟨fun u => u.elim (Ne.symm b) (Ne.symm c),fun e => y (e.symm.trans h.start)⟩
    · exact ⟨fun u => u.elim (Ne.symm y) (fun d => t (congrArg (Prod.mk w.x) d)),
        fun u => (h.off g).2.2.2.2 ((show w.x*s = w.strike q from u).symm ▸ k.member)⟩

theorem Valid.no_historical_difference :
    act (w.edge q recent) (w.retell q).reply = w.apart q := by
  obtain ⟨a,b,_⟩ := h.still_happens k recent
  have x : ¬touches (w.strike q) w.last := by
    obtain ⟨u,_,z,_⟩ := h.lies_apart k.member
    simp [last,in_place,Ne.symm u,Ne.symm z]
  have y : ¬touches (w.strike q) (w.retell q).reply :=
    misses_actors (e := (w.retell q).reply) k.meets.next
  have n : child (w.retell q).reply = w.strike q := rfl
  have j : joins (w.edge q recent) (w.retell q).reply = ∅ := by
    simp [joins,edge,n,x,filter_singleton]
  have p := h.no_old_link k recent
  dsimp only at p
  rw [act,if_pos a,if_pos b]
  simp only [cut,j]
  simp [remove,n,edge,p,filter_insert,filter_singleton,x,y,apart]

theorem Valid.by_current_x :
    eligible i (w.edge q recent) w.x (w.retell q).reply := by
  have a : (w.x,q) ∈ (w.edge q recent).parents := k.carrying_q recent
  have n : w.x*q ≠ w.strike q := fun t => (h.off k.meets.1).2.2.2.2 (t.symm ▸ k.member)
  refine ⟨h.not_x_involved k.meets,?_⟩
  split
  · exact ⟨_,a,.inl rfl,by simp [otherEnd,retell,reply,touches]⟩
  · exact ⟨_,mem_filter.mpr ⟨a,fun t => t.elim (Ne.symm (h.lies_apart k.member).1) k.apart,n⟩,
      .inl rfl⟩

theorem Valid.could_interact :
    enabled (w.apart q).here w.x (w.x*w.strike q) ∧
    child (w.bounce (w.strike q)) ∉ (w.apart q).here := by
  have x : w.x ∈ (w.left {q}).here :=
    mem_erase.mpr ⟨h.separate.2.2.1,by simp [many,bare,now,pool]⟩
  have a : (w.left {q}).here ⊆ (w.richness q).erase w.v :=
    erase_subset_erase _ (subset_insert _ _)
  have u : w.x*w.strike q ≠ w.strike q :=
    fun t => (h.off k.member).2.2.2.2 (t.symm ▸ k.member)
  obtain ⟨c,b⟩ := h.twin k.member
  exact ⟨⟨mem_erase.mpr ⟨Ne.symm (h.lies_apart k.member).1,a x⟩,
    mem_erase.mpr ⟨u,a (h.candidate_left _ k.member).2⟩,b⟩,
    by rw [c]; exact notMem_erase _ _⟩

end Composite.Ties.Return.Trial
