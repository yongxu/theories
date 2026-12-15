import SeveralBeginnings

/-! Which of the participants can initiate something at the
withdrawal of v? Obtain the full set from the births, even when
some of their next actions would produce something quite different. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {w : Trial H}
  (h : Valid w) {p : Finset H} (g : ∀ q ∈ p, w.viable q) (i : Bool)

omit [Group H] in
theorem many_iff (w : Trial H) (p : Finset H) (f : Call H) :
    f ∈ (w.made w.qs ∪ w.co p) ↔ f = w.first ∨ f ∈ w.residual ∨
      ∃ q ∈ p, f = (w.v,q) := by
  simp only [made,mem_union,mem_insert,residual,co,mem_image,eq_comm]; tauto

theorem viable.outside {q : H} (a : w.viable q) :
    w.v*q ≠ w.x ∧ w.v*q ≠ w.v ∧ w.v*q ≠ w.z ∧ w.v*q ∉ w.qs := by
  have n := a.2.1
  simp only [now,pool,initial,mem_union,mem_insert] at n
  tauto

include h

theorem Valid.left_after (p : Finset H) : act (w.many p) w.last = w.left p := by
  obtain ⟨a,b⟩ := h.before_many p
  have n : ¬touches w.v w.last := by
    obtain ⟨_,_,x,_,_,z,_⟩ := h.separate
    simp [last,in_place,x,z]
  have u : touches w.v w.first := (in_place ..).mpr (.inr rfl)
  have y : (w.many p).parents.filter (fun f => ¬touches w.v f ∧ child f ≠ w.v) =
      w.residual := by
    ext f
    rw [mem_filter,show (w.many p).parents = w.made w.qs ∪ w.co p from rfl,many_iff]
    constructor
    · rintro ⟨rfl|k|⟨q,_,rfl⟩,z,_⟩
      · exact (z u).elim
      · exact k
      · exact (z (.inl rfl)).elim
    · exact fun k => ⟨.inr (.inl k),h.unaffected f k⟩
  have e : (w.many p).cuts = ∅ := rfl
  have j : joins (w.many p) w.last = ∅ := by simp [joins,e]
  rw [act,if_pos a,if_pos b]
  simp [cut,remove,h.leave,j,y,n,e,show (w.many p).calls = ∅ from rfl,
    show (w.many p).later = ∅ from rfl,left,filter_singleton]

theorem Valid.present_test {q : H} (m : q ∈ w.qs) (p : Finset H) :
    eligible i (w.many p) q w.last := by
  obtain ⟨x,_,z,_⟩ := h.lies_apart m
  have k : (w.x,q) ∈ w.residual := (residual_iff ..).mpr (.inr ⟨_,m,rfl⟩)
  have f : (w.x,q) ∈ (w.many p).parents := (many_iff ..).mpr (.inr (.inl k))
  refine ⟨by simp [last,in_place,Ne.symm x,Ne.symm z],?_⟩
  split
  · exact ⟨(w.x,q),f,.inr rfl,by simp [otherEnd,Ne.symm x,last,in_place]⟩
  · refine ⟨(w.x,q),mem_filter.mpr ⟨f,?_⟩,.inr rfl⟩
    rw [h.leave]; exact h.unaffected _ k

theorem Valid.can_enter {q : H} (v : w.viable q) (b : q ∈ p) :
    enabled (w.left p).here (w.v*q) q :=
  ⟨mem_erase.mpr ⟨v.outside.2.1,mem_union_right _ (mem_image.mpr ⟨_,b,rfl⟩)⟩,
    mem_erase.mpr ⟨(h.lies_apart v.1).2.2.2.1,
      by simp [many,bare,now,pool,initial,v.1]⟩,v.next⟩

include g

theorem Valid.entrants :
    departing i (w.many p) w.last = w.newcomers p := by
  obtain ⟨a,b⟩ := h.before_many p
  have s (q : H) : substitute w.v (w.v,q) = (w.retell q).reply := by
    simp [substitute,otherEnd,place,child,retell,reply]
  ext f
  rw [only_at_the_break,newcomers,mem_image,h.left_after,h.leave]
  constructor
  · rintro ⟨_,_,_,y,t,k,u,rfl⟩
    rcases (many_iff ..).mp t with rfl|r|⟨q,c,rfl⟩
    · have z : otherEnd w.v w.first = w.x := away _ h.separate.2.2.1 rfl
      rw [z] at u
      exact (u.1 ((in_place ..).mpr (.inl rfl))).elim
    · exact ((h.unaffected _ r).1 k).elim
    · exact ⟨q,c,(s q).symm⟩
  · rintro ⟨q,t,rfl⟩
    refine ⟨a,h.leave ▸ b,h.can_enter (g q t) t,(w.v,q),
      (many_iff ..).mpr (.inr (.inr ⟨q,t,rfl⟩)),.inl rfl,?_,s q⟩
    rw [show otherEnd w.v (w.v,q) = q by simp [otherEnd]]
    exact h.present_test i (g q t).1 p

theorem Valid.at_once :
    go (full i) (w.many p) w.last = (w.left p,w.newcomers p) := by
  have n : options (w.left p) = ∅ := rfl
  simp [go,wake,full,h.entrants g,h.left_after,n,no_signal w.last (s := w.many p) rfl]

end Composite.Ties.Return.Trial
