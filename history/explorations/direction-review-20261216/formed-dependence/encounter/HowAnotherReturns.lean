import AThirdProduct

/-! A response that hits another candidate turns the old x,y
birth around. Both sensory tests have a live witness in the very
contact that initiated this response. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {w : Trial H}
  (h : Valid w) {p : Finset H} {q : H} (a : w.viable q)
  (b : q ∈ p) (i : Bool)

include h

theorem Valid.candidate_left (p : Finset H) {y : H} (k : y ∈ w.qs) :
    y ∈ (w.left p).here ∧ w.x*y ∈ (w.left p).here :=
  ⟨mem_erase.mpr ⟨(h.lies_apart k).2.2.2.1,by simp [many,bare,now,pool,initial,k]⟩,
    mem_erase.mpr ⟨(h.off k).2.1,mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨_,k,rfl⟩))⟩⟩

theorem Valid.twin {y : H} (k : y ∈ w.qs) :
    child (w.bounce y) = y ∧ w.x*(w.x*y) ≠ w.x*y*w.x := by
  have m : w.x*(w.x*y) = y := by rw [← mul_assoc,h.involutive,one_mul]
  exact ⟨m,fun t => h.vary y k (mul_left_cancel (t.trans (mul_assoc ..)))⟩

include a
theorem Valid.not_x_involved : ¬touches w.x (w.retell q).reply :=
  fun k => k.elim a.outside.1 (h.lies_apart a.1).1

theorem Valid.helps (p : Finset H) (n : w.strike q ≠ w.x) :
    eligible i (w.left p) w.x (w.retell q).reply := by
  have m : (w.x,q) ∈ (w.left p).parents := (w.residual_iff _).mpr (.inr ⟨q,a.1,rfl⟩)
  have u : q ≠ w.strike q := fun t =>
    misses_actors (e := (w.retell q).reply) a.next (.inr t)
  have k : w.x*q ≠ w.strike q := by
    intro t
    exact a.outside.1 (mul_right_cancel t.symm)
  refine ⟨h.not_x_involved a,?_⟩
  split
  · exact ⟨_,m,.inl rfl,by simp [otherEnd,touches,retell,reply]⟩
  · refine ⟨(w.x,q),mem_filter.mpr ⟨m,?_,k⟩,.inl rfl⟩
    intro t
    rcases t with x|y
    · exact n x.symm
    · exact u y

include b
theorem Valid.reversed (k : w.strike q ∈ w.qs) :
    child (w.retell q).reply ∈ (w.left p).here ∧
    enabled (w.firstOutcome p q).here (w.bounce (w.strike q)).1 (w.bounce (w.strike q)).2 ∧
    w.strike q ∉ (w.firstOutcome p q).here := by
  have c : enabled (w.left p).here (w.retell q).reply.1 (w.retell q).reply.2 :=
    h.can_enter a b
  have n : child (w.retell q).reply ∈ (w.left p).here := (h.candidate_left p k).1
  have t : w.x ∈ (w.left p).here :=
    mem_erase.mpr ⟨h.separate.2.2.1,by simp [many,bare,now,pool]⟩
  have v : w.x*w.strike q ≠ w.strike q := fun e => (h.off k).2.2.2.2 (e.symm ▸ k)
  rw [firstOutcome,act,if_pos c,if_pos n]
  exact ⟨n,⟨mem_erase.mpr ⟨Ne.symm (h.lies_apart k).1,t⟩,
    mem_erase.mpr ⟨v,(h.candidate_left p k).2⟩,(h.twin k).2⟩,notMem_erase _ _⟩

theorem Valid.only_at_candidate (n : w.strike q ≠ w.x) (f : Call H) :
    f ∈ departing i (w.left p) (w.retell q).reply ↔
      w.strike q ∈ w.qs ∧ f = w.bounce (w.strike q) := by
  have u : ¬touches (child (w.retell q).reply) (w.retell q).reply :=
    misses_actors a.next
  have v : child (w.retell q).reply = w.strike q := rfl
  rw [only_at_the_break]
  constructor
  · rintro ⟨_,_,_,e,m,t,k,rfl⟩
    rcases (w.residual_iff _).mp m with rfl|⟨y,g,rfl⟩
    · exact (h.not_the_seed i _ _ rfl u t k).elim
    have z : y = w.strike q := t.resolve_left (Ne.symm n)
    subst y
    exact ⟨g,by rw [v]; simp [substitute,otherEnd,place,child,bounce,Ne.symm n]⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨k,d,_⟩ := h.reversed a b g
    refine ⟨h.can_enter a b,k,d,(w.x,w.strike q),
      (w.residual_iff _).mpr (.inr ⟨_,g,rfl⟩),.inr rfl,?_,?_⟩
    · rw [v,show otherEnd (w.strike q) (w.x,w.strike q) = w.x by simp [otherEnd,Ne.symm n]]
      exact h.helps a i p n
    · rw [v]; simp [substitute,otherEnd,place,child,bounce,Ne.symm n]

end Composite.Ties.Return.Trial
