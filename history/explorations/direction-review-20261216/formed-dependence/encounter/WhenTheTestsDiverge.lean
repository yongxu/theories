import WhichExtraLinks

/-! At the second withdrawal a candidate's earlier co-parent
matters differently to the two tests. These are exact sets, with
no restriction on how many extra links survive. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def secondPair (q : H) : Call H := (w.x*q,q)

variable {w} (h : Valid w) (a : Surround H) (i : Bool)
include h

theorem Valid.can_second {q : H} (g : q ∈ w.qs) :
    enabled w.latched.here (w.x*q) q := by
  obtain ⟨_,y,z,_⟩ := h.off g
  obtain ⟨f,_,_,d,_⟩ := h.lies_apart g
  have k : w.x*q ∈ w.board.here := by simp [in_board,g]
  refine ⟨mem_erase.mpr ⟨z,mem_erase.mpr ⟨y,k⟩⟩,
    mem_erase.mpr ⟨f,mem_erase.mpr ⟨d,by simp [in_board,g]⟩⟩,?_⟩
  intro n
  rw [← mul_assoc q] at n
  exact h.vary q g (mul_right_cancel n)

theorem Valid.more_exact (x : a.Free w.x) (f : Call H) :
    f ∈ departing i (a.put w.waiting) w.reply ↔
    ∃ q ∈ w.qs, q ≠ w.k ∧ a.supports i q w.reply ∧ f = w.secondPair q := by
  have v : child w.reply = w.x := h.later
  have y : a.Free (child w.reply) := by rw [v]; exact x
  have m : enabled w.waiting.here w.reply.1 w.reply.2 := h.at_loss.1
  have t : child w.reply ∈ w.waiting.here := by rw [v]; exact h.at_loss.2.1
  have z : ∀ q, substitute (child w.reply) (w.x,q) = w.secondPair q := by
    intro q
    rw [v]
    simp [substitute,otherEnd,place,secondPair,child]
  rw [departing,if_pos ⟨a.enabled_still m,mem_union_left _ t⟩,mem_filter,
    a.same_act m y,h.transfer]
  constructor
  · rintro ⟨b,_⟩
    obtain ⟨g,k,u,e,rfl⟩ := a.old_birth (s := w.waiting) y i _ b
    have n : ¬eligible i w.waiting (otherEnd (child w.reply) g) w.reply := by
      intro r
      have c : substitute (child w.reply) g ∈ offered i w.waiting w.reply :=
        mem_image.mpr ⟨_,mem_filter.mpr ⟨k,u,r⟩,rfl⟩
      rw [h.none_offered] at c
      exact notMem_empty _ c
    have r := ((a.extra_support (s := w.waiting) y _ _).mp e).resolve_left n
    rw [v] at u r
    rcases (residual_iff ..).mp k with rfl|⟨q,p,rfl⟩
    · exact (u.elim (Ne.symm h.separate.1) (Ne.symm h.separate.2.1)).elim
    rw [show otherEnd w.x (w.x,q) = q by simp [otherEnd]] at r
    exact ⟨q,p,fun t => r.1 (.inr t.symm),r.2,z q⟩
  · rintro ⟨q,b,n,k,rfl⟩
    refine ⟨mem_image.mpr ⟨(w.x,q),mem_filter.mpr ⟨mem_union_left _
      ((residual_iff ..).mpr (.inr ⟨_,b,rfl⟩)),?_,?_⟩,z q⟩,a.enabled_still (h.can_second b)⟩
    · exact .inl v.symm
    · apply (a.extra_support (s := w.waiting) y _ _).mpr
      rw [v,show otherEnd w.x (w.x,q) = q by simp [otherEnd]]
      exact .inr ⟨fun c => c.elim (Ne.symm (h.lies_apart b).2.1) (Ne.symm n),k⟩

end Composite.Ties.Return.Trial
