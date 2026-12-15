import WhyThatOne

/-! When u and k actually interact, the x,q birth with a parent
present *at this withdrawal* is singled out by the old rule for
joining incidences. No prediction made before v met k is supplied. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def j := w.x*w.k
def relay : Later H := (w.j,true,w.k)
def latched : Scene H := ⟨w.waiting.here.erase w.x,∅,{w.reply},{w.answer},{w.relay}⟩
def lost := remove w.latched w.u

variable {w} (h : Valid w)
include h

theorem Valid.actor : ¬touches w.x w.reply := by
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := h.separate
  exact fun t => t.elim u (h.lies_apart h.selected).1

theorem Valid.other_families (q : H) (d : q ∈ w.qs) (f : Call H)
    (k : f ∈ w.waiting.parents) (l : touches q f) : f = (w.x,q) := by
  obtain ⟨a,_,_,_,b,c⟩ := h.lies_apart d
  rcases (w.residual_iff f).mp k with rfl|⟨r,_,rfl⟩
  · exact (l.elim (Ne.symm b) (Ne.symm c)).elim
  · have z : r = q := l.resolve_left (Ne.symm a)
    rw [z]

theorem Valid.none_offered (i : Bool) : offered i w.waiting w.reply = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f d
  obtain ⟨g,m,_⟩ := mem_image.mp d
  obtain ⟨n,t,r⟩ := mem_filter.mp m
  have x : child w.reply = w.x := h.later
  rw [x] at t r
  rcases (w.residual_iff _).mp n with rfl|⟨q,k,rfl⟩
  · exact t.elim (Ne.symm h.separate.1) (Ne.symm h.separate.2.1)
  have y : otherEnd w.x (w.x,q) = q := by simp [otherEnd]
  rw [y] at r
  have u := r.2
  split at u
  · obtain ⟨b,v,m,c⟩ := u
    rw [h.other_families q k b v m,show otherEnd q (w.x,q) = w.x by
      simp [otherEnd,Ne.symm (h.lies_apart k).1]] at c
    exact h.actor c
  · obtain ⟨b,v,m⟩ := u
    obtain ⟨n,p,_⟩ := mem_filter.mp v
    rw [x,h.other_families q k b n m] at p
    exact p (.inl rfl)

theorem Valid.no_further (i : Bool) : departing i w.waiting w.reply = ∅ := by
  simp [departing,h.none_offered]

theorem Valid.one_family :
    w.waiting.parents.filter (fun f => touches w.x f ∧ touches (otherEnd w.x f) w.reply) =
      {(w.x,w.k)} := by
  ext f
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨n,t,b⟩
    rcases (w.residual_iff _).mp n with rfl|⟨q,k,rfl⟩
    · exact (t.elim (Ne.symm h.separate.1) (Ne.symm h.separate.2.1)).elim
    simp only [otherEnd,if_true,touches,reply] at b
    have u := (h.lies_apart k).2.1
    rw [b.resolve_left (Ne.symm u)]
  · rintro rfl
    exact ⟨(w.residual_iff _).mpr (.inr ⟨_,h.selected,rfl⟩),.inl rfl,by simp [otherEnd,touches,reply]⟩

theorem Valid.junction : joins w.waiting w.reply = {((w.x,w.k),w.last)} := by
  have c : touches w.x w.last := (in_place ..).mpr (.inl rfl)
  rw [joins,show child w.reply = w.x from h.later,h.one_family]
  change _ ×ˢ ({w.last} : Finset (Call H)).filter (touches w.x) = _
  simp [filter_singleton,c]

theorem Valid.ports :
    ¬touches w.j w.reply ∧ ¬touches w.x w.answer ∧
    Ties.now w.x ((w.x,w.k),w.last) = w.answer ∧
    Ties.next w.reply ((w.x,w.k),w.last) = w.relay := by
  obtain ⟨u,_,x,_,k⟩ := h.off h.selected
  have c : ¬touches w.j w.reply := by
    intro q
    exact q.elim (Ne.symm u) (fun g => k ((show w.k = w.x*w.k from g) ▸ h.selected))
  have n := h.separate.2.2.2.2.1
  refine ⟨c,by simp [answer,in_place,x,n],?_,?_⟩
  · rw [Ties.now]
    change place (decide (w.last.1 = w.x)) w.j (otherEnd w.x w.last) = _
    rw [show otherEnd w.x w.last = w.z from partner _ (Ne.symm n)]
    unfold last answer j
    cases w.d <;> simp [place,n]
  · have z : ¬touches (child (w.x,w.k)) w.reply := c
    simp only [Ties.next,show child w.reply = w.x from h.later,if_neg z,otherEnd,if_true]
    simp [reply,relay,j,child]

theorem Valid.transfer : act w.waiting w.reply = w.latched := by
  obtain ⟨r,y,_⟩ := h.at_loss
  have m : enabled w.waiting.here w.reply.1 w.reply.2 := r
  have v : child w.reply = w.x := h.later
  have x : touches w.x w.last := (in_place ..).mpr (.inl rfl)
  have b : w.waiting.parents.filter (fun f => ¬touches w.x f ∧ child f ≠ w.x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f k
    obtain ⟨j,d,g⟩ := mem_filter.mp k
    rcases (w.residual_iff _).mp j with rfl|⟨_,_,rfl⟩
    · exact g h.start
    · exact d (.inl rfl)
  obtain ⟨n,e,a,t⟩ := h.ports
  have k : ¬touches (child (w.x,w.k)) w.reply := n
  have z := h.actor
  have u := (h.off h.selected).2.2.1
  have q := (h.lies_apart h.selected).1
  have g : w.relay.1 ≠ w.x ∧ w.relay.2.2 ≠ w.x := ⟨u,q⟩
  rw [act,if_pos m,if_pos (v.symm ▸ y)]
  simp only [cut,h.junction,v,remove,b]
  simp [show w.waiting.cuts = {w.last} by rfl,show w.waiting.later = ∅ by rfl,
    show w.waiting.calls = ∅ by rfl,filter_insert,filter_singleton,x,z,k,a,t,e,g.1,g.2,latched]

end Composite.Ties.Return.Trial
