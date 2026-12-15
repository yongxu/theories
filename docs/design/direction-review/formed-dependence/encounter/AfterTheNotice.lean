import OnlyAtThisContact

/-! A one-bit notice suffices here. At the break of v, no old
address for u or k was consulted. At the later loss of u, the
actual k can still affect which *existing* pair will move. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def renewed : Scene H := ⟨w.latched.here,{w.answer},∅,{w.reply},∅⟩
def finished : Scene H := ⟨w.waiting.here,{w.reply,w.answer},∅,∅,∅⟩

variable {w} (h : Valid w)
include h

theorem Valid.left_at_x :
    w.u ∈ w.latched.here ∧ w.j ∈ w.latched.here ∧ w.k ∈ w.latched.here ∧
    w.z ∈ w.latched.here ∧ w.x ∉ w.latched.here ∧ w.v ∉ w.waiting.here := by
  obtain ⟨_,_,_,_,a,b,_,c,_⟩ := h.separate
  have m := h.off h.selected
  have n : w.j ∈ w.board.here :=
    (in_board ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,h.selected,rfl⟩)))))))
  exact ⟨mem_erase.mpr ⟨c,h.at_loss.1.1⟩,mem_erase.mpr ⟨m.2.2.1,
    mem_erase.mpr ⟨m.2.1,n⟩⟩,mem_erase.mpr ⟨(h.lies_apart h.selected).1,h.at_loss.1.2.1⟩,
    mem_erase.mpr ⟨a,mem_erase.mpr ⟨b,by simp [in_board]⟩⟩,notMem_erase _ _,notMem_erase _ _⟩

theorem Valid.missing :
    w.lost = ⟨w.latched.here.erase w.u,∅,∅,{w.answer},{w.relay}⟩ ∧
    enabled w.lost.here w.answer.1 w.answer.2 ∧ child w.answer ∉ w.lost.here := by
  obtain ⟨_,j₁,_,z₁,_⟩ := h.left_at_x
  have d := (h.off h.selected).1
  have t := h.separate.2.2.2.2.2.2.2.2.1
  have y := (h.lies_apart h.selected).2.1
  have u : ¬ touches w.u w.answer := by simp [answer,in_place,d,Ne.symm t]
  have c : touches w.u w.reply := .inl rfl
  refine ⟨?_,orient w.d (mem_erase.mpr ⟨d,j₁⟩) (mem_erase.mpr ⟨Ne.symm t,z₁⟩) h.competitive,?_⟩
  · simp only [lost,remove,latched,filter_empty,filter_singleton,c,not_true_eq_false,if_false,
      u,not_false_eq_true,if_true]
    simp [relay,j,d,y]
  · rw [h.returns]; exact notMem_erase _ _

theorem Valid.signal :
    released w.latched w.u = {w.answer} ∧
    options w.lost = {w.answer} ∧
    released w.latched w.u = w.lost.calls := by
  have k : Ready w.lost w.answer := ⟨by rw [h.missing.1]; simp,h.missing.2.1⟩
  have v : w.lost.calls = {w.answer} := by rw [h.missing.1]
  have r : options w.lost = {w.answer} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨ready_iff.mp k,fun e b => mem_singleton.mp (v ▸ (ready_iff.mpr b).1)⟩
  have m : Notified w.latched w.u w.answer := by
    rw [single_cut (f := w.reply) rfl]
    have a : w.relay ∈ w.lost.later := by rw [h.missing.1]; simp
    have y : touches w.relay.1 w.answer := (in_place ..).mpr (.inl rfl)
    exact ⟨k,w.relay,a,y,rfl⟩
  have b : released w.latched w.u = {w.answer} := by
    change (options w.lost).filter (Notified w.latched w.u) = _
    rw [r,filter_singleton,if_pos m]
  exact ⟨b,r,b.trans v.symm⟩

theorem Valid.renewal :
    act w.lost w.answer = w.renewed ∧ Visible w.lost w.answer ∧
    enabled w.renewed.here w.reply.1 w.reply.2 ∧ child w.reply ∉ w.renewed.here := by
  obtain ⟨b,c,n⟩ := h.missing
  obtain ⟨a,_,k,_,u,_⟩ := h.left_at_x
  refine ⟨?_,fun _ g => (n g).elim,⟨a,k,h.can_answer⟩,?_⟩
  · rw [act,if_pos c,if_neg n,b]
    have y : touches w.relay.1 w.answer := (in_place ..).mpr (.inl rfl)
    have q : release w.u w.relay = w.reply := rfl
    simp [born,h.returns,insert_erase a,filter_singleton,y,q,renewed]
  · rw [show child w.reply = w.x from h.later]
    exact u

theorem Valid.finish :
    options w.renewed = {w.reply} ∧ act w.renewed w.reply = w.finished ∧
    Visible w.renewed w.reply ∧ Quiet w.finished := by
  obtain ⟨_,_,c,n⟩ := h.renewal
  have a : Ready w.renewed w.reply := ⟨mem_singleton_self _,c⟩
  refine ⟨?_,?_,fun _ g => (n g).elim,rfl⟩
  · change ({w.reply} : Finset (Call H)).filter (Ready w.renewed) = _
    rw [filter_singleton,if_pos a]
  · rw [act,if_pos c,if_neg n]
    have m : insert w.x w.latched.here = w.waiting.here := insert_erase h.at_loss.2.1
    simp [born,renewed,finished,show child w.reply = w.x from h.later,m]

theorem Valid.only_two : Ends true w.lost 2 w.finished := by
  obtain ⟨g,k,_,_⟩ := h.renewal
  obtain ⟨b,y,u,a⟩ := h.finish
  exact Ties.only h.signal.2.1 g (fun _ => k)
    (Ties.only b y (fun _ => u) (Ties.finish a))

theorem Valid.actual_recovery :
    let b := released w.latched w.u
    (∃ l, Over w.lost b l) ∧
    ∀ l, Over w.lost b l → l = [w.answer,w.reply] ∧
      VisiblePath w.lost l ∧ sceneAfter w.lost l = w.finished ∧
      (sceneAfter w.lost l).here = w.board.here.erase w.v := by
  dsimp only
  have m := h.signal.2.2
  have r := h.only_two
  refine ⟨?_,?_⟩
  · obtain ⟨l,t⟩ := r.1
    exact ⟨l,(over_iff m _).mpr t⟩
  intro l k
  have c := (over_iff m _).mp k
  obtain ⟨count,last⟩ := r.result c
  refine ⟨?_,(r.2 _ c.1).2.1 rfl,last,last.symm ▸ rfl⟩
  rcases l with _|⟨f,_|⟨g,_|⟨j,l⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at count
  · contradiction
  · contradiction
  · have y := ready_iff.mp c.1.1
    rw [h.signal.2.1,mem_singleton] at y
    subst f
    have b := ready_iff.mp c.1.2.1
    rw [h.renewal.1,h.finish.1,mem_singleton] at b
    rw [b]
  · omega

end Composite.Ties.Return.Trial
