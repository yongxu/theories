import FromOneMoment

/-! What does trying the first opening actually do? The two
participants will remove u, not add it. That loss is itself the
event which makes another attempt possible. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

theorem no_signal {s : Scene H} (e : Call H) (n : s.later = ∅) : heard s e = ∅ := by
  unfold heard
  split
  · apply eq_empty_of_forall_notMem
    intro f h
    obtain ⟨_,t,a,_⟩ := report_iff.mp h
    exact notMem_empty t (n ▸ (actual_loss a).1)
  · rfl

theorem no_prior (s : Scene H) (e : Call H) (i : Bool) (n : s.parents = ∅) :
    departing i s e = ∅ := by simp [departing,offered,n]

theorem new_birth (r : Rule) (s : Scene H) (e : Call H) (n : child e ∉ s.here) :
    wake r s e = if r.tryNew then options (act s e) \ s.calls else ∅ := by
  simp [wake,no_birth_trigger _ n,heard,n]

namespace Trial
variable (w : Trial H)

def paid : Scene H := {w.lost with cuts := {w.answer}}
def round : Script H := [w.reply,w.answer,w.answer,w.reply]

variable {w} (h : Valid w)
include h

theorem Valid.removes_u :
    enabled w.latched.here w.answer.1 w.answer.2 ∧ child w.answer ∈ w.latched.here ∧
    act w.latched w.answer = w.paid ∧
    w.u ∉ w.paid.here ∧ w.x ∉ w.paid.here ∧
    act w.paid w.answer = w.renewed := by
  obtain ⟨u,j,_,z,n,_⟩ := h.left_at_x
  have b : enabled w.latched.here w.answer.1 w.answer.2 :=
    orient w.d j z h.competitive
  have m : child w.answer ∈ w.latched.here := h.returns.symm ▸ u
  have c : touches w.u w.reply := .inl rfl
  refine ⟨b,m,?_,notMem_erase _ _,fun t => n (mem_erase.mp t).2,?_⟩
  · have g : joins w.latched w.answer = ∅ := by simp [joins,latched]
    have y : ¬ touches w.u w.answer := by
      simp [answer,in_place,(h.off h.selected).1,Ne.symm h.separate.2.2.2.2.2.2.2.2.1]
    rw [act,if_pos b,if_pos m]
    simp [cut,paid,lost,remove,h.returns,g,show w.latched.cuts = {w.reply} by rfl,
      filter_insert,filter_singleton,y,c]
  · obtain ⟨q,k,v⟩ := h.missing
    have a : w.paid.here = w.lost.here := rfl
    rw [act,a,if_pos k,if_neg v]
    have t := h.renewal.1
    rw [act,if_pos k,if_neg v] at t
    rw [← t,paid,q]
    simp [born]

theorem Valid.start_break (r : Rule) :
    wake r w.board w.last = if r.atBreak then {w.reply} else ∅ := by
  have a : options w.waiting = ∅ := rfl
  have b := (h.both_tests r.identify).1
  simp [wake,b,h.one_scene.1,a,no_signal (s := w.board) w.last rfl]

theorem Valid.after_reply (r : Rule) :
    wake r w.waiting w.reply = if r.tryNew then {w.answer} else ∅ := by
  have b : options w.latched = {w.answer} := by
    have m : Ready w.latched w.answer := ⟨mem_singleton_self _,h.removes_u.1⟩
    change ({w.answer} : Finset (Call H)).filter _ = _
    rw [filter_singleton,if_pos m]
  simp [wake,h.no_further,h.transfer,b,show w.waiting.calls = ∅ from rfl,
    no_signal (s := w.waiting) w.reply rfl]

theorem Valid.after_try (r : Rule) :
    wake r w.latched w.answer = if r.listen then {w.answer} else ∅ := by
  obtain ⟨a,k,t,_⟩ := h.removes_u
  have m : options w.paid = options w.lost := rfl
  have x : heard w.latched w.answer = {w.answer} := by
    rw [heard,if_pos ⟨a,k⟩,h.returns,h.signal.1]
  simp [wake,x,no_prior w.latched w.answer r.identify rfl,t,m,h.signal.2.1,
    show w.latched.calls = {w.answer} from rfl]

theorem Valid.after_return (r : Rule) :
    wake r w.paid w.answer = if r.tryNew then {w.reply} else ∅ := by
  have k : child w.answer ∉ w.paid.here := h.missing.2.2
  have y : w.paid.calls = {w.answer} := h.signal.2.2.symm.trans h.signal.1
  have n : w.reply ≠ w.answer := by
    intro m
    have a : w.x = w.u := (show child w.reply = w.x from h.later).symm.trans
      ((congrArg child m).trans h.returns)
    exact h.separate.2.2.2.2.2.2.2.1 a.symm
  rw [new_birth _ _ _ k,h.removes_u.2.2.2.2.2,h.finish.1,y]
  split
  · ext e; simp only [mem_sdiff,mem_singleton]; grind
  · rfl

theorem Valid.at_rest (r : Rule) : wake r w.renewed w.reply = ∅ := by
  rw [new_birth _ _ _ h.renewal.2.2.2,h.finish.2.1,show options w.finished = ∅ from h.finish.2.2.2]
  simp

end Trial
end Composite.Ties.Return
