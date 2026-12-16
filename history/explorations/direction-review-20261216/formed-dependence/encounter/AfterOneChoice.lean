import WithOthers

/-! No constraints on unrelated items or births at the other sites
beyond the exclusions stated here. The middle step is exactly where
a change in the sensory assumption can make a new response possible. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] {w : Trial H}
  (h : Valid w) (a : Surround H) (i : Bool)
include h

theorem Valid.more_wake (x : a.Free w.x) :
    go (full i) (a.put w.waiting) w.reply =
    (a.put w.latched,departing i (a.put w.waiting) w.reply ∪ {w.answer}) := by
  have b : enabled w.waiting.here w.reply.1 w.reply.2 := h.at_loss.1
  have u : a.Free (child w.reply) := by rw [show child w.reply = w.x from h.later]; exact x
  have t := h.after_reply (full i)
  rw [wake,h.transfer,h.no_further,no_signal _ (s := w.waiting) rfl] at t
  simp only [full,if_true,empty_union,union_empty] at t
  rw [go,wake,a.same_act b u,h.transfer,a.same_options h.living.2.2.1,
    a.same_heard b u h.living.2.1,no_signal _ (s := w.waiting) rfl]
  change (_, (departing i _ _ ∪ (options w.latched \ w.waiting.calls)) ∪ ∅) = _
  rw [t,union_empty]

theorem Valid.rest (x : a.Free w.x) (u : a.Free w.u) :
    Forced (full i) (a.put w.latched,{w.answer}) [w.answer,w.answer,w.reply]
      (a.put w.finished,∅) := by
  have m : a.Free (child w.answer) := h.returns.symm ▸ u
  have n : a.Free (child w.reply) := by rw [show child w.reply = w.x from h.later]; exact x
  obtain ⟨_,_,p,q,r⟩ := h.living
  have k : enabled w.paid.here w.answer.1 w.answer.2 := h.missing.2.1
  have v : child w.answer ∉ w.paid.here := h.missing.2.2
  have z := h.renewal.2.2.1
  have d : departing (full i).identify (a.put w.latched) w.answer =
      departing (full i).identify w.latched w.answer := by
    rw [a.unoffered m (s := w.latched) rfl,no_prior _ _ _ rfl]
  refine Forced.one rfl (a.enabled_still h.removes_u.1) ?_
  rw [a.same_go _ h.removes_u.1 m p d,h.removes_u.2.2.1,h.after_try]
  refine Forced.one rfl (a.enabled_still k) ?_
  rw [a.same_go _ k m q (a.new_in_both m v _),h.removes_u.2.2.2.2.2,h.after_return]
  refine Forced.one rfl (a.enabled_still z) ?_
  rw [a.same_go _ z n r (a.new_in_both n h.renewal.2.2.2 _),h.finish.2.1,h.at_rest]
  exact .quiet rfl

theorem Valid.after_choice (x : a.Free w.x) (u : a.Free w.u)
    (d : departing i (a.put w.waiting) w.reply = ∅) :
    Forced (full i) (go (full i) (a.put w.waiting) w.reply)
      [w.answer,w.answer,w.reply] (a.put w.finished,∅) := by
  rw [h.more_wake a i x,d,empty_union]
  exact h.rest a i x u

theorem Valid.no_added_links (p : a.links = ∅) :
    departing i (a.put w.waiting) w.reply = ∅ := by
  have z : offered i (a.put w.waiting) w.reply = offered i w.waiting w.reply := by
    simp only [offered,eligible,saw,remains,remove,Surround.put,p,union_empty]
  simp [departing,z,h.none_offered]

end Composite.Ties.Return.Trial
