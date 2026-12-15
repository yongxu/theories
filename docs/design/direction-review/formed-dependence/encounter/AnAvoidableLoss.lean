import WhatItUndoes

/-! Complete range of the three responses. Recovering u and x at
the end of an actual excursion differs from never having lost them. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def predicted (r : Rule) : Script H × Scene H :=
  if r.atBreak then
    if r.tryNew then
      if r.listen then (w.round,w.finished) else ([w.reply,w.answer],w.paid)
    else ([w.reply],w.latched)
  else ([],w.waiting)

def beginAt (r : Rule) : Window H := go r w.board w.last

variable {w} (h : Valid w)
include h

theorem Valid.all_cases (r : Rule) :
    Forced r (w.beginAt r) (w.predicted r).1 ((w.predicted r).2,∅) := by
  rw [beginAt,predicted]
  split
  next p =>
    have u : wake r w.board w.last = {w.reply} := by rw [h.start_break,if_pos p]
    split
    next n =>
      have y : wake r w.waiting w.reply = {w.answer} := by rw [h.after_reply,if_pos n]
      split
      next q =>
        refine Forced.build u ?_
        rw [h.one_scene.1]
        refine Forced.build y ?_
        rw [h.transfer]
        refine Forced.build (show wake r w.latched w.answer = {w.answer} by
          rw [h.after_try,if_pos q]) ?_
        rw [h.removes_u.2.2.1]
        refine Forced.build (show wake r w.paid w.answer = {w.reply} by
          rw [h.after_return,if_pos n]) ?_
        rw [h.removes_u.2.2.2.2.2,go,h.finish.2.1,h.at_rest]
        exact .quiet rfl
      next q =>
        refine Forced.build u ?_
        rw [h.one_scene.1]
        refine Forced.build y ?_
        rw [h.transfer,go,h.removes_u.2.2.1,h.after_try,if_neg q]
        exact .quiet rfl
    next n =>
      refine Forced.build u ?_
      rw [h.one_scene.1,go,h.transfer,h.after_reply,if_neg n]
      exact .quiet rfl
  next p =>
    rw [go,h.one_scene.1,h.start_break,if_neg p]
    exact .quiet rfl

theorem Valid.prefixes (r : Rule) (l : Script H) :
    Feasible (process r) (w.beginAt r) l ↔ l <+: (w.predicted r).1 :=
  (h.all_cases r).exact l

theorem Valid.without_a_menu (i : Bool) :
    let r := full i
    Trace (process r) (w.beginAt r) [w.reply,w.answer,w.answer,w.reply] (w.finished,∅) ∧
    ∀ l t, Trace (process r) (w.beginAt r) l t → Stopped t →
      l = [w.reply,w.answer,w.answer,w.reply] ∧ t = (w.finished,∅) :=
  ⟨(h.all_cases _).runs.1,fun _ _ => (h.all_cases _).finished⟩

theorem Valid.exact_cost (r : Rule) :
    let pair := w.predicted r
    (w.x ∈ pair.2.here ↔ ¬ r.atBreak ∨ (r.tryNew ∧ r.listen)) ∧
    (w.u ∈ pair.2.here ↔ ¬ r.atBreak ∨ ¬ r.tryNew ∨ r.listen) ∧
    (pair.1 ≠ [] ∧ pair.2.here = w.waiting.here ↔ r.atBreak ∧ r.tryNew ∧ r.listen) := by
  have p : w.u ∈ w.waiting.here := h.at_loss.1.1
  have q : w.x ∈ w.waiting.here := h.at_loss.2.1
  have y := h.left_at_x.2.2.2.2.1
  have z := h.removes_u.2.2.2.2.1
  have g := h.left_at_x.1
  have m := h.removes_u.2.2.2.1
  have n : w.latched.here ≠ w.waiting.here := fun a => y (a.symm ▸ q)
  have t : w.paid.here ≠ w.waiting.here := fun a => m (a.symm ▸ p)
  have b : w.finished.here = w.waiting.here := rfl
  cases a : r.atBreak <;> cases d : r.tryNew <;> cases e : r.listen <;>
    simp [predicted,a,d,e,round,p,q,y,z,g,m,n,t,b]

/-- Same immediate inventory at both endpoints, different
capabilities under a repeated external encounter. -/
theorem Valid.spent (i : Bool) :
    w.waiting.here = w.finished.here ∧ w.v ∉ w.finished.here ∧
    wake (full i) w.waiting w.reply = {w.answer} ∧
    wake (full i) w.finished w.reply = ∅ ∧
    (act w.waiting w.reply).here = (act w.finished w.reply).here ∧
    w.x ∉ (act w.finished w.reply).here := by
  have a : (act w.waiting w.reply).here = (act w.finished w.reply).here := by
    rw [matter,matter]; rfl
  have c : enabled w.finished.here w.reply.1 w.reply.2 := h.at_loss.1
  have e : child w.reply ∈ w.finished.here := by
    rw [show child w.reply = w.x from h.later]; exact h.at_loss.2.1
  have z : w.finished.parents = {w.reply,w.answer} := rfl
  have y : offered i w.finished w.reply = ∅ := by
    have b : ¬touches (child w.reply) w.reply := by
      rw [show child w.reply = w.x from h.later]; exact h.actor
    have k : ¬touches (child w.reply) w.answer := by
      rw [show child w.reply = w.x from h.later]; exact h.ports.2.1
    simp [offered,z,b,k,filter_insert,filter_singleton]
  have o : options (act w.finished w.reply) = ∅ := by
    have t : joins w.finished w.reply = ∅ := by
      simp [joins,show w.finished.cuts = ∅ from rfl]
    simp [options,act,c,e,cut,t,remove,show w.finished.calls = ∅ from rfl]
  refine ⟨rfl,h.left_at_x.2.2.2.2.2,?_,?_,a,?_⟩
  · rw [h.after_reply]; rfl
  · simp [wake,full,departing,y,o,no_signal (s := w.finished) w.reply rfl]
  · rw [← a,h.transfer]
    exact h.left_at_x.2.2.2.2.1

end Composite.Ties.Return.Trial
