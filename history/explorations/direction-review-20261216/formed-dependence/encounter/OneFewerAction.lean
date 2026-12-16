import WhatTheActingPairLacks

/-! Replace the global test by the immediate view. This is *not*
a model of separate occurrences. Insertion into a set silently
merges the new result with the distant existing one. -/
namespace Composite.Ties.Return
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]

def shallow (r : Rule) (s : Scene H) (e : Call H) :=
  fromTest r s e (decide (child e ∈ one s e))

def immediate (r : Rule) : Process (Window H) (Call H) where
  step s e t := e ∈ s.2 ∧ enabled s.1.here e.1 e.2 ∧ t = shallow r s.1 e

namespace Trial
variable (w : Trial H)
def merged : Scene H := {w.renewed with cuts := {w.reply}}

variable {w} (h : Valid w)
include h

theorem Valid.here_silent :
    born w.latched w.answer = w.merged ∧
    w.merged.here = w.latched.here ∧
    (act w.latched w.answer).here ≠ w.merged.here := by
  have v : w.reply ≠ w.answer := by
    intro k
    apply h.separate.2.2.2.2.2.2.2.1
    exact h.returns.symm.trans ((congrArg child k.symm).trans h.later)
  have r : touches w.relay.1 w.answer := (in_place ..).mpr (.inl rfl)
  have k : release w.u w.relay = w.reply := rfl
  have g := h.left_at_x.1
  have n : w.answer ∉ ({w.reply} : Marks H) := by simpa using Ne.symm v
  refine ⟨?_,rfl,?_⟩
  · simp [born,show w.latched.cuts = {w.reply} from rfl,
      show w.latched.parents = ∅ from rfl,show w.latched.later = {w.relay} from rfl,
      show w.latched.calls = {w.answer} from rfl,h.returns,insert_eq_of_mem g,merged,
      renewed,filter_singleton,r,k,erase_eq_of_notMem n]
  · rw [h.removes_u.2.2.1]
    exact fun q => h.removes_u.2.2.2.1 (q.symm ▸ (show w.u ∈ w.merged.here from g))

theorem Valid.local_attempt (i : Bool) :
    shallow (full i) w.latched w.answer = (w.merged,{w.reply}) := by
  have b : child w.answer ∉ one w.latched w.answer := by rw [h.returns]; exact h.no_direct.2.1
  have y : options w.merged = {w.reply} := h.finish.1
  have u : w.reply ≠ w.answer := by
    intro k
    exact h.separate.2.2.2.2.2.2.2.1
      (h.returns.symm.trans ((congrArg child k.symm).trans h.later))
  have z : ({w.reply} : Marks H) \ {w.answer} = {w.reply} := by
    ext e; simp only [mem_sdiff,mem_singleton]; grind
  simp [shallow,fromTest,full,h.removes_u.1,b,h.here_silent.1,y,
    show w.latched.calls = {w.answer} from rfl,z]

theorem Valid.local_last (i : Bool) :
    shallow (full i) w.merged w.reply = (w.finished,∅) := by
  have m : enabled w.merged.here w.reply.1 w.reply.2 := h.renewal.2.2.1
  have v : child w.reply ∉ w.merged.here := h.renewal.2.2.2
  have q : Sound w.merged := by
    have u := h.living.2.2.2.2
    exact ⟨u.1,fun f b => by
      have p : f = w.reply := mem_singleton.mp b
      subst f; exact ⟨m.1,m.2.1⟩,u.2.2⟩
  have y : born w.merged w.reply = w.finished := by
    have b := h.finish.2.1
    rw [act,if_pos h.renewal.2.2.1,if_neg h.renewal.2.2.2] at b
    rw [← b]
    simp [born,merged,renewed]
  have a : child w.reply ∉ one w.merged w.reply := fun b => v (inside q _ b)
  simp [shallow,fromTest,m,a,y,show options w.finished = ∅ from h.finish.2.2.2]

theorem Valid.same_endpoint (i : Bool) :
    let r := full i
    let word := [w.reply,w.answer,w.reply]
    Trace (immediate r) (shallow r w.board w.last) word (w.finished,∅) ∧
    ¬ Feasible (process r) (w.beginAt r) word ∧
    Trace (process r) (w.beginAt r) w.round (w.finished,∅) := by
  dsimp only
  have y : w.answer ≠ w.reply := by
    intro m
    exact h.separate.2.2.2.2.2.2.2.1 (h.returns.symm.trans ((congrArg child m).trans h.later))
  refine ⟨?_,?_,(h.without_a_menu i).1⟩
  · have x : shallow (full i) w.board w.last = (w.waiting,{w.reply}) := by
      rw [shallow,(h.enough _).1,go,h.one_scene.1,h.start_break]; rfl
    have g : shallow (full i) w.waiting w.reply = (w.latched,{w.answer}) := by
      rw [shallow,(h.enough _).2.1,go,h.transfer,h.after_reply]; rfl
    rw [x]
    exact .cons (m := (w.latched,{w.answer})) ⟨mem_singleton_self _,h.at_loss.1,g.symm⟩
      (.cons (m := (w.merged,{w.reply}))
        ⟨mem_singleton_self _,h.removes_u.1,(h.local_attempt i).symm⟩
        (.cons ⟨mem_singleton_self _,h.renewal.2.2.1,(h.local_last i).symm⟩ (.nil _)))
  · rw [h.prefixes]
    rintro ⟨l,u⟩
    change [w.reply,w.answer,w.reply] ++ l = w.round at u
    simp [round,Ne.symm y] at u

end Trial
end Composite.Ties.Return
