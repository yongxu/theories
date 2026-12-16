import WhatUCanMakeInTime

/-! The new exit for U is consequential. Both genuine responses
are triggered by the same loss. One recreates U via T and P, not
via X. The other removes Q and leaves U absent. -/
namespace Composite.Ties.Return.Gap
open Finset Generative Composite.Possibility.Four Interval

def replaceU : Call G := (T,P)
def absentU : Scene G := ⟨watching.here.erase U,{makeQ},{undoU},∅,∅⟩
def anotherU : Scene G := ⟨watching.here,{replaceU,makeQ},{undoU},∅,∅⟩
def noU : Scene G := ⟨absentU.here.erase Q,∅,{makeQ},∅,∅⟩

theorem leaving :
    record watching undoU absentU ∧ record absentU replaceU anotherU ∧
    record absentU makeQ noU := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem leaves_two :
    react (net watching) undoU = (net absentU,{replaceU,makeQ}) ∧
    react (net absentU) replaceU = (net anotherU,∅) ∧
    react (net absentU) makeQ = (net noU,∅) := by
  obtain ⟨u,v,w⟩ := leaving
  have z : Made absentU := u.2.2 ▸ made_witness.after undoU
  rw [made_witness.direct u.2.1,z.direct v.2.1,z.direct w.2.1,u.2.2,v.2.2,w.2.2]
  exact ⟨congrArg (Prod.mk _) (show departing false watching undoU = {replaceU,makeQ} by decide),
    congrArg (Prod.mk _) (show departing false absentU replaceU = ∅ by decide),
    congrArg (Prod.mk _) (show departing false absentU makeQ = ∅ by decide)⟩

theorem all_responses (l : Script G) (t : Pulse G) :
    Trace nearProcess (react (net watching) undoU) l t ↔
      (l = [] ∧ t = react (net watching) undoU) ∨
      (l = [replaceU] ∧ t = (net anotherU,∅)) ∨
      (l = [makeQ] ∧ t = (net noU,∅)) := by
  obtain ⟨u,v,w⟩ := leaves_two
  rw [u]
  constructor
  · intro h
    cases h with
    | nil => exact .inl ⟨rfl,rfl⟩
    | @cons _ _ _ e j s p =>
      obtain ⟨k,_,rfl⟩ := s
      rcases mem_insert.mp k with rfl|d
      · rw [v,no_pulse] at p
        obtain ⟨rfl,rfl⟩ := p
        exact .inr (.inl ⟨rfl,rfl⟩)
      · obtain rfl := mem_singleton.mp d
        rw [w,no_pulse] at p
        obtain ⟨rfl,rfl⟩ := p
        exact .inr (.inr ⟨rfl,rfl⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .nil _
    · exact .cons ⟨mem_insert_self _ _,leaving.2.1.1,v.symm⟩ (.nil _)
    · exact .cons ⟨mem_insert_of_mem (mem_singleton_self _),leaving.2.2.1,w.symm⟩ (.nil _)

theorem recovered_what :
    U ∉ absentU.here ∧ U ∈ anotherU.here ∧ U ∉ noU.here ∧
    Q ∈ anotherU.here ∧ Q ∉ noU.here ∧
    anotherU.here = watching.here ∧
    extra ∈ (view watching {X}).cuts ∧ extra ∉ (view anotherU {X}).cuts ∧
    replaceU ∈ anotherU.parents ∧ attach ∉ anotherU.parents ∧
    enabled noU.here T P ∧ U ∈ (act noU replaceU).here := by
  have q : enabled noU.here replaceU.1 replaceU.2 := by decide
  have v : child replaceU = U := by decide
  have c : U ∈ (act noU replaceU).here := by
    rw [← v,switched q];decide
  exact ⟨by decide,by decide,by decide,by decide,by decide,rfl,
    by decide,by decide,by decide,by decide,q,c⟩

end Composite.Ties.Return.Gap
