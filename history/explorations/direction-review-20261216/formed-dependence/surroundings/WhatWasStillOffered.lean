import AfterULeaves

/-! If L vanishes, the additional live relation permits U and T
to restore it. If T vanishes, that step is not offered. In either
case X can ask U when they re-create A. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval Generative

def putBack : Call G := (U,T)
def backL : Scene G :=
  ⟨watching.here,{putBack,attach},{loseL,extra},∅,∅⟩

theorem complete_one :
    record stillT putBack backL ∧
    react (net watching) loseL = (net stillT,{putBack}) ∧
    react (net stillT) putBack = (net backL,∅) ∧
    react (net watching) loseT = (net stillL,∅) := by
  obtain ⟨a,b,_⟩ := witness_present
  have c : Made stillT := a.2.2 ▸ made_witness.after loseL
  have k : record stillT putBack backL := by
    simp only [record,scene_eq]
    repeat' first | apply And.intro | decide
  rw [made_witness.direct a.2.1,c.direct k.2.1,made_witness.direct b.2.1,
    a.2.2,k.2.2,b.2.2,from_the_break.2.2.1,from_the_break.2.2.2.1]
  exact ⟨k,rfl,congrArg (Prod.mk _) (show departing false stillT putBack = ∅ by decide),rfl⟩

theorem no_substitute (l : Script G) (t : Pulse G) :
    (Trace nearProcess (react (net watching) loseL) l t ↔
      (l = [] ∧ t = (net stillT,{putBack})) ∨ (l = [putBack] ∧ t = (net backL,∅))) ∧
    (Trace nearProcess (react (net watching) loseT) l t ↔ l = [] ∧ t = (net stillL,∅)) := by
  obtain ⟨k,a,b,c⟩ := complete_one
  rw [a,c,no_pulse]
  refine ⟨?_,Iff.rfl⟩
  cases l with
  | nil => simp [trace_nil_iff,eq_comm]
  | cons e l =>
    rw [single_pulse _ k.1,b,no_pulse]
    simp only [List.cons_ne_nil,false_and,false_or,List.cons.injEq,and_assoc]

def pathL : Script G := [extra,other,makeQ,attach,loseL,putBack]
def pathT : Script G := [extra,other,makeQ,attach,loseT]

theorem to_the_question :
    sceneAfter losing pathL = backL ∧ sceneAfter losing pathT = stillL ∧
    togetherFrom X J losing pathL ∧ togetherFrom X J losing pathT := by
  obtain ⟨u,v,_⟩ := actual_break
  obtain ⟨a,b,_⟩ := witness_present
  simp only [pathL,pathT,sceneAfter,togetherFrom,u.2.2,v.2.2,unfolded.1.2.2,
    came_from_inside.2.2.2.2.2.2,a.2.2,b.2.2,complete_one.1.2.2]
  repeat' first | apply And.intro | decide

theorem the_earlier_offer :
    sends s₃ losing (participated other) X = {(J,ask)} ∧
    StillOurs X J ask s₃ (other::pathL) ∧ StillOurs X J ask s₃ (other::pathT) ∧
    (view backL {X}).cuts = {extra} ∧ (view stillL {X}).cuts = {extra} := by
  refine ⟨by decide,.inl ⟨at_the_break.1,?_⟩,.inl ⟨at_the_break.1,?_⟩,by decide,by decide⟩
  · rw [reversed_steps.2.1.2.2];exact to_the_question.2.2.1
  · rw [reversed_steps.2.1.2.2];exact to_the_question.2.2.2

end Composite.Ties.Return.Gap
