import PassItOn
import FromTheLesson

namespace Composite.Ties
variable {H : Type*} [Group H] [DecidableEq H]

omit [DecidableEq H] [Group H] in
theorem scene_eq (s t : Scene H) :
    s = t ↔ s.here = t.here ∧ s.parents = t.parents ∧
      s.cuts = t.cuts ∧ s.calls = t.calls ∧ s.later = t.later := by
  cases s; cases t; simp

/-- A checked stretch of the supplied environment, where no withdrawal
needs a product lookup beyond the participants' direct incidences.
No activation is being suppressed between attempts. -/
def Follows (s : Scene H) (l : Script H) (t : Scene H) :=
  (VisiblePath s l ∧ Cold s l) ∧ sceneAfter s l = t

theorem Follows.more {s t u : Scene H} {l r : Script H} (a : Follows s l t)
    (b : Follows t r u) : Follows s (l ++ r) u := by
  rw [Follows,visible_append,cold_append,after_append,a.2]
  exact ⟨⟨⟨a.1.1,b.1.1⟩,⟨a.1.2,b.1.2⟩⟩,b.2⟩

theorem Follows.implemented {s t : Scene H} {l : Script H} (h : Sound s)
    (a : Follows s l t) : throughLinks s l = t := (same_path h a.1.1).trans a.2

theorem follows_cons (s t : Scene H) (e : Call H) (l : Script H) :
    Follows s (e::l) t ↔ Visible s e ∧ sources s e = ∅ ∧ Follows (act s e) l t := by
  simp only [Follows,VisiblePath,Cold]
  rw [sceneAfter]
  tauto

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties
abbrev Site := Ties.Scene G
def root : Site := Ties.start old

def lostY : Site := ⟨{X,R,C},∅,{(X,R)},∅,∅⟩
def waitingW : Site := ⟨{X,W,C},∅,{(W,X)},∅,{(W,false,X)}⟩
def afterZ : Site := ⟨{X,W,Z,C},{(W,C)},{(W,X)},{(X,Z)},∅⟩
def waitingZ : Site := ⟨{X,Z,C},∅,{(Z,C)},{(X,Z)},{(Z,true,X)}⟩
def afterT : Site := ⟨{X,T,Z,C},{(X,Z)},{(Z,C)},{(T,X)},∅⟩
def waitingT : Site := ⟨{X,T,C},∅,{(X,T)},{(T,X)},{(T,true,C)}⟩
def afterU : Site := ⟨{U,X,T,C},{(T,X)},{(X,T)},{(U,C)},∅⟩

theorem first_two : Ties.Follows root [(X,Y),(X,R)] lostY := by
  simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide

theorem first_four : Ties.Follows root changeOne waitingW := by
  have h : Ties.Follows lostY [(R,X),(W,X)] waitingW := by
    simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide
  exact first_two.more h

theorem fifth : Ties.Follows waitingW [(W,C)] afterZ := by
  simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide

theorem sixth : Ties.Follows afterZ [(Z,C)] waitingZ := by
  simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide

theorem seventh : Ties.Follows waitingZ [(X,Z)] afterT := by
  simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide

theorem eighth : Ties.Follows afterT [(X,T)] waitingT := by
  simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide

theorem ninth : Ties.Follows waitingT [(T,X)] afterU := by
  simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide

/-- Two kinds of contact could now be initiated without a script. The first
is already possible one event earlier. Giving it priority and leaving the
rest of the old instructions unchanged removes T a second time. -/
theorem early :
    options afterZ = {(X,Z)} ∧ options waitingZ = {(X,Z)} ∧
    options afterT = {(T,X)} ∧ options waitingT = {(T,X)} ∧
    T ∈ afterT.here ∧ T ∉ (sceneAfter afterZ [(X,Z),(Z,C),(X,Z)]).here := by
  decide

end Composite.Possibility.Four.Echo.Linked
