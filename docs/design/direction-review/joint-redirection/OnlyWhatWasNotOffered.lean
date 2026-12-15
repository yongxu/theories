import SelectiveSharing
import TheTwoRoutesToV

/-! Realize the same earlier contacts, read only M's incident information and then allow either of its two live calls first. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def spared (u : Bool) : Later G := if u then (M,true,P) else (M,false,T)
def unused (u : Bool) : Call G := if u then (D,P) else (T,U)
def selectiveAt (u : Bool) : Site := {(retained u) with later := (retained u).later.erase (spared u)}
def selected (u : Bool) : Site := {together with calls := together.calls.erase (unused u)}

theorem sameOrigin :
    Returns.execute root ∅ (past ++ supplement ++ [(T,X)]) = (twoOpen,twoOpen.calls) := by
  rw [executeAppend,beforeAnyMark actual_competition.1.2,actual_competition.2]
  have k : respond expanded ∅ (T,X) = twoOpen.calls := two_replies.2.2.2.2.2.2.1
  simp only [Returns.execute,k]
  have eq : pass expanded ∅ (T,X) = Ties.act expanded (T,X) := by simp [pass]
  rw [eq,two_replies.2.1]

theorem atM (u : Bool) :
    let a := firstAction u
    let b := secondAction u
    (twoOpen.calls.erase a).filter (touches M) = {b} ∧
    offered twoOpen M a ∩ offered twoOpen M b = {V} ∧
    release (child b) (spared u) = unused u ∧
    child (unused u) = V ∧
    (twoOpen.later.filter (fun t => t.1 = M ∧ ¬keepFor twoOpen twoOpen.calls a t)) =
      {spared u} := by
  cases u <;> decide

theorem firstResponse (u : Bool) :
    pass twoOpen twoOpen.calls (firstAction u) = selectiveAt u ∧
    respond twoOpen twoOpen.calls (firstAction u) = (selectiveAt u).calls := by
  refine ⟨?_,(retained_only u).2.1⟩
  cases u <;> simp only [scene_eq] <;> decide

theorem waiting (u : Bool) :
    Pending (selectiveAt u) (secondAction u) (delayed u) ∧
    born (selectiveAt u) (secondAction u) = selected u := by
  cases u <;> simp only [scene_eq] <;> decide

theorem eitherFirst (u : Bool) (l : Script G) :
    (running twoOpen twoOpen.calls (firstAction u :: l) ↔ Ties.Local (selectiveAt u) l) ∧
    (Ties.Local (selectiveAt u) l →
      Returns.execute twoOpen twoOpen.calls (firstAction u :: l) =
        (sceneAfter (selectiveAt u) l,(sceneAfter (selectiveAt u) l).calls)) := by
  have h := (actual_first u).1
  rw [running,Returns.execute,(firstResponse u).1,(firstResponse u).2,
    and_iff_right (show Lit twoOpen twoOpen.calls (firstAction u) from ⟨h,h.1⟩)]
  exact coincides (.inr ⟨_,_,(waiting u).1⟩) l

theorem bothRespond (u : Bool) :
    running twoOpen twoOpen.calls (replies u) ∧
    Returns.execute twoOpen twoOpen.calls (replies u) = (selected u,(selected u).calls) := by
  have eq : replies u = [firstAction u,secondAction u] := by cases u <;> rfl
  have later := (waiting u).1
  have run : Ties.Local (selectiveAt u) [secondAction u] := ⟨later.1,trivial⟩
  rw [eq,(eitherFirst u _).2 run,sceneAfter,sceneAfter,later.early,(waiting u).2]
  exact ⟨(eitherFirst u _).1.mpr run,rfl⟩

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
