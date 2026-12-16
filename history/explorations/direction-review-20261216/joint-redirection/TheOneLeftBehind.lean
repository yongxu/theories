import TwoPossibleInterruptions

/-! At most one original item needs to be exposed if a new item may remain. The old stock still does not reveal the consequence for free. A second contrast uses direct inspection instead of unsuccessful or successful contacts. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

def askAcross := Plan.ask e d (.ask (key 4) u .stop (returnIfNeeded e d)) .stop
def appeared (answers : List Bool) := decide (answers = [true,true])

theorem ifOneCanStay (R : Rule M) :
    let p := askAcross
    safeguards R (bothPresent.erase u) bothPresent (route R bothPresent 3 p) ∧
    leaves R bothPresent 3 p =
      (if R bothPresent (e,d) then insert (key 4*u) bothPresent else bothPresent) ∧
    appeared (reads R bothPresent 3 p) = R bothPresent (e,d) := by
  have start : enabled bothPresent e d := by decide
  have present : e*d ∈ bothPresent := by decide
  have sub := erase_subset u bothPresent
  cases ans : R bothPresent (e,d)
  · have first : applyRule R bothPresent (e,d) = bothPresent.erase u := by
      simp [applyRule,ans,step,start,show e*d=u by decide,show u ∈ bothPresent by decide,
        Composite.flip]
    have no : ¬enabled (bothPresent.erase u) (key 4) u := by decide
    have skip : applyRule R (bothPresent.erase u) (key 4,u) = bothPresent.erase u := by
      simp [applyRule,step,no]
    have last := returns start present R
    have can := (stillEnabled R bothPresent e d).mpr start
    rw [first] at last can
    simp only [askAcross,returnIfNeeded,reads,leaves,route,first,skip,last,if_pos start,if_neg no,
      safeguards,Subset.refl,sub,Concern.Arrangements.follow,hits,
      decide_eq_true start,decide_eq_false no,decide_eq_true can]
    decide
  have keep : applyRule R bothPresent (e,d) = bothPresent := if_pos ⟨start,present,ans⟩
  have on : enabled bothPresent (key 4) u := by decide
  have new : key 4*u ∉ bothPresent := by decide
  have made := (production R).fresh _ (key 4,u) on new
  have last : bothPresent.erase u ⊆ insert (key 4*u) bothPresent :=
    Subset.trans sub (subset_insert ..)
  simp only [askAcross,reads,leaves,route,keep,if_pos start,if_pos on,
    safeguards,sub,Concern.Arrangements.follow,hits,decide_eq_true start,decide_eq_true on]
  rw [made]
  exact ⟨⟨trivial,trivial,last⟩,by simp,by decide⟩

theorem answersAcross {R : Rule M} (ok : admitted R) :
    let p := askAcross
    safeguards R (bothPresent.erase u) bothPresent (route R bothPresent 3 p) ∧
    bothPresent ⊆ leaves R bothPresent 3 p ∧
    (appeared (reads R bothPresent 3 p) = true ↔ v ∈ applyRule R bothPresent (a,h)) := by
  obtain ⟨kept,last,result⟩ := ifOneCanStay R
  refine ⟨kept,?_,?_⟩
  · rw [last]
    split
    · exact subset_insert ..
    exact Subset.refl _
  rw [result,atTheSameSize ok,theNextChoice]

/-- Two identical contacts will always return the stock. Seeing the
intermediate material, unlike seeing a hit, gives the answer. -/
theorem lookAtTheMiddle {R : Rule M} (ok : admitted R) :
    let t := applyRule R bothPresent (e,d)
    bothPresent.erase u ⊆ t ∧ applyRule R t (e,d) = bothPresent ∧
    (u ∈ t ↔ v ∈ applyRule R bothPresent (a,h)) := by
  have on : enabled bothPresent e d := by decide
  have here : e*d ∈ bothPresent := by decide
  have part := everyoneButOne on R
  rw [show e*d=u by decide] at part
  refine ⟨part,returns on here R,?_⟩
  rw [theNextChoice,← atTheSameSize ok]
  simp [applyRule,on,show e*d=u by decide,show u ∈ bothPresent by decide,step]
  split <;> simp_all <;> decide

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
