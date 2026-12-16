import WhoCanStillAct
import TheFourthSource

/-! All possible single events, including external interventions. The four ways to remove X are derived from the actual repertoire, not from the active calls. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def reachX : Finset (Call G) := {(U,K),(P,U),(T,J),(L,T)}

set_option maxHeartbeats 1500000 in
theorem allPairs :
    (possibleContacts together).card = 120 ∧
    (surviving together (U,K)).card = 109 ∧ causes together X = reachX := by decide

theorem sameEvents (s : Site) (h : s.here = together.here) :
    possibleContacts s = possibleContacts together ∧
    surviving s (U,K) = surviving together (U,K) ∧ causes s X = reachX := by
  simp only [possibleContacts,surviving,causes,h]
  exact ⟨trivial,trivial,allPairs.2.2⟩

theorem differentCoverage (u : Bool) :
    coveredBy together (U,K) X ∧
    (coveredBy (selected u) (U,K) X ↔ u = true) ∧
    (coveredBy (afterTwo u) (U,K) X ↔ u = true) := by
  have x := (sameEvents (selected u) rfl).2.2
  have y := (sameEvents (afterTwo u) (by cases u <;> rfl)).2.2
  simp only [coveredBy,allPairs.2.2,x,y]
  cases u <;> decide

theorem allAtTwo (f : Call G) (h : enabled together.here f.1 f.2)
    (can : Ready (Ties.act together f) (U,K)) :
    let t := Ties.act together f
    X ∈ (nextUK t (decide (sawLoss t (U,K) X))).here := by
  have c : child (U,K) = X := by decide
  have cover := (differentCoverage false).1
  rw [← c] at cover
  have v := answerAfterOne (e := (U,K)) (by decide : child (U,K) ∈ together.here)
    (by decide) cover h can
  rw [c] at v
  simpa only [nextUK,decide_eq_true_eq] using v

theorem ifNoExtra :
    ¬ sawLoss together (U,K) X ∧ X ∈ together.here := by decide

theorem fourWitnesses :
    ∀ f ∈ reachX, Ready (Ties.act (selected false) f) (U,K) ∧
      (onOneSide (Ties.act (selected false) f) (U,K) f ↔ f ≠ (L,T)) ∧
      onOneSide (Ties.act together f) (U,K) f := by decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
