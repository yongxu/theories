import HearingItAtHome
import QuietTwice

/-! A reachable history in which the old cut is the sole obstruction. Its repetition no longer changes any of the available reports, even for observers who remember their own encounters. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def priorLoss := Ties.act together (T,J)
def againHere := Ties.act priorLoss (P,U)
def priorCut := Ties.act againHere (K,A)

theorem familiarPair :
    Withdrawal together (T,J) ∧ X ∉ priorLoss.here ∧
    enabled priorLoss.here P U ∧ Visible priorLoss (P,U) ∧ child (P,U) = X ∧
    X ∈ againHere.here ∧ Ready againHere (U,K) ∧
    (T,J) ∈ againHere.cuts ∧ sawLoss againHere (U,K) X ∧
    Withdrawal againHere (K,A) ∧ child (K,A) = P ∧
    P ∉ priorCut.here ∧ X ∈ priorCut.here := by decide

theorem stillPresent : X ∈ priorCut.here := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p⟩ := familiarPair
  exact p

theorem outOfDate :
    Ready priorCut (U,K) ∧ X ∉ layer priorCut (U,K) 2 ∧
    (T,J) ∈ priorCut.cuts ∧ (T,U) ∈ priorCut.calls ∧
    (T,J) ∈ causes priorCut X ∧ ¬participating (U,K) (T,J) = true ∧
    (∀ f ∈ causes priorCut X, incidentTo (layer priorCut (U,K) 1) f ∧
      (f ∈ priorCut.cuts ↔ f = (T,J))) := by decide

theorem exactReplay :
    let t := Ties.act priorCut (T,J)
    Ready t (U,K) ∧ X ∉ t.here ∧ readings t (U,K) 1 = readings priorCut (U,K) 1 := by
  obtain ⟨ready,far,old,_,c,_⟩ := outOfDate
  exact missingAlternative ready stillPresent far c
    (fun b => b.2 old)

theorem repeatHidden :
    ¬ ∃ rule : Option G → Reports G 1 → Bool,
      answersWithNotice (fun _ => true) (participating (U,K)) rule priorCut (U,K) X := by
  have sound : Sound together := by simp only [Sound,Has];decide
  have good : Sound priorCut := live_act (live_act (live_act sound _) _) _
  obtain ⟨ready,far,old,_,c,p,_⟩ := outOfDate
  intro works
  have k := (thoseTheyMiss good ready stillPresent far).mp works
  exact (k (T,J) c (by simp [silentPart,p])).2 old

theorem aDifferentPermission :
    ∃ rule : Reports G 1 → Bool,
      withdrawnBy (fun f => decide (f ≠ (T,J))) rule priorCut (U,K) X := by
  have sound : Sound together := by simp only [Sound,Has];decide
  have good : Sound priorCut := live_act (live_act (live_act sound _) _) _
  obtain ⟨ready,far,_,_,_,_,all⟩ := outOfDate
  apply (anyRule good ready stillPresent far).mpr
  intro f c p
  exact ⟨(all f c).1,fun z => of_decide_eq_true p ((all f c).2.mp z)⟩

theorem threeNamesMiss :
    let t := Ties.act together (K,J)
    enabled together.here K J ∧ Ready t (U,K) ∧ X ∈ t.here ∧
    X ∉ layer t (U,K) 3 ∧ ¬Visible together (K,J) := by decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
