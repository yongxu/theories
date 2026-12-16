import NeitherEarlyNorLate
import WillItStartAgain

/-! No pause is requested in either history. Start with no obligations. After all the original and locally induced contacts have settled, even the old eight-state fields agree everywhere. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

@[implicit_reducible] private def liveDecision (t : State M) : (L : Script M) → Decidable (Live t L)
  | [] => isTrue trivial
  | (x,y)::L =>
    haveI := liveDecision (step t x y) L
    inferInstanceAs (Decidable (enabled t x y ∧ Live (step t x y) L))

attribute [local instance] liveDecision

def firstPlace (L : Script M) : Place M := ⟨source,fun _ => fresh,∅,L⟩
def opened (j : Bool) := firstPlace (Pending.before j ++ remaining j)
def renewed : Place M := ⟨complete, readyMark,∅,[]⟩

set_option maxHeartbeats 1100000 in
theorem unbroken (P : Place M → Prop) :
    ensures (opened false) P ↔ P renewed := by
  have ok : Live source (Pending.before false ++ remaining false) := by
    decide
  have done : run source (Pending.before false ++ remaining false) = complete := by decide
  rw [opened,firstPlace,noOthers (ofLive ok),done,sequence,Pending.order.2.2.1]
  rfl

def leftover : Script M := [(key 4,d),(key 4,d)]

theorem opportunity :
    let s := run source firstCalls
    Live source firstCalls ∧
    g ∈ s ∧ b ∉ s ∧ f*key 4 = b ∧ enabled s f (key 4) ∧ b*g ≠ g*b ∧
    freeOf b g leftover ∧ Live (step s f (key 4)) leftover := by
  unfold freeOf
  decide

theorem selfStarting (P : Place M → Prop) :
    ensures (opened true) P ↔ P renewed := by
  have prep : Pending.before true ++ remaining true =
      firstCalls ++ ((b,g)::(f,key 4)::leftover) := by decide
  have actual : Pending.before false ++ remaining false =
      firstCalls ++ ((f,key 4)::(leftover ++ [(b,g)])) := by decide
  obtain ⟨pre,y,no,eq,on,act,dis,valid⟩ := opportunity
  refine Iff.trans ?_ (unbroken P)
  rw [opened,opened,firstPlace,firstPlace,prep,actual,
    scheduled (ofLive pre),scheduled (ofLive pre),sameAsLast y no eq on act dis valid]
  have successful : Live (run source firstCalls) ((f,key 4)::(leftover ++ [(b,g)])) := by
    decide
  exact (noOthers (ofLive successful) P).symm

theorem anyEnd (j : Bool) (v : Place M) (h : finishes (opened j) v) :
    v = renewed := by
  have chooses : ensures (opened j) (fun z => z = renewed) := by
    cases j
    · exact (unbroken _).mpr rfl
    exact (selfStarting _).mpr rfl
  exact chooses v h

/-- The rules remain in force during all later ordinary events.
This continuation starts only after the original agenda and any
live invitations have both finished. -/
theorem afterSettlement (j : Bool) (v : Place M) (h : finishes (opened j) v)
    (es : List Event) :
    let L := schedule v.stock 4 es
    u ∈ v.stock ∧ v.records = ∅ ∧ handlesAll v.stock v.marks es ∧
      ensures {v with agenda := L} (fun w =>
        w = ⟨run v.stock L,written v.stock v.marks L,∅,[]⟩) := by
  rw [anyEnd j v h]
  have ok := (readyHere false).change false
  have made : step (now false) b g = complete := by decide
  change stays 4 (step (now false) b g) readyMark at ok
  rw [made] at ok
  exact ⟨by decide,rfl,noSwitch ok es⟩

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
