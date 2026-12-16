import OneUnreportedContact

/-! After full sharing, two calls can change the same result. The inferred records cannot stand in for a report of its other source. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

theorem atBothReplies (u : Bool) :
    revise onHand (retained u) (secondAction u) together = onHand ∧
    revise onHand (selectiveAt u) (secondAction u) (selected u) = onHand := by
  cases u <;> decide

theorem secondSource :
    let b := revise onHand together (T,U) (afterOne true)
    SharedRun together together.calls [(T,U),(D,P)] ∧
      V ∈ (afterOne true).here ∧ child (D,P) = V ∧ ¬readPair b (D,P) ∧
      V ∈ (actOnRecord (afterOne true) b (D,P)).here ∧
      V ∉ (Ties.act (afterOne true) (D,P)).here := by
  refine ⟨(joint_outcome.1 _).mpr ?_,?_⟩
  · simp only [Ties.Local];decide
  decide

theorem bareRecordsNotEnough :
    ¬readThrough together onHand [(T,U),(D,P)] := by
  intro h
  obtain ⟨_,present,equal,unseen,_⟩ := secondSource
  exact unseen (h.2.1.mpr (equal.symm ▸ present))

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
