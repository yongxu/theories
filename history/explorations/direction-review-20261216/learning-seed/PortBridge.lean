import PortCheck
import SeedBacking

/-!
Optional join to the actual archived port, on the toolchain of its receipt.
The source-dependent results are separate from the general backing theorem.
-/
namespace Seed.Port

open Generative Generative.InquirySufficiency
open NativePacketProcess NativePortContinuation FormationClosure AcquiredContact
open RevisingPort WholePortContinuation PortRenewalLawClosure StartingStock

/-- At a witnessed endpoint of the five encounters, 147 reads are possible.
A 148-round tree is impossible even with the complete returned state. -/
theorem limit :
    ∃ a b, Trace revising replenishingExampleStart replenishingExampleHistory a ∧
      a.1.native.held = 2415158 ∧
      (∀ w z, Trace revising a w z → w.length ≤ 147) ∧
      Trace revising a (List.replicate 147 (.inl (.inl .read))) b ∧
      b.1.native.held = 6416 ∧ (∀ e z, ¬ revising.step b e z) ∧
      ∀ {O : Type} (view : Option Revising → O),
        ¬ Can (fun w => view (runRevising a w)) [] 148 ∧
        ¬ Opportunity (fun w => view (runRevising a w)) [] := by
  obtain ⟨a,b,history,held,bound,reads,rest,stop,_⟩ := Recovery.PortCheck.reached_stop
  refine ⟨a,b,history,held,bound,reads,rest,stop,?_⟩
  intro O view
  have cut := closedAfter (n := 147) (runRevising a) view
    (fun p z e => bound p z (runAgent_sound e))
  exact ⟨cut,fun h => cut (h.all _)⟩

/-- At this endpoint, even this weak length obligation fails. A prefix
that still admits two future answers would have to be backed by a trace
at least as long. No constraint on its labels or outputs is used. -/
theorem noLift :
    ∃ a, Trace revising replenishingExampleStart replenishingExampleHistory a ∧
      ∀ {A O : Type} (f : List A → O), Opportunity f [] →
        ¬ (∀ p, Varies f p → ∃ w b, Trace revising a w b ∧ p.length ≤ w.length) := by
  obtain ⟨a,_,history,_,bound,_⟩ := Recovery.PortCheck.reached_stop
  refine ⟨a,history,?_⟩
  intro A O f h
  obtain ⟨p,q,m⟩ := exceeds (n := 147) (real := fun w => ∃ b, Trace revising a w b)
    (h.all _) (fun w ⟨b,e⟩ => bound w b e)
  intro backs
  obtain ⟨w,b,e,large⟩ := backs p q
  exact Nat.not_le_of_lt (m w ⟨b,e⟩) large

end Seed.Port

#print axioms Recovery.PortCheck.reached_stop
#print axioms Seed.Port.limit
#print axioms Seed.Port.noLift
