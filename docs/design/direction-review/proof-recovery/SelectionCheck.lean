import AcquiredActivityScope

/-!
A check against the original, unchanged event relations. The producer in
criterion.py dispatches on selected. Here we deliberately admit raw events
without that dispatcher. Claims about the original seven runs are unchanged.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Recovery
section
open Generative.AcquiredPurposeCriterion.Native

/-- The same clamped selection admits both old words. The original dispatch
chooses the bulk word. Using the local word instead reaches actual repair. -/
theorem bypass :
    (selected clamped).selected = 1 ∧
    Generative.Trace (process clamped) initial clampedWord (run clamped initial clampedWord) ∧
    enabled (run clamped initial clampedWord) clamped (.plant .repair) = false ∧
    Generative.Trace (process clamped) initial faithfulWord (run clamped initial faithfulWord) ∧
    (run clamped initial faithfulWord).finished = true ∧
    (run clamped initial faithfulWord).plant.intact = true := by
  have old := clamped_criterion_retains_completed_count_but_loses_repair
  exact ⟨matched_consumer_keeps_acquired_checkpoint.2.2.1, old.1, old.2.2.2,
    admitted_is_actual_trace _ _ _ (by decide), by decide⟩

def bulkPrefix : List Event :=
  decisionWord ++ [.select, .plant .bulkCopyA, .judgeAfter]

def waitingWord : List Event :=
  bulkPrefix ++ [.plant .damage, .plant .repair]

/-- With the original criterion the bulk action is admitted. The first
rejection is finish. Without finish there is still enough for repair. -/
theorem reverse_rejected :
    let s := run faithful initial bulkPrefix
    Generative.Trace (process faithful) initial bulkPrefix s ∧
    s.selected = 2 ∧ s.closed = false ∧ s.plant.fuel = 1 ∧
    enabled s faithful .finish = false ∧
    admitted faithful initial clampedWord = false ∧
    Generative.Trace (process faithful) initial waitingWord (run faithful initial waitingWord) ∧
    (run faithful initial waitingWord).plant.intact = true := by
  exact ⟨admitted_is_actual_trace _ _ _ (by decide), by decide, by decide,
    by decide, by decide, by decide, admitted_is_actual_trace _ _ _ (by decide), by decide⟩

/-- Even holding the clamped choice, method and damage fixed, leaving out
finish preserves repair in this trajectory. -/
theorem wait_before_finishing :
    let s := run clamped initial bulkPrefix
    Generative.Trace (process clamped) initial bulkPrefix s ∧
    s.selected = 1 ∧ enabled s clamped .finish = true ∧ s.plant.fuel = 1 ∧
    Generative.Trace (process clamped) initial waitingWord (run clamped initial waitingWord) ∧
    (run clamped initial waitingWord).plant.intact = true ∧
    (run clamped initial waitingWord).finished = false := by
  exact ⟨admitted_is_actual_trace _ _ _ (by decide), by decide, by decide,
    by decide, admitted_is_actual_trace _ _ _ (by decide), by decide⟩

end
section
open Generative.AcquiredActivityScope

/-- One requested event list, one act, and the same remaining common fuel.
Reading the saved snapshot after A dissolves directs the act away from B.
This concerns the next operation only. -/
theorem after_dissolution :
    let stale : Config := {clamp := true}
    let behind := run stale initial dissolvedWord
    Generative.Trace (process {}) initial dissolvedWord dissolved ∧
    Generative.Trace (process stale) initial dissolvedWord behind ∧
    dissolved.core.plant.fuel = behind.core.plant.fuel ∧ dissolved.core.plant.fuel = 260 ∧
    dissolved.a = 4 ∧ behind.a = 4 ∧
    dissolved.selected = 4 ∧ behind.selected = 1 ∧
    dissolved.b = 3 ∧ behind.b = 2 ∧
    dissolved.core.plant.intact = false ∧ behind.core.plant.intact = true ∧
    actualPending dissolved = [] ∧ actualPending behind = [2] ∧
    acquiredPending behind stale = [1, 2] := by
  exact ⟨actual_empty_scope_has_different_products.2.1,
    admitted_is_actual_trace _ _ _ (by decide), by decide⟩

end
end Recovery

#print axioms Recovery.bypass
#print axioms Recovery.reverse_rejected
#print axioms Recovery.wait_before_finishing
#print axioms Recovery.after_dissolution
