import ProofAudit
import LiveCalls
import LocalDecision
import Models

open Composite Composite.Two ContinuationChoice ContinuationChoice.Calls
open JointDecision
open scoped Classical

/-- Run the implication with the actual pair of reflections. Even a team
with an arbitrary rule for each graph cannot use just the scan for all of them. -/
example {I D : Type} [Nonempty D] (g : D → Team I → Prop)
    (off : ∀ d, ¬ g d (fun _ => False)) (on : ∀ d, g d (fun _ => True)) :
    ¬ ∀ test, ∃ vote, Exact (fun _ => infinitePair.reading) (fun _ => g)
      (fun s => usable (action (Equiv.Perm ℤ)) Eq s test) vote := by
  intro policies
  have fit := (commonReport _ _ g off on).mp policies
  obtain ⟨_,_,_,_,_,_,_,_,_,sep,_⟩ := intervention witness 0
  exact sep.2.1 (fit _ sep.1)

/-- A pure loss of positive evidence cannot by itself trigger an exact
monotone alarm under an unchanged increasing gate. -/
example {I D H X T : Type} [Nonempty D] (see : I → H → X) (M : I → X → T → Prop)
    (g : D → Team I → Prop) (mono : ∀ d, Increasing (g d))
    (issue : H → Prop) (old new : H) (safe : ¬ issue old) (act : issue new)
    (loss : ∀ i t, M i (see i new) t → M i (see i old) t) :
    ¬ ∃ vote, (∀ i, keeps (M i) (vote i)) ∧ Exact see (fun _ => g) issue vote := by
  rintro ⟨vote,rise,ok⟩
  obtain ⟨d⟩ := ‹Nonempty D›
  exact safe ((ok old d).mp (mono d (fun i v => rise i _ _ (loss i) v) ((ok new d).mpr act)))

run_cmd Audit.auditModules [`ChoiceAndUse, `SharedUse, `LiveCalls, `LocalDecision]
