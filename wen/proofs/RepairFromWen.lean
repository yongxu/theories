import WenBridges.ExactSummaryIffFibers
import Dao.Core.LocalRegeneration

/-!
Use the transported Wen law 精摘判 on two seeds of the same local update.
What one word can answer depends on which questions the reader may ask.
-/

namespace WenBridges.RepairFromWen

open Dao.Core.LocalRegeneration Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

abbrev Reading := Nat × (Bool × Bool × Bool × Bool)

def passive (r : Reading) (g : Gap) : Prop := central (run g r.1) = r.2

/-- Add one question: would the whole line recover one tick after deleting site 2? -/
def extended : Option Reading → Gap → Prop
  | some r => passive r
  | none => Repairs

theorem oneWord : ExactSummary passive (fun _ => ()) := by
  apply (daoFromWen _ _ _ passive (fun _ => ())).mpr
  intro g h _ r
  unfold passive
  cases g <;> cases h
  · exact Iff.rfl
  · rw [sameCentral]
  · rw [sameCentral]
  · exact Iff.rfl

theorem withRepairIff {Q : Type u} (q : Gap → Q) :
    ExactSummary extended q ↔ q .six ≠ q .seven := by
  refine (daoFromWen _ _ _ extended q).trans ⟨?_, ?_⟩
  · intro h same
    exact noRepairSeven ((h .six .seven same none).mp repairSix)
  · intro sep g h same question
    cases g <;> cases h
    · exact Iff.rfl
    · exact absurd same sep
    · exact absurd same.symm sep
    · exact Iff.rfl

/-- Read the first site to the right of the window at tick one. -/
theorem oneBit : ExactSummary extended (fun g => run g 1 3) :=
  (withRepairIff _).mpr fun same => Bool.noConfusion (show true = false from same)

open Lean in
run_cmd do
  let env ← getEnv
  for n in [``oneWord, ``withRepairIff, ``oneBit] do
    let deps := Guard.reach env n
    unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers do
      throwError "{n} does not use the exported Wen law"
    if deps.contains ``Dao.Core.Observation.exactSummaryIffFibers then
      throwError "{n} uses the Dao proof"

#print axioms oneWord
#print axioms withRepairIff
#print axioms oneBit

end WenBridges.RepairFromWen
