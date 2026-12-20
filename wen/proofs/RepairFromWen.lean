import WenBridges.ExactSummaryIffFibers
import Dao.Core.Communication.LocalRegeneration

/-!
Use the transported Wen law 精摘判 on two seeds of the same local update.
What one word can answer depends on which questions the reader may ask.
-/

namespace WenBridges.RepairFromWen

open Dao.Core.Communication.LocalRegeneration Dao.Core.Kernel.Observation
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

/-- A proposed deletion at tick one can still be withheld. Require the
original field at tick two and permission exactly when the cut is harmless. -/
def Permitted (g : Gap) (allow : Bool) :=
  Same (after g (if allow then [2] else []) 2) (run g 2) ∧ (allow = true ↔ Repairs g)

/-- For these two seeds the word is sufficient for exactly this decision.
If unnecessary refusals are allowed, always declining already works. -/
theorem permissionIff {Q : Type u} [DecidableEq Q] (q : Gap → Q) :
    Response.Shared (fun _ => True) q Permitted ↔ ExactSummary extended q := by
  let need (g : Gap) := run g 1 3
  have forced (g : Gap) (_ : True) (b : Bool) (h : Permitted g b) : b = need g := by
    have iff : b = true ↔ need g = true := h.2.trans (repairIffSupport g)
    revert iff
    cases b <;> cases need g <;> intro iff
    · rfl
    · exact iff.mpr rfl
    · exact (iff.mp rfl).symm
    · rfl
  have enough (g : Gap) (_ : True) : Permitted g (need g) := by
    refine ⟨?_,(repairIffSupport g).symm⟩
    cases e : need g
    · exact sameAfterNoCut g
    · exact (repairIffSupport g).mpr e
  refine (Response.sharedIffDecode _ _ _ need id id forced enough).trans
    (Iff.trans ?_ (withRepairIff q).symm)
  constructor
  · rintro ⟨d,hd⟩ eq
    exact Bool.noConfusion (show true = false from
      (hd .six trivial).symm.trans ((congrArg d eq).trans (hd .seven trivial)))
  · intro sep
    refine ⟨fun z => decide (z = q .six), ?_⟩
    intro g _
    cases g
    · exact decide_eq_true rfl
    · exact decide_eq_false (fun e => sep e.symm)

open Lean in
run_cmd do
  let env ← getEnv
  for n in [``oneWord, ``withRepairIff, ``oneBit, ``permissionIff] do
    let deps := Guard.reach env n
    unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers do
      throwError "{n} does not use the exported Wen law"
    if n == ``permissionIff && !deps.contains ``Dao.Core.Kernel.Observation.Response.sharedIffDecode then
      throwError "{n} does not use the common response theorem"
    if deps.contains ``Dao.Core.Kernel.Observation.exactSummaryIffFibers then
      throwError "{n} uses the Dao proof"

#print axioms oneWord
#print axioms withRepairIff
#print axioms oneBit
#print axioms permissionIff

end WenBridges.RepairFromWen
