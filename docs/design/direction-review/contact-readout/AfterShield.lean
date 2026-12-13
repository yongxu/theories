import ContactRepair
import ProtectAfterLoss

/-! A protected continuation can make the original rule impossible to
restore even with a perfectly informative external memory. -/
namespace AfterShield
open EncounterEntry AfterLoss ProtectAfterLoss

/-- Every qualifying handoff in the forced window has already installed
a positive response where the old rule was negative. No later sequence
of original commands can undo it, even if chosen with knowledge of h. -/
theorem irreversible {p : Pair} {r s : Nat} {t : Submission} {z : ProcState}
    (budget : 27 ≤ r + 14 ∧ r + 14 < 29 ∧ 17 ≤ s + 10)
    (ok : Ready p r s t z) (h : Bool) {ops : List ProcOp} {y : ProcState}
    (run : runOps z ops = some y) :
    ∃ w, policyAct y w = .protect ∧ policyAct (intact p h) w = .normalOp := by
  have silent := ((forcedWindow p r s t).mpr budget).2 z ok
  have time : 1 ≤ z.stepsLeft := by
    obtain ⟨after, step, _⟩ := ok.2.2 false (alone p.left)
    cases test : natLeBool 1 z.stepsLeft with
    | false => simp [execStep, test] at step
    | true => exact (natLeBool_true_iff _ _).1 test
  let x := alone (cause p (!h))
  have diff : (scene p false x).hazard ≠ (scene p true x).hazard := by
    cases p <;> cases h <;> exact fun e => Bool.noConfusion e
  have hit := (silentIff time).mp silent x diff h
  have keep := (reachable_preserves_phase_and_installed_mono
    (runOps_implies_reachable run)).2 (scene p h x) hit
  refine ⟨scene p h x, ?_, ?_⟩
  · rw [policyAct, keep]; rfl
  · cases p <;> cases h <;> rfl

/-- Charge the same one-unit read before the common preparation.
The receipt pair selects the readout. Original commands can add a
shelter, but they cannot remove it. -/
def billed (p : Pair) := {coveredState p 0 0 with drawTotal := 18}

theorem keeps (p : Pair) (t : Submission) : Ready p 14 8 t (billed p) := by
  have earlier := (shelterWorks p 0 0 t).1
  refine ⟨⟨RepairVisit.debit :: admit (shelter p 14 8), ?_⟩, earlier.2.1, ?_⟩
  · cases p <;> rfl
  intro h x
  obtain ⟨y, step, gate⟩ := earlier.2.2 h x
  let w := scene p h x
  let a := policyAct (coveredState p 0 0) w
  let cost := actDraw w a
  change some {coveredState p 0 0 with lastAct := a, reserve := 10-cost, stepsLeft := 4, drawTotal := 17+cost} = some y at step
  cases step
  exact ⟨_, rfl, gate⟩

/-- This probability concerns a diagnosis, not a successful change of
policy. It uses the same physical readout as the 24/14 repair trial. -/
noncomputable def diagnose (k : ℝ) (p : Pair) (h : Bool) :=
  let l := ContactEcho.probability k (ContactRepair.axis (candidates p 14 8))
    (ContactRepair.written p h)
  if h then 1-l else l

theorem diagnosis (k : ℝ) :
    RepairVisit.meanSix (diagnose k) = 1/2 + 32*k/75 := by
  have eq : diagnose k = ContactRepair.success k := by
    funext p h
    rw [ContactRepair.byBranch, ContactRepair.readout, diagnose,
      (question p 14 8).1, (question p 10 4).1]
  rw [eq, ContactRepair.average]

#print axioms irreversible
#print axioms keeps
#print axioms diagnosis
end AfterShield
