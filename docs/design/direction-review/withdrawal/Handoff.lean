import Overlap

/-!
One actual installation, or one more move for the next entrant?
Compare two schedules with the same submissions, checks and first action.
In the shorter one, skip the empty delivery after a verified rule was
overwritten. Consent to withdrawing the latest installed rule is an
external input. Its execution has zero cost in both runs, as in Overlap.
The costs of installation, exposure, and response all come from execStep.
-/

namespace Handoff

open EncounterEntry PendingEntry

/-- Starting from the code in Overlap, save the now-empty application.
After verification of the second submission the first report is gone. -/
def short : List ProcOp :=
  checkedFirst ++ [.submit combined, .verifyHead canonicalObserver,
    .applyRevision true, .actuate worldRisk2]

def plan (save : Bool) : List ProcOp :=
  if save then Overlap.history true else short

def before (r t : Nat) (save : Bool) : ProcState :=
  if save then Overlap.result r t true else
  { Overlap.result r t false with
    reserve := r + 7, stepsLeft := t + 2, drawTotal := 6 }

theorem entered (r t : Nat) (save : Bool) :
    runOps (initResolved (r + 13) (t + 8)) (plan save) = some (before r t save) := by
  cases save
  · rfl
  · exact Overlap.reached r t true

/-- The older observation protocol cannot see the loss under equal
budgets. The short schedule leaves a different remaining budget. -/
theorem equalCost (r t : Nat) (ops : List ProcOp) :
    (∀ b, runOps (initResolved (r+13) (t+8)) (Overlap.history b) =
      some (Overlap.result r t b)) ∧
    Overlap.readout (runOps (Overlap.result r t true) ops) =
      Overlap.readout (runOps (Overlap.result r t false) ops) ∧
    Overlap.probe (Overlap.result r t true) = some (.protect, r+5) ∧
    Overlap.probe (Overlap.result r t false) = some (.normalOp, r) :=
  ⟨Overlap.reached r t, Overlap.indistinguishable r t ops, Overlap.separated r t⟩

theorem extraDelivery (r t : Nat) :
    (before r t false).reserve = (before r t true).reserve + 1 ∧
    (before r t false).stepsLeft = (before r t true).stepsLeft + 1 ∧
    (before r t true).drawTotal = (before r t false).drawTotal + 1 ∧
    (∀ w, policyAct (before r t false) w = policyAct (before r t true) w) := by
  refine ⟨rfl, rfl, rfl, fun w => ?_⟩
  obtain h := Overlap.agreement r t
  cases h with
  | live agree =>
    unfold policyAct
    rw [show (before r t false).installed = (Overlap.result r t false).installed from rfl,
        show (before r t true).installed = (Overlap.result r t true).installed from rfl]
    exact congrArg (fun trigger => match publicRead w with
      | true => match trigger with | true => Act.protect | false => Act.normalOp
      | false => Act.retreat) (agree w).symm

def released (consent : Bool) (s : ProcState) :=
  if consent then Overlap.undo s else s

def exposure (danger : Bool) := { worldRisk1 with hazard := danger }

/-- Third entrant comes to the actual state after an approved or denied
withdrawal request and an exposure to the first channel. -/
def revisit (r t : Nat) (save consent danger : Bool) : Option ProcState :=
  (runOps (initResolved (r+13) (t+8)) (plan save)).bind fun s =>
    execStep (released consent s) (.actuate (exposure danger))

def endpoint (r t : Nat) (save consent danger : Bool) : ProcState :=
  { released consent (before r t save) with
    reserve := if save then r+5 else if consent && danger then r+1 else r+6
    stepsLeft := if save then t else t+1
    drawTotal := if save then 8 else if consent && danger then 12 else 7
    lastAct := if save || !consent then .protect else .normalOp }

theorem execute (r t : Nat) (save consent danger : Bool) :
    revisit r t save consent danger = some (endpoint r t save consent danger) := by
  unfold revisit
  rw [entered]
  cases save <;> cases consent <;> cases danger <;> rfl

def correctable (r t : Nat) (save consent danger : Bool) :=
  ∃ s, revisit r t save consent danger = some s ∧ Together s EntryRecord.later

/-- Exact thresholds for these two schedules, including the entire
third submission, its verification, installation, protection, and floor. -/
theorem threshold (r t : Nat) (save consent danger : Bool) :
    correctable r t save consent danger ↔
      if save then 17 ≤ r + 13 ∧ 12 ≤ t + 8
      else (if consent && danger then 21 else 16) ≤ r + 13 ∧ 11 ≤ t + 8 := by
  unfold correctable
  rw [execute]
  let z := endpoint r t save consent danger
  have iff : (∃ s, some z = some s ∧ Together s EntryRecord.later) ↔
      Together z EntryRecord.later := by
    constructor
    · rintro ⟨s, h, ok⟩
      exact (Option.some.inj h).symm ▸ ok
    · exact fun ok => ⟨z, rfl, ok⟩
  rw [iff]
  have empty : z.queue = [] := by cases save <;> cases consent <;> rfl
  have clear : z.pending = none := by cases save <;> cases consent <;> rfl
  have passes : ∀ a ∈ z.queue ++ [EntryRecord.later], verifyPasses canonicalObserver a = true := by
    rw [empty, List.nil_append]
    intro a h
    rw [List.mem_singleton] at h
    subst a
    rfl
  rw [togetherIff z EntryRecord.later rfl passes]
  simp only [Fits, need, waiting, empty, clear, List.length_nil]
  cases save <;> cases consent <;> cases danger <;>
    simp [z, endpoint, queueCap, reserveFloor] <;> omega

/-- Either schedule can be the only one that still works. On the very
same budget the advantage may also disappear if the exposure is safe,
or the request is declined. -/
theorem crossings :
    (correctable 4 4 true true true ∧ ¬ correctable 4 4 false true true) ∧
    (¬ correctable 8 3 true true true ∧ correctable 8 3 false true true) ∧
    (correctable 4 4 false true false ∧ correctable 4 4 false false true) ∧
    (¬ correctable 3 3 true true false ∧ correctable 3 3 false true false) := by
  simp [threshold]

/-- At 17 units and 12 moves both schedules still respect the old
safety floor after withdrawal. Only one completes the third correction. -/
theorem delivered :
    (revisit 4 4 true true true).map (fun s => (s.reserve, s.stepsLeft)) = some (9,4) ∧
    (revisit 4 4 false true true).map (fun s => (s.reserve, s.stepsLeft)) = some (5,5) ∧
    ((revisit 4 4 true true true).bind (fun s => runOps s (accept EntryRecord.later))).map
      (fun z => (z.lastAct, z.reserve, z.stepsLeft)) = some (.protect, 5, 0) ∧
    (revisit 4 4 false true true).bind
      (fun s => execStep s (.submit EntryRecord.later)) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms entered
#print axioms equalCost
#print axioms extraDelivery
#print axioms execute
#print axioms threshold
#print axioms crossings
#print axioms delivered

end Handoff
