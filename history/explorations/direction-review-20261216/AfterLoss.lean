import PendingEntry
import LivingLanguageDynamics.CoLexicalization

/-!
The old controller loses the first verified report. The replacement sees the survivor
and retained signals paired with actual increases in drawTotal. A third contact
can present one pattern of signals, but must live through the same controller's
response before submitting a repair. Only the environment supplies the hazard.
Run with bash docs/design/direction-review/check_after_loss.sh.
-/
namespace AfterLoss

open EncounterEntry PendingEntry LivingLanguageDynamics.CoLexicalization

abbrev Signals := Nat → Bool

/-- At the first loss, two of the three monitored signals outside B light up. -/
inductive Pair where | zeroTwo | zeroThree | twoThree

def Pair.left : Pair → Nat
  | .zeroTwo | .zeroThree => 0
  | .twoThree => 2

def Pair.right : Pair → Nat
  | .zeroTwo => 2
  | .zeroThree | .twoThree => 3

/-- Two possible environments. The learner never receives the selector h. -/
def cause (p : Pair) (h : Bool) : Nat := if h then p.right else p.left

def scene (p : Pair) (h : Bool) (x : Signals) : World :=
  ⟨true, x (cause p h) || x 1, x⟩

def alone (i : Nat) : Signals := fun k => k == i
def both (p : Pair) : Signals := fun k => k == p.left || k == p.right
def incident (p : Pair) : World := ⟨true, true, both p⟩

def first (p : Pair) (h : Bool) : Submission :=
  ⟨1, fun w => w.channels (cause p h), worldSafeBase, scene p h (alone (cause p h))⟩

/-- Exchange the same two operations as in PendingEntry.schedule false. -/
def overwrite (p : Pair) (h : Bool) : List ProcOp :=
  [.submit (first p h), .verifyHead canonicalObserver, .submit entrant2Sub,
   .verifyHead canonicalObserver, .applyRevision true, .applyRevision true,
   .actuate worldRisk2]

def erased (r s : Nat) : ProcState :=
  { initResolved (r + 7) (s + 3) with
    installed := [install entrant2Sub], drawTotal := 7, lastAct := .protect }

def quiet (r s : Nat) : ProcState :=
  { erased r s with
    reserve := r + 6, stepsLeft := s + 2, drawTotal := 8, lastAct := .normalOp }

def lost (r s : Nat) : ProcState :=
  { quiet r s with reserve := r, stepsLeft := s + 1, drawTotal := 14 }

/-- The original order and both possible first submissions cost exactly
    the same. The safe visit and the loss are then real ordinary actions. -/
theorem history (p : Pair) (r s : Nat) (h : Bool) :
    overwrite .zeroTwo false = schedule false ∧ verifyPasses canonicalObserver (first p h) = true ∧
    runOps (initResolved (r + 14) (s + 10)) (overwrite p h) = some (erased r s) ∧
    execStep (erased r s) (.actuate worldSafeBase) = some (quiet r s) ∧
    execStep (quiet r s) (.actuate (incident p)) = some (lost r s) := by
  have e : alone 0 = worldRisk1.channels := by funext k; cases k <;> rfl
  have one : first .zeroTwo false = entrant1Sub := by
    change (⟨1, fun w => w.channels 0, worldSafeBase, ⟨true, true, alone 0⟩⟩ : Submission) = _
    rw [e]
    rfl
  refine ⟨?_, ?_⟩
  · unfold overwrite
    rw [one]
    rfl
  · cases p <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Retain the signals and observed bill only. The offered sensors are
    positive single-channel explanations of losses on ordinary visits. -/
structure Receipt where
  signals : Signals
  charge : Nat

def receipt (before after : ProcState) (x : Signals) : Receipt :=
  ⟨x, after.drawTotal - before.drawTotal⟩

def record (p : Pair) (r s : Nat) : List Receipt :=
  [receipt (erased r s) (quiet r s) worldSafeBase.channels,
   receipt (quiet r s) (lost r s) (incident p).channels]

def fits (menu : List Nat) (rs : List Receipt) : List Nat :=
  menu.filter fun k => rs.all fun row => row.signals k == (row.charge == 6)

def candidates (p : Pair) (r s : Nat) := fits (List.range 4) (record p r s)

/-- Isolate a surviving reading only if there is a rival to it. -/
def ask : List Nat → Option Signals
  | i :: _ :: _ => some (alone i)
  | _ => none

theorem question (p : Pair) (r s : Nat) :
    candidates p r s = [p.left, p.right] ∧ ask (candidates p r s) = some (alone p.left) ∧
    ask (fits (List.range 4) (record p r s ++ [⟨alone p.left, 1⟩])) = none := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

def charge (p : Pair) (h : Bool) (x : Signals) : Nat :=
  actDraw (scene p h x) (policyAct (lost 0 0) (scene p h x))

def visited (p : Pair) (r s : Nat) (h : Bool) (x : Signals) : ProcState :=
  { lost r s with
    reserve := r - charge p h x, stepsLeft := s, drawTotal := 14 + charge p h x
    lastAct := policyAct (lost r s) (scene p h x) }

theorem trial (p : Pair) (r s : Nat) (h : Bool) (x : Signals) :
    execStep (lost r s) (.actuate (scene p h x)) = some (visited p r s h x) := rfl

def identifies (p : Pair) (x : Signals) := charge p false x ≠ charge p true x

/-- A different bill is possible exactly when the survivor does not
    protect, and the two surviving explanations make different predictions. -/
theorem distinguishes (p : Pair) (x : Signals) :
    identifies p x ↔ x 1 = false ∧ x p.left ≠ x p.right := by
  unfold identifies charge
  simp only [policyAct, scene, publicRead, lost, quiet, erased, matchesInstalled,
    install, entrant2Sub, worldRisk2, cause, Bool.false_eq_true, if_false, if_true]
  cases x p.left <;> cases x 1 <;> cases x p.right <;> simp [actDraw, boolEq]

theorem price (p : Pair) (r s : Nat) (h : Bool) (x : Signals) (t : Submission) :
    openGate (visited p r s h x) t = true ↔ 9 + charge p h x ≤ r ∧ 4 ≤ s := by
  constructor
  · intro gate
    obtain ⟨_, fuel, time⟩ := openGate_components gate
    change 9 ≤ r - charge p h x at fuel
    exact ⟨by omega, time⟩
  · rintro ⟨fuel, time⟩
    change (natLeBool 9 (r - charge p h x) && natLeBool 4 s) = true
    rw [(natLeBool_true_iff _ _).2 (by omega : 9 ≤ r - charge p h x),
        (natLeBool_true_iff _ _).2 time]
    rfl

/-- All distinguishing single tests incur the large draw in one of the
    worlds. A different choice of channel cannot improve this guarantee. -/
theorem deadline (p : Pair) (r s : Nat) (x : Signals) (separates : identifies p x) (t : Submission) :
    (∀ h, openGate (visited p r s h x) t = true) ↔
      29 ≤ r + 14 ∧ 14 ≤ s + 10 := by
  have costs (h : Bool) : charge p h x = 1 ∨ charge p h x = 6 := by
    unfold charge actDraw
    cases policyAct (lost 0 0) (scene p h x) <;> cases (scene p h x).hazard <;> decide
  constructor
  · intro openBoth
    have a := (price p r s false x t).mp (openBoth false)
    have b := (price p r s true x t).mp (openBoth true)
    unfold identifies at separates
    have left := costs false
    have right := costs true
    omega
  · intro budget h
    apply (price p r s h x t).mpr
    have := costs h
    omega

/-- Store both examples for resubmission. Their hazard fields are checked
    only by the old verifier. The split reads no hazard field. -/
def label (st : ProcState) := matchesInstalled st.installed

def refined (p : Pair) (st : ProcState) (i : Nat) :=
  splitByTok (label st) (fun w => w.channels i) worldSafeBase (incident p)

def combine (p : Pair) (st : ProcState) (i : Nat) : Submission :=
  ⟨3, fun w => decide (refined p st i w ≠ refined p st i worldSafeBase),
   worldSafeBase, (incident p)⟩

theorem passes (p : Pair) (st : ProcState) (i : Nat)
    (collision : label st worldSafeBase = label st (incident p))
    (change : worldSafeBase.channels i ≠ (incident p).channels i) :
    AnchorStep (label st) (refined p st i) ∧
    verifyPasses canonicalObserver (combine p st i) = true := by
  obtain ⟨keep, split⟩ := forced_splitBy_eliminates_collision_and_preserves_anchor
    (label st) (fun w => w.channels i) collision change
  have diff : refined p st i (incident p) ≠ refined p st i worldSafeBase := Ne.symm split
  refine ⟨keep, ?_⟩
  have safe : (combine p st i).query worldSafeBase = false := decide_eq_false (fun h => h rfl)
  have risk : (combine p st i).query (incident p) = true := decide_eq_true diff
  change (match boolEq ((combine p st i).query worldSafeBase) ((combine p st i).query (incident p)) with
    | true => false | false => true) = true
  rw [safe, risk]
  rfl

def propose (p : Pair) (st : ProcState) (rs : List Receipt) : Option Submission :=
  match fits (List.range 4) rs with
  | [i] => some (combine p st i)
  | _ => none

/-- All observations that influence the repair come from this execution.
    A test input is chosen before the environment resolves its hazard. -/
def replay (p : Pair) (r s : Nat) (h : Bool) : Option (ProcState × Submission) := do
  let a ← runOps (initResolved (r + 14) (s + 10)) (overwrite p h)
  let b ← execStep a (.actuate worldSafeBase)
  let c ← execStep b (.actuate (incident p))
  let rs := [receipt a b worldSafeBase.channels, receipt b c (incident p).channels]
  let x ← ask (fits (List.range 4) rs)
  let d ← execStep c (.actuate (scene p h x))
  let t ← propose p d (rs ++ [receipt c d x])
  return (d, t)

abbrev lastVisit (p : Pair) (r s : Nat) (h : Bool) := visited p r s h (alone p.left)

theorem learned (p : Pair) (r s : Nat) (h : Bool) :
    propose p (lost r s) (record p r s) = none ∧
    replay p r s h = some (lastVisit p r s h, combine p (lastVisit p r s h) (cause p h)) ∧
    verifyPasses canonicalObserver (combine p (lastVisit p r s h) (cause p h)) = true := by
  refine ⟨?_, ?_, (passes p _ _ ?_ ?_).2⟩
  · cases p <;> rfl
  · cases p <;> cases h <;> rfl
  · cases p <;> rfl
  · cases p <;> cases h <;> exact fun e => Bool.noConfusion e

/-- Before the trial even the whole surviving state and both receipts
    are identical. The old policies differ on the lower signal alone. -/
def originalRule (p : Pair) (h : Bool) (w : World) : Bool :=
  matchesInstalled [install entrant2Sub, install (first p h)] w

theorem blind (p : Pair) (r s : Nat) :
    ¬ ∃ read : ProcState → List Receipt → World → Bool,
      ∀ h w, read (lost r s) (record p r s) w = originalRule p h w := by
  rintro ⟨read, ok⟩
  have eq := (ok false (scene p false (alone p.left))).symm.trans (ok true (scene p false (alone p.left)))
  cases p <;> exact Bool.noConfusion eq

theorem policy (p : Pair) (r s : Nat) (h : Bool) (w : World) :
    (combine p (lastVisit p r s h) (cause p h)).query w = originalRule p h w := by
  simp only [combine, refined, splitByTok, label, lastVisit, visited, lost, quiet, erased,
    originalRule, first, install, entrant2Sub, worldSafeBase, worldRisk2, scene, alone,
    matchesInstalled, beq_self_eq_true]
  rcases Bool.eq_false_or_eq_true (w.channels 1) with b | b <;>
    rcases Bool.eq_false_or_eq_true (w.channels (cause p h)) with a | a <;>
    simp [boolEq, b, a]

def restore (p : Pair) (r s : Nat) (h : Bool) : Option ProcState := do
  let (st, t) ← replay p r s h
  runOps st [.submit t, .verifyHead canonicalObserver, .applyRevision true]

def restored (p : Pair) (r s : Nat) (h : Bool) : ProcState :=
  let st := lastVisit p (r + 15) (s + 4) h
  { st with
    installed := install (combine p st (cause p h)) :: st.installed
    reserve := st.reserve - 3, stepsLeft := s + 1, drawTotal := st.drawTotal + 3 }

theorem installed (p : Pair) (r s : Nat) (h : Bool) :
    restore p (r + 15) (s + 4) h = some (restored p r s h) := by
  unfold restore
  rw [(learned p _ _ h).2.1]
  cases p <;> cases h <;> rfl

/-- The original action on every world is recovered by the installed
    policy, with the old rule still present. No claim about authorship. -/
def intact (p : Pair) (h : Bool) : ProcState :=
  { initResolved 0 0 with installed := [install entrant2Sub, install (first p h)] }

theorem transfer (p : Pair) (r s : Nat) (h : Bool) (w : World) :
    policyAct (restored p r s h) w = policyAct (intact p h) w := by
  let st := lastVisit p (r + 15) (s + 4) h
  have risk : (combine p st (cause p h)).query (incident p) = true := by cases p <;> cases h <;> rfl
  have hit : matchesInstalled (restored p r s h).installed w = originalRule p h w := by
    change matchesInstalled [⟨(combine p st (cause p h)).query, (combine p st (cause p h)).query (incident p)⟩,
      install entrant2Sub] w = _
    rw [matchesInstalled]
    dsimp only
    rw [risk, policy]
    unfold originalRule
    simp only [matchesInstalled]
    cases boolEq ((install entrant2Sub).query w) (install entrant2Sub).triggerVal <;>
      cases boolEq ((install (first p h)).query w) (install (first p h)).triggerVal <;> rfl
  unfold policyAct
  rw [hit]
  rfl

open Dao.Core.Observation

def enough (p : Pair) (x : Signals) : Prop :=
  ExactSummary (fun (w : World) (h : Bool) => originalRule p h w = true) (fun h => charge p h x)

theorem billIff (p : Pair) (x : Signals) : enough p x ↔ identifies p x := by
  unfold enough
  refine (exactSummaryIffFibers _ _).trans ?_
  constructor
  · intro same eq
    have clash := same false true eq (scene p false (alone p.left))
    cases p <;> exact Bool.noConfusion (clash.mp rfl)
  · intro separates a b eq
    cases a <;> cases b
    · intro w; exact Iff.rfl
    · exact absurd eq separates
    · exact absurd eq.symm separates
    · intro w; exact Iff.rfl

private theorem selected (p : Pair) : enough p (alone p.left) := by
  apply (billIff _ _).mpr
  apply (distinguishes _ _).mpr
  cases p <;> exact ⟨rfl, fun e => Bool.noConfusion e⟩

/-- A single paid test must both identify the old responses and leave
    room for a fresh submission. The constructed question attains the bound. -/
theorem sharp (p : Pair) (r s : Nat) (t : Submission) :
    (∃ x, enough p x ∧ ∀ h, openGate (visited p r s h x) t = true) ↔
      29 ≤ r + 14 ∧ 14 ≤ s + 10 := by
  constructor
  · rintro ⟨x, read, room⟩
    exact (deadline p r s x ((billIff p x).mp read) t).mp room
  · intro budget
    have sep := (billIff p _).mp (selected p)
    exact ⟨alone p.left, selected p, (deadline p r s _ sep t).mpr budget⟩

/-- In the costly branch the very evidence that reveals the need
    for the first rule can use up the chance to submit a repair. -/
theorem late (p : Pair) :
    restore p 10 4 false = none ∧
    (restore p 10 4 true).map (fun st => (st.reserve, st.stepsLeft)) = some (6, 1) ∧
    (∀ h, openGate (lost 10 4) (first p h) = true) ∧
    (∀ h, replay p 10 4 h = some (lastVisit p 10 4 h, combine p (lastVisit p 10 4 h) (cause p h))) := by
  refine ⟨?_, ?_, fun _ => rfl, fun h => (learned p _ _ h).2.1⟩ <;> cases p <;> rfl

def newRisk (p : Pair) (h : Bool) := scene p h fun k => k == cause p h || k == 4

/-- Same budget as late. If a witness outside the controller retained the
    original submission with both examples, it can be used without a trial. -/
theorem retained (p : Pair) (h : Bool) :
    (runOps (lost 10 4) [.submit (first p h), .verifyHead canonicalObserver,
       .applyRevision true, .actuate (newRisk p h)]).map
       (fun z => (z.lastAct, z.reserve, z.stepsLeft)) = some (.protect, 6, 1) := by
  cases p <;> cases h <;> rfl

/-- Keep all operations, the samples and the verifier fixed.
    Change only whether the new distinction reaches the acting policy. -/
def follow (p : Pair) (h deliver : Bool) : Option (Act × Nat × Nat) := do
  let (st, t) ← replay p 15 4 h
  let z ← runOps st [.submit t, .verifyHead canonicalObserver, .applyRevision deliver,
    .actuate (newRisk p h)]
  return (z.lastAct, z.reserve, z.stepsLeft)

theorem consequence (p : Pair) :
    follow p false true = some (.protect, 5, 0) ∧
    follow p false false = some (.normalOp, 0, 0) ∧
    follow p true true = some (.protect, 10, 0) ∧
    follow p true false = some (.normalOp, 5, 0) :=
  by cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩


/-- One fixed test cannot separate every pair of possible causes.
    The adaptive test uses the signals of the costly visit. -/
theorem adaptive (r s : Nat) :
    (∀ p, ∃ x, ask (candidates p r s) = some x ∧ enough p x) ∧
    ¬ ∃ x, ∀ p, enough p x := by
  refine ⟨fun p => ⟨_, (question p r s).2.1, selected p⟩, ?_⟩
  rintro ⟨x, all⟩
  have diff (p : Pair) :=
    ((distinguishes p x).mp ((billIff p x).mp (all p))).2
  have a : x 0 ≠ x 2 := diff .zeroTwo
  have b : x 0 ≠ x 3 := diff .zeroThree
  have c : x 2 ≠ x 3 := diff .twoThree
  cases e : x 0 <;> cases f : x 2 <;> cases g : x 3 <;> simp_all

/-- Exact budget for this whole repair procedure. Success requires
    installation with the old action on every world. -/
theorem restoreIff (p : Pair) (r s : Nat) :
    (∀ h, ∃ z, restore p r s h = some z ∧
      ∀ w, policyAct z w = policyAct (intact p h) w) ↔
      29 ≤ r + 14 ∧ 14 ≤ s + 10 := by
  constructor
  · intro ok
    obtain ⟨z, run, _⟩ := ok false
    let st := lastVisit p r s false
    let t := combine p st (cause p false)
    have gate : openGate st t = true := by
      unfold restore at run
      rw [(learned p r s false).2.1] at run
      change runOps st [.submit t, .verifyHead canonicalObserver, .applyRevision true] = some z at run
      cases g : openGate st t
      · simp only [runOps, execStep, g] at run
        contradiction
      · rfl
    have cost : charge p false (alone p.left) = 6 := by cases p <;> rfl
    have budget := (price p r s false (alone p.left) t).mp gate
    omega
  · rintro ⟨fuel, time⟩
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le (show 15 ≤ r by omega)
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ s by omega)
    rw [Nat.add_comm 15, Nat.add_comm 4]
    exact fun h => ⟨_, installed p r' s' h, transfer p r' s' h⟩

/-- A hazard which depends on the previously inactive channel 4 would
    escape both the recovered and the original policy. -/
def unexpected : World := ⟨true, true, alone 4⟩

theorem limit (p : Pair) (h : Bool) :
    policyAct (intact p h) unexpected = .normalOp ∧
    (execStep (restored p 0 0 h) (.actuate unexpected)).map ProcState.lastAct =
      some .normalOp := by
  cases p <;> cases h <;> exact ⟨rfl, rfl⟩

#print axioms history
#print axioms question
#print axioms trial
#print axioms distinguishes
#print axioms price
#print axioms deadline
#print axioms passes
#print axioms learned
#print axioms blind
#print axioms policy
#print axioms installed
#print axioms transfer
#print axioms billIff
#print axioms sharp
#print axioms late
#print axioms retained
#print axioms consequence
#print axioms adaptive
#print axioms restoreIff
#print axioms limit

end AfterLoss
