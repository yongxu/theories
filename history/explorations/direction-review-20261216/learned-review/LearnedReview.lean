import Diagnosis

/-!
Can the distinction found in a paid inquiry select the *next* experiment?
The first processor learns and installs a joint cause. A second processor
has recovered the older rules but has not installed this new one. Compare
using the learned row to choose a visit with revealing it only afterwards.
Both histories start from the same visible incident and have the same cost.
-/
namespace LearnedReview

open EncounterEntry JointTrigger PendingEntry

def incidentRow : Row := [4,5,6]

/-- a and live belong to the environment, never to the learner's input.
    Both possibilities still damage the full incident. After change the
    original pair alone no longer suffices. -/
def law (a live : Bool) (xs : Row) : Bool :=
  signals xs 0 || signals xs 1 ||
    (signals xs 6 && ((live && signals xs (if a then 4 else 5)) ||
      (signals xs 4 && signals xs 5)))

theorem increasing (a live : Bool) : Increasing (law a live) := by
  intro xs ys sub
  simp only [law, signals, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro ((i|i)|⟨six, ⟨t,i⟩|⟨p,q⟩⟩)
  · exact .inl (.inl (sub i))
  · exact .inl (.inr (sub i))
  · exact .inr ⟨sub six, .inl ⟨t,sub i⟩⟩
  · exact .inr ⟨sub six, .inr ⟨sub p,sub q⟩⟩

/-- Used in statements of what the program recovered, not to choose its test. -/
def target (a : Bool) : Row := if a then [4,6] else [5,6]

def teach (f : Outcome) : Option (Row × ProcState) := do
  let (c,s) ← review f incidentRow
  let z ← runOps s (ProtectAfterLoss.admit (report c (event f incidentRow)))
  return (c,z)

def trained (a : Bool) := ((teach (law a true)).getD ([],start)).2

theorem learned (a : Bool) :
    teach (law a true) = some (target a, trained a) ∧
    (trained a).reserve = 6 ∧ (trained a).stepsLeft = 1 ∧
    (trained a).installed =
      install (report (target a) (event (law a true) incidentRow)) :: start.installed ∧
    law a true (target a) = true ∧ law a false (target a) = false := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The old processor is unable to see this change. Use the original
    preservation theorem on its actual installed list. -/
theorem silent (a : Bool) : Diagnosis.Same (trained a) (law a true) (law a false) := by
  apply Diagnosis.hidden
  intro xs diff k
  have hit : target a ⊆ xs := by
    have h : 6 ∈ xs := by
      by_cases mem : 6 ∈ xs
      · exact mem
      · simp [law,signals,mem] at diff
    have j : (if a then 4 else 5) ∈ xs := by
      by_cases mem : (if a then 4 else 5) ∈ xs
      · exact mem
      · simp [law,signals,mem] at diff
    intro i hi
    cases a <;> simp [target] at hi j <;> rcases hi with rfl|rfl <;> assumption
  unfold AfterLoss.label
  rw [(learned a).2.2.2.1]
  apply matchesInstalled_cons_hit
  change (report (target a) (event (law a true) incidentRow)).query (event k xs) = _
  rw [(fires _ _ _ _).mpr hit]
  cases a <;> rfl

/-- The later reader starts with the original two restored protections.
    It pays its own original purchase, loss and repair from the beginning. -/
def arrive (r s : Nat) := AfterLoss.restore .zeroTwo (r + 15) (s + 4) false

theorem arrival (r s : Nat) :
    (arrive r s).map (fun z => (z.reserve,z.stepsLeft)) = some (r + 6,s + 1) := by
  unfold arrive
  rw [AfterLoss.installed]
  change some (r + 15 - 6 - 3,s + 1) = _
  rfl

/-- Preserve the sampled world for the original verifier. The choice to
    submit uses the bill, never the hazard field of the retained world. -/
structure Receipt where
  row : Row
  contact : World
  hit : Bool

def visit (now : Outcome) (s : ProcState) (xs : Row) : Option (Receipt × ProcState) := do
  let w := event now xs
  let z ← execStep s (.actuate w)
  match z.lastAct with
  | .normalOp => return (⟨xs,w,z.drawTotal - s.drawTotal == 6⟩, z)
  | _ => none

theorem sameSample (now : Outcome) (s : ProcState) (xs : Row) :
    (visit now s xs).map (fun p => (p.1.hit,p.2)) = sample now s xs := by
  dsimp only [visit, sample]
  cases e : execStep s (.actuate (event now xs)) with
  | none => rfl
  | some z => cases h : z.lastAct <;> simp [h]

def ask (choose : Row → Row) (earlier now : Outcome) (r s : Nat) := do
  let (c,_) ← teach earlier
  let w ← arrive r s
  let (v,z) ← visit now w (choose c)
  return (c,v,z)

theorem firstAnswer (a live : Bool) (r s : Nat) :
    (ask id (law a true) (law a live) r s).map
      (fun (c,v,z) => (c,v.hit,z.reserve,z.stepsLeft)) =
        some (target a,live, (if live then r else r + 5),s) := by
  unfold ask arrive
  rw [(learned a).1, AfterLoss.installed]
  cases a <;> cases live <;> rfl

/-- Any single fixed input fails for one of the two histories.
    The entire resolved visit coincides, before any decoding. -/
theorem collision (xs : Row) :
    ∃ a, event (law a true) xs = event (law a false) xs := by
  by_cases both : signals xs 4 = true ∧ signals xs 5 = true
  · exact ⟨true, by simp [event,law,both.1,both.2]⟩
  by_cases four : signals xs 4 = true
  · have five : signals xs 5 ≠ true := fun h => both ⟨four,h⟩
    exact ⟨false, by simp [event,law,five]⟩
  · exact ⟨true, by simp [event,law,four]⟩

theorem tooLate (xs : Row) (r s : Nat) :
    ∃ a, ask (fun _ => xs) (law a true) (law a true) r s =
      ask (fun _ => xs) (law a true) (law a false) r s := by
  obtain ⟨a,h⟩ := collision xs
  exact ⟨a, by simp only [ask, visit, h]⟩

/-- The old verifier sees the stored sample, with no second lookup. -/
def submitFresh (v : Receipt) (s : ProcState) := do
  let z ← runOps s (ProtectAfterLoss.admit (report v.row v.contact))
  return (v.row,z)

/-- On a miss, revisit the original incident. If it no longer hurts either,
    suspend this handoff. Only a paid positive observation can be submitted. -/
def respond (now : Outcome) (v : Receipt) (w : ProcState) := do
  if v.hit then submitFresh v w
  else
    let (again,z) ← visit now w incidentRow
    if again.hit then submitFresh again z else none

def revise (earlier now : Outcome) (r s : Nat) := do
  let (_,v,w) ← ask id earlier now r s
  respond now v w

/-- Use the actual installed query on a new visit. -/
def next (earlier now : Outcome) (r s : Nat) (xs : Row) := do
  let (q,z) ← revise earlier now r s
  let w ← execStep z (.actuate (event now xs))
  return (q,w)

def selected (a live : Bool) := if live then target a else incidentRow

def snapshot (t : Submission) (p : Row × ProcState) :=
  (p.1, p.2.lastAct, p.2.reserve, p.2.stepsLeft, openGate p.2 t)

/-- In the range where both schedules can reach the next visit, give the
    entire budget left for a further submission. The later processor
    opens with r+16 units and s+6 steps after its own paid restoration. -/
theorem oldVisit (a live : Bool) (r s : Nat) (t : Submission) :
    (next (law a true) (law a live) (r+10) (s+5) (target a)).map (snapshot t) =
      some (selected a live, if live then Act.protect else Act.normalOp,
        if live then r+6 else r+5, if live then s+1 else s,
        natLeBool 9 (if live then r+6 else r+5) &&
          natLeBool 4 (if live then s+1 else s)) := by
  unfold next revise ask arrive
  rw [(learned a).1, AfterLoss.installed]
  cases a <;> cases live <;> rfl

theorem fullVisit (a live : Bool) (r s : Nat) :
    (next (law a true) (law a live) (r+10) (s+5) incidentRow).map
      (fun p => p.2.lastAct) = some .protect := by
  unfold next revise ask arrive
  rw [(learned a).1, AfterLoss.installed]
  cases a <;> cases live <;> rfl

def accepts (a live : Bool) (r s : Nat) (t : Submission) :=
  ((next (law a true) (law a live) (r+10) (s+5) (target a)).map (snapshot t) |>.map
    (fun p => p.2.2.2.2)) = some true

theorem room (a live : Bool) (r s : Nat) (t : Submission) :
    accepts a live r s t ↔
      (if live then 19 else 20) ≤ r + 16 ∧ (if live then 9 else 10) ≤ s + 6 := by
  have le (i j : Nat) : natLeBool i j = true ↔ i ≤ j :=
    ⟨(natLeBool_true_iff i j).1, (natLeBool_true_iff i j).2⟩
  unfold accepts
  rw [oldVisit]
  cases live <;> simp only [Option.map, Option.some.injEq, Bool.and_eq_true,
    le, Bool.false_eq_true, if_false, if_true] <;> omega

theorem bothFutures (a : Bool) (r s : Nat) (t : Submission) :
    (∀ live, accepts a live r s t) ↔ 20 ≤ r + 16 ∧ 10 ≤ s + 6 := by
  constructor
  · exact fun h => (room a false r s t).mp (h false)
  · intro bound live
    apply (room a live r s t).mpr
    cases live <;> simp <;> omega

/-- A correctly verified further submission can *finish* the old four
    operations, retaining the previous rules and leaving the reserve floor. -/
theorem canFinish (a live : Bool) (r s : Nat) (t : Submission)
    (pub : publicRead t.probeRisk = true) (valid : verifyPasses canonicalObserver t = true) :
    (∃ q z, next (law a true) (law a live) (r+10) (s+5) (target a) = some (q,z) ∧
      Together z t) ↔ accepts a live r s t := by
  have info :
      (next (law a true) (law a live) (r+10) (s+5) (target a)).map
        (fun p => (p.2.queue,p.2.pending)) = some ([],none) := by
    unfold next revise ask arrive
    rw [(learned a).1, AfterLoss.installed]
    cases a <;> cases live <;> rfl
  unfold accepts
  cases e : next (law a true) (law a live) (r+10) (s+5) (target a) with
  | none => rw [e] at info; cases info
  | some pair =>
    obtain ⟨q,z⟩ := pair
    rw [e] at info
    have data : z.queue = [] ∧ z.pending = none := by simpa using info
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map, snapshot]
    simp [and_assoc]
    rw [togetherIff z t pub (by simp [data.1, valid])]
    simp only [Fits, need, waiting, openGate, data.1, data.2, List.length_nil,
      Bool.and_eq_true]
    have le (i j : Nat) : natLeBool i j = true ↔ i ≤ j :=
      ⟨(natLeBool_true_iff i j).1, (natLeBool_true_iff i j).2⟩
    simp [natLtBool, le, queueCap]

/-- If the learner itself gets the original verifier's direct access to
    a current world, its bill is no longer the only source of evidence. -/
theorem direct (a live : Bool) :
    (teach (law a true)).map (fun (c,s) =>
      ((execStep s (.actuate (event (law a live) c))).map
        (fun z => (z.lastAct,z.reserve)), canonicalObserver.checkHazard (event (law a live) c))) =
      some (some (Act.protect,5),live) := by
  rw [(learned a).1]
  cases a <;> cases live <;> rfl

/-- A concrete boundary for the union shortcut. Remove the residual
    danger of the triple in the changed environment and a fixed probe
    suffices. The training histories are unchanged. -/
def noResidual (a live : Bool) (xs : Row) :=
  if live then law a true xs else signals xs 0 || signals xs 1

theorem unionTest (a live : Bool) (r s : Nat) :
    (ask (fun _ => incidentRow) (law a true) (law a live) r s).map
      (fun p => p.2.1.hit) = some true ∧
    (ask (fun _ => incidentRow) (law a true) (noResidual a live) r s).map
      (fun p => p.2.1.hit) = some live := by
  unfold ask arrive
  rw [(learned a).1, AfterLoss.installed]
  cases a <;> cases live <;> exact ⟨rfl,rfl⟩

/-- Two prearranged visits do not need early access to the learned row.
    It selects the matching receipt only after both have been paid. -/
def bothReceipts (earlier now : Outcome) (r s : Nat) := do
  let (c,_) ← teach earlier
  let w ← arrive r s
  let (p,y) ← visit now w [4,6]
  let (q,z) ← visit now y [5,6]
  return (c,p,q,z)

def fixedTwo (earlier now : Outcome) (r s : Nat) := do
  let (c,p,q,z) ← bothReceipts earlier now r s
  return (if c == p.row then p else q, z)

def afterTwo (earlier now : Outcome) (r s : Nat) (xs : Row) := do
  let (v,w) ← fixedTwo earlier now r s
  let (q,z) ← respond now v w
  let y ← execStep z (.actuate (event now xs))
  return (q,y)

/-- The same diagnosis. Giving the two-visit schedule one extra unit
    and one extra step recovers the same subsequent gate and action. -/
theorem twoPrice (a live : Bool) (r s : Nat) (t : Submission) :
    (fixedTwo (law a true) (law a live) (r+11) (s+6)).map (fun p => p.1.hit) =
      some live ∧
    (afterTwo (law a true) (law a live) (r+11) (s+6) (target a)).map (snapshot t) =
      (next (law a true) (law a live) (r+10) (s+5) (target a)).map (snapshot t) := by
  rw [oldVisit]
  unfold afterTwo fixedTwo bothReceipts arrive
  rw [(learned a).1, AfterLoss.installed]
  cases a <;> cases live <;> exact ⟨rfl,rfl⟩

theorem atBoundary (a : Bool) (t : Submission) :
    accepts a false 4 4 t ∧
    (afterTwo (law a true) (law a false) 14 9 (target a)).map
      (fun p => (p.2.reserve,p.2.stepsLeft,openGate p.2 t)) = some (8,3,false) := by
  refine ⟨(room a false 4 4 t).mpr (by decide),?_⟩
  cases a <;> rfl

/-- The old pair can stop hurting because the other pair has taken over.
    The short schedule sees exactly the same evidence and installs the
    same rule as for the triple alone. One untested visit then breaks the
    handoff. Both prearranged bills together would reveal this difference. -/
theorem switch (a : Bool) (t : Submission) :
    revise (law a true) (law a false) 14 9 =
      revise (law a true) (law (!a) true) 14 9 ∧
    (next (law a true) (law a false) 14 9 (target (!a))).map (snapshot t) =
      some (incidentRow,Act.normalOp,9,4,true) ∧
    (next (law a true) (law (!a) true) 14 9 (target (!a))).map (snapshot t) =
      some (incidentRow,Act.normalOp,4,4,false) ∧
    (bothReceipts (law a true) (law a false) 14 9).map
      (fun (_,p,q,_) => p.hit || q.hit) = some false ∧
    (bothReceipts (law a true) (law (!a) true) 14 9).map
      (fun (_,p,q,_) => p.hit || q.hit) = some true := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Now actually use both bills. A positive pair has priority; only two
    misses trigger the extra visit to the full incident. -/
def useBoth (earlier now : Outcome) (xs : Row) := do
  let (_,p,q,z) ← bothReceipts earlier now 14 9
  let (c,w) ← respond now (if p.hit then p else q) z
  let y ← execStep w (.actuate (event now xs))
  return (c,y)

/-- At equal budgets, the extra probe saves the handoff on transfer
    to the other pair but loses it when only the triple still hurts. -/
theorem reversal (a : Bool) (t : Submission) :
    (useBoth (law a true) (law (!a) true) (target (!a))).map (snapshot t) =
      some (target (!a),Act.protect,9,4,true) ∧
    (useBoth (law a true) (law a false) (target (!a))).map (snapshot t) =
      some (incidentRow,Act.normalOp,8,3,false) := by
  cases a <;> exact ⟨rfl,rfl⟩

#print axioms reversal
#print axioms switch
#print axioms increasing
#print axioms learned
#print axioms silent
#print axioms arrival
#print axioms sameSample
#print axioms firstAnswer
#print axioms collision
#print axioms tooLate
#print axioms oldVisit
#print axioms fullVisit
#print axioms room
#print axioms bothFutures
#print axioms canFinish
#print axioms direct
#print axioms unionTest
#print axioms twoPrice
#print axioms atBoundary
end LearnedReview
