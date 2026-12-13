import RepeatedRead

/-!
One uncertain return, then let the line choose the next trial.
The two initial events are B alone and A with B. The first visitor
brings the same A-only danger in both cases, after withdrawal of B.
A remote switch can inspect the phase but needs a signal to choose
which one of the two addresses gets the single light.
-/

namespace PatchChoice

open EncounterEntry PendingEntry ActingNames GuidedVisit LivingRecord ReturnVisit
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open AfterLoss (Pair)
open LaterNotice (fourth trialBill)
open KeptAfterLoss (start cut startEq)
open Retest (Input Mask left both post signal)

def original (m : Bool) : Input := if m then both else Retest.right

/-- The two physical states *before* the uncertain repair, reached
through the original loss, learned rule and first protected visit. -/
def front (p : Pair) (r s : Nat) (h phase m : Bool) : Option Joint := do
  let y ← start p r (s+1) h true phase (original m)
  let z ← execStep y.1 (.actuate (event left))
  if signal z.lastAct then return (z, hit y.2)
  none

def charged (p : Pair) (r s : Nat) (h : Bool) :=
  post (cut true (common p r (s+1) h)) true true

theorem reached (p : Pair) (r s : Nat) (h phase m : Bool) :
    front p r s h phase m = some (charged p r s h, used m phase) := by
  have book : hit (shape (original m) (!phase)) = used m phase := by
    have e : Same (hit (base m (!phase))) (used m (!(!phase))) := by
      cases m
      · exact (strikes (!phase)).1
      · exact (strikes (!phase)).2.1
    rw [Bool.not_not] at e
    cases m <;> exact funext e
  have time : (cut true (common p r (s+1) h)).stepsLeft ≠ 0 := by
    change s + 1 + 1 ≠ 0
    omega
  have on : decide (false ∈ left.val) = true := rfl
  have power : signal (charged p r s h).lastAct = true := rfl
  unfold charged at power
  simp [front, startEq, act (readyAfter p r (s+1) h), time, on, power, book, charged]

/-- Only the phase site and the received bit select the address.
The remote selector never inspects the trigger set or the two tests. -/
def pick (phaseBit inner : Bool) : Int :=
  if inner then (if phaseBit then 1 else 2) else (if phaseBit then 4 else 3)

def applyLight (t : State) (inner : Bool) : State := addAt t (pick (t 0) inner)

theorem emitted (p : Pair) (r s : Nat) (h phase m : Bool) :
    (front p r s h phase m).map (fun y => (y.1, y.2 0, register y.2)) =
      some (charged p r s h, phase, m) := by
  rw [reached]
  cases m <;> cases phase <;> rfl

theorem service (m phase d : Bool) :
    Service m phase (applyLight (used m phase) d) ↔ d = m := by
  have rule := serviceIff (s := used m phase) (m := m) (p := phase) (fun _ => rfl)
  rw [applyLight, rule.2]
  cases m <;> cases phase <;> cases d <;> decide

def sees (m d : Bool) : Input :=
  if m then (if d then both else left) else (if d then both else Retest.right)

/-- A wrong location changes the actual two local observations which
drive the next visitor. No inference from failure of Service alone. -/
theorem nextInput (m phase d : Bool) :
    let t := applyLight (used m phase) d
    query (register t) (register (hit t)) = sees m d := by
  cases m <;> cases phase <;> cases d <;> rfl

def run (p : Pair) (r s : Nat) (h phase m d : Bool) : Option (Mask × ProcState) := do
  let y ← front p r s h phase m
  let z ← consult false (y.1, applyLight y.2 d)
  return (z.1, z.2.1)

theorem outcome (p : Pair) (r s : Nat) (h phase m d : Bool) :
    run p r s h phase m d =
      some ((sees m d).val, post (charged p r s h) true (m || d)) := by
  let st := charged p r s h
  have ok : able st := readyNext (readyAfter p r (s+1) h) true
  have time : st.stepsLeft ≠ 0 := by change s + 1 ≠ 0; omega
  have mark : decide (false ∈ (sees m d).val) = (m || d) := by cases m <;> cases d <;> rfl
  rw [run, reached]
  change (do
    let z ← consult false (st, applyLight (used m phase) d)
    return (z.1, z.2.1)) = _
  simp [consult, nextInput, act ok, mark, time]
  cases m <;> cases d <;> rfl

def correct (p : Pair) (r s : Nat) (h phase m d : Bool) :=
  (run p r s h phase m d).map Prod.fst = some (original m).val

def room (p : Pair) (r s : Nat) (h phase m d : Bool) :=
  ∃ w z, run p r s h phase m d = some (w,z) ∧ Together z fourth

theorem accuracy (p : Pair) (r s : Nat) (h phase m d : Bool) :
    correct p r s h phase m d ↔ d = m := by
  rw [correct, outcome]
  change some (sees m d).val = some (original m).val ↔ _
  cases m <;> cases d <;> decide

theorem budget (p : Pair) (r s : Nat) (h phase m d : Bool) :
    room p r s h phase m d ↔
      28 + trialBill h + (if m || d then 1 else 6) ≤ r + 29 ∧ 20 ≤ s + 16 := by
  let st := charged p r s h
  have ok : able st := readyNext (readyAfter p r (s+1) h) true
  have balance : st.reserve + 19 + trialBill h = r + 29 := by
    cases p <;> cases h <;> rfl
  have time : st.stepsLeft = s+1 := rfl
  have bills : (post st true (m || d)).reserve = st.reserve - (if m || d then 1 else 6) := by
    cases m <;> cases d <;> rfl
  have clock : (post st true (m || d)).stepsLeft = st.stepsLeft - 1 := rfl
  simp only [room, outcome, Option.some.injEq, Prod.mk.injEq]
  have eq : (∃ w z, ((sees m d).val = w ∧ post st true (m || d) = z) ∧ Together z fourth)
      ↔ Together (post st true (m || d)) fourth := by
    constructor
    · rintro ⟨_,_,⟨_,rfl⟩,h'⟩
      exact h'
    · exact fun h' => ⟨_,_,⟨rfl,rfl⟩,h'⟩
  rw [eq, RepeatedRead.endAtFourth (readyNext ok _), bills, clock]
  omega

def finish (r : Nat) (m d : Bool) : Option (Mask × Nat × Option (Act × Nat × Nat)) := do
  let (a,z) ← run .zeroTwo r 4 false false m d
  return (a, z.reserve, (runOps z (accept fourth)).map fun e => (e.lastAct,e.reserve,e.stepsLeft))

theorem actual :
    finish 6 false false = some (Retest.right.val,4,none) ∧
    finish 6 false true = some (both.val,9,some (.protect,5,0)) ∧
    finish 11 false false = some (Retest.right.val,9,some (.protect,5,0)) ∧
    finish 6 true false = some (left.val,9,some (.protect,5,0)) ∧
    finish 6 true true = some (both.val,9,some (.protect,5,0)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms reached
#print axioms emitted
#print axioms service
#print axioms nextInput
#print axioms outcome
#print axioms accuracy
#print axioms budget
#print axioms actual

end PatchChoice
