import KeptAfterLoss

/-!
Close the loop in the other direction. A local reading now *chooses*
the next input to the old processor. The program is given a test bench
which can light a chosen group or both groups, with a real hazard in
every such trial. Nothing tells it which group was originally active.
The old B slot has been removed after the first event.
-/

namespace GuidedVisit

open EncounterEntry PendingEntry Relearned ActingNames KeptAfterLoss
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal LivingRecord ReturnVisit
open Retest (Input Mask left both signal post)

def query (before after : Bool) : Input :=
  if before then left else if after then both else Retest.right

def alternative (x : Input) : Input := if false ∈ x.val then Retest.right else left

/-- A trial uses one processor actuation and one line tick. Only after
a missed protection can the fallback be tried, one tick later. The first
reader keeps the current two observations until the round ends. -/
def consult (retry : Bool) (y : Joint) : Option (Mask × Joint) := do
  let before := register y.2
  let t := hit y.2
  let x := query before (register t)
  let a ← execStep y.1 (.actuate (event x))
  if signal a.lastAct then
    return (x.val, a, if before then t else renew t)
  if !retry then return (x.val, a, t)
  let b ← execStep a (.actuate (event (alternative x)))
  let later := step t
  return (x.val, b, if signal b.lastAct && !before then renew later else later)

def able (st : ProcState) :=
  st.queue = [] ∧ st.pending = none ∧
  ∀ x : Input, matchesInstalled st.installed (event x) = decide (false ∈ x.val)

theorem readyAfter (p : AfterLoss.Pair) (r s : Nat) (h : Bool) :
    able (cut true (common p r s h)) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  have eq := (supply p r s h true (one x true))
  simp only [returns, ReturnVisit.passes, live, one, Bool.true_and, true_and,
      forall_true_left] at eq
  exact Bool.eq_iff_iff.mpr (eq.trans (decide_eq_true_iff).symm)

theorem readyNext {st : ProcState} (ok : able st) (b : Bool) : able (post st true b) :=
  ⟨ok.1, ok.2.1, ok.2.2⟩

theorem localQuery (x : Input) (p : Bool) :
    query (register (shape x p)) (register (hit (shape x p))) = x := by
  apply Subtype.ext
  have eq := LivingRecord.last x p false
  change message _ _ = _ at eq
  rw [← eq]
  unfold query message
  split <;> first | rfl | split <;> rfl

theorem act {st : ProcState} (ok : able st) (x : Input) :
    execStep st (.actuate (event x)) =
      if st.stepsLeft = 0 then none else some (post st true (decide (false ∈ x.val))) := by
  have e := stepCharge st (one x true)
  simpa only [ReturnVisit.passes, one, ok.2.2] using e

/-- Only the forward trial is needed if the A group answers. -/
theorem immediate {st : ProcState} (ok : able st) (x : Input) (p retry : Bool)
    (on : false ∈ x.val) :
    consult retry (st, shape x p) =
      if st.stepsLeft = 0 then none
      else some (x.val, post st true true, shape x (!p)) := by
  have right : (if register (shape x p) then hit (shape x p)
      else renew (hit (shape x p))) = shape x (!p) := by
    have eq := congrArg Prod.snd (again x p)
    simp only [touch, Bool.true_and] at eq
    cases h : register (shape x p) <;> simpa [h] using eq
  unfold consult
  by_cases stop : st.stepsLeft = 0
  · simp [localQuery, act ok, stop]
  · have pulse : signal (post st true true).lastAct = true := rfl
    simp [localQuery, act ok, stop, on, pulse, right]

private theorem lit (p : Bool) : register (shape Retest.right p) = false := by
  cases p <;> rfl

private theorem next (p : Bool) :
    hit (shape Retest.right p) = shape both (!p) := funext (strikes p).1

/-- With B withdrawn, the first report is right. With no further trial
the *line* now carries the code of both groups. -/
theorem drift {st : ProcState} (ok : able st) (p : Bool) :
    consult false (st, shape Retest.right p) =
      if st.stepsLeft = 0 then none
      else some (Retest.right.val, post st true false, shape both (!p)) := by
  have miss : decide (false ∈ Retest.right.val) = false := rfl
  have dark : signal (post st true false).lastAct = false := rfl
  by_cases stop : st.stepsLeft = 0
  · simp [consult, localQuery, act ok, stop]
  · simp only [consult, localQuery, act ok, if_neg stop, miss]
    simp [dark, next]

private theorem relight (p : Bool) :
    renew (step (hit (shape Retest.right p))) = shape Retest.right p := by
  have tick : Same (step (hit (fresh p))) (once p) := by
    have e := (strikes p).1.step.trans (cycles (!p)).2.1
    rw [Bool.not_not] at e
    exact e
  exact funext (((oneWrite (m := false) (p := p) tick).2.2 _).mpr rfl)

def second (st : ProcState) := post (post st true false) true true

/-- The controller itself issues the return used for the repair. No
separately added reserve credit or deletion of the first bill. -/
theorem retrying {st : ProcState} (ok : able st) (p : Bool) :
    consult true (st, shape Retest.right p) =
      if st.stepsLeft < 2 then none
      else some (Retest.right.val, second st, shape Retest.right p) := by
  let z := post st true false
  have miss : decide (false ∈ Retest.right.val) = false := rfl
  have opp : alternative Retest.right = left := rfl
  have yes : decide (false ∈ left.val) = true := rfl
  have cost : z.stepsLeft = st.stepsLeft - 1 := rfl
  have dark : signal (post st true false).lastAct = false := rfl
  have pulse : signal (post z true true).lastAct = true := rfl
  by_cases stop : st.stepsLeft = 0
  · simp [consult, localQuery, act ok, stop]
  · simp [consult, localQuery, act ok, stop, miss, dark, opp, act (readyNext ok false), yes]
    by_cases old : st.stepsLeft < 2
    · have zero : (post st true false).stepsLeft = 0 := by change z.stepsLeft = 0; omega
      simp [zero, old]
    · have nz : (post st true false).stepsLeft ≠ 0 := by change z.stepsLeft ≠ 0; omega
      unfold z at pulse
      simp [nz, old, pulse, lit, relight, second]

#print axioms readyAfter
#print axioms localQuery
#print axioms immediate
#print axioms drift
#print axioms retrying

end GuidedVisit
