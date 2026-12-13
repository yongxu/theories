import Reconsider

/-!
A reply tied to one learning trial helps read a different practice.
Only the first trial's loss label is given to the rule. Both outcomes
remain in the actual archive. The two new signals need a common code.
-/

namespace ReturnSignal

open GoalFormationRevision LearnedChoice LaterChoice Receipt Reconsider Timing
open Generative.KnowledgeCorrespondence (pairedEvidence decodePair)

/-- After an inverted report of two losses, try learning again.
The reply compares counts on the two sides of this trial. Access
to this reliable comparison is a new premise. -/
def firstTrial (first : Conditions) : Option (State × Bool) := do
  let s ← hear inverted conflict
  let t ← tryLearning first s
  let reply := decide (s.losses < t.losses)
  pure (t,reply)

def addAttendance (second : Conditions) (h : State × Bool) : Option (State × Bool) := do
  let u ← experience second .attendance h.1
  pure (u,h.2)

def trials (first second : Conditions) := firstTrial first >>= addAttendance second

/-- No new calibration operation. A known outcome gives the orientation
of the new learning signal. -/
def infer (e : Evidence) (reply : Bool) : Option Bool :=
  e.learningSignal.map fun x => decode x reply

def notice (c : Conditions) : Option (Evidence × Bool) :=
  (trials c c).map fun h => (h.1.evidence,h.2)

def pair (m : Evidence × Bool) : Option (Bool × Bool) := do
  let x ← m.1.attendanceSignal
  let r ← infer m.1 m.2
  pure (x,r)

/-- If attendance was tried again, both readings have the new code.
Otherwise preserve the earlier comparison with its original reference. -/
def reassess (both : Bool) (h : State × Bool) : Option State := do
  let u := h.1
  let r ← infer u.evidence h.2
  let d := {u with evidence := {u.evidence with reference := some r}}
  let v ← if both then some d else reexpress u.evidence d
  let s ← assess v
  reviseGoal true s

def ready (first second : Conditions) := trials first second >>= reassess true

def carryOut (first second : Conditions) : Option Step :=
  ready first second >>= attempt second

private theorem channel : inverted = shared Bool.not := (twoSources Bool.not).2

/-- 'pair' converts the reply and two signals into the inputs of the
archived calibration theorem. Assessment also consumes local feedback. -/
theorem learnedReference (c : Conditions) :
    (notice c).map Prod.snd = some c.transitionLoss ∧
    (notice c).bind pair = some (pairedEvidence ⟨c.accessLoss,c.reversed⟩) := by
  unfold notice trials firstTrial
  rw [channel]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> exact ⟨rfl,rfl⟩

theorem otherPractice (c : Conditions) :
    ((notice c).bind pair >>= decodePair) = some c.accessLoss := by
  rw [(learnedReference c).2]
  exact calibration_consumes_existing_interface ⟨c.accessLoss,c.reversed⟩ trivial

/-- Keep the final state, including the cumulative loss count. Withhold
the detailed outcome archive and the reply tied to the first trial. -/
def lastView (c : Conditions) :=
  (trials c c).map fun h => {h.1 with archive := []}

/-- Identical final evidence, scores, total losses and remaining support
can require opposite actions even with free choice of practice. -/
theorem finalStateWithoutReply :
    ¬ CanAdapt lastView LearnedChoice.ok ∧ ¬ CanReport lastView LearnedChoice.ok := by
  apply no_adapt_or_report_if_confounded
  unfold lastView trials firstTrial
  rw [channel]
  decide

/-- Evidence with one attributed reply suffices for any later permission.
No final total or full archive is needed. -/
theorem oneReply : CanReport notice LearnedChoice.ok := by
  rw [canReport_iff_losses]
  intro a b h
  have ha := otherPractice a
  have ht := (learnedReference a).1
  rw [h, otherPractice] at ha
  rw [h, (learnedReference b).1] at ht
  exact ⟨(Option.some.inj ha).symm,(Option.some.inj ht).symm⟩

/-- This schedule leaves exactly the work needed to start an operation.
The old scores still favor attendance. The reply and recoding were free. -/
theorem atDecision (c : Conditions) :
    (ready c c).map (fun s => (s.account.work,s.attendanceScore,s.learningScore)) =
      some (2,4,0) := by
  unfold ready trials firstTrial
  rw [channel]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide

/-- At the end, either trial's loss label would suffice alongside
the total. This claim concerns attribution, independent of delivery time. -/
theorem eitherLabel (c : Conditions) :
    (lastView c).map State.losses =
      some (2 + c.transitionLoss.toNat + c.accessLoss.toNat) ∧
    (lastView c).map (fun s => decide (2 + c.accessLoss.toNat < s.losses)) =
      (notice c).map Prod.snd := by
  unfold lastView notice trials firstTrial
  rw [channel]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide

/-- Report the actual final practice written by 'operate'. Deliberate
abstention differs from a failed operation, which returns no result. -/
def outcome : Step → Option Practice × Nat
  | .abstained s => (none,s.losses)
  | .acted s => (s.archive.getLast?.map Record.practice,s.losses)

/-- The first two losses and losses on both new trials remain. The guarded
operation adds none, and is made precisely when possible. -/
theorem transfer (c : Conditions) :
    (carryOut c c).map outcome =
      some ((if c.accessLoss then (if c.transitionLoss then none else some .learning)
        else some .attendance), 2 + c.transitionLoss.toNat + c.accessLoss.toNat) := by
  unfold carryOut ready trials firstTrial
  rw [channel]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide

/-- Changing just the code between the new trials turns an otherwise
successful transfer into an extra loss. The reply is accurate in both. -/
theorem drift :
    (carryOut harmful harmful).map outcome = some (some .learning,3) ∧
    (carryOut harmful ⟨true,false,true⟩).map outcome = some (some .attendance,4) := by
  refine ⟨transfer harmful,?_⟩
  unfold carryOut ready trials firstTrial
  rw [channel]
  decide

/-! ### Letting another mark be possible -/

/-- The notice contains a loss label. The general reader expects
confirmation of equality with the reference, hence the two negations. -/
def cautious (m : Evidence × Bool) : Option Bool := do
  let x ← m.1.learningSignal
  let y ← m.1.attendanceSignal
  let same ← Reference.answer y [(x,!m.2)]
  pure (!same)

private theorem actualLog (c : Conditions) :
    (notice c).bind cautious =
      (Reference.answer (encode c.reversed c.accessLoss)
        (Reference.records (encode c.reversed false)
          [encode c.reversed c.transitionLoss])).map Bool.not := by
  unfold notice trials firstTrial
  rw [channel]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> rfl

/-- The same attributed feedback under the wider model. Abstain on an
unseen attendance mark after a rejection of the learning mark. -/
theorem leaveOpen (c : Conditions) :
    (notice c).bind cautious =
      if c.transitionLoss && !c.accessLoss then none else some c.accessLoss := by
  rw [actualLog, Reference.learned]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide

/-- This comparison uses just the labelled learning mark and the new
query. With the original two marks every query is settled. The reader
answers exactly those queries still settled with an extra possible mark. -/
theorem extraMark (c : Conditions) :
    let r := encode c.reversed false
    let x := encode c.reversed c.transitionLoss
    let y := encode c.reversed c.accessLoss
    Reference.settled {x} Set.univ r ∧
    (((notice c).bind cautious).isSome = true ↔
      Reference.settled (some '' {b : Bool | b ∈ [x]}) {some y} (some r)) := by
  refine ⟨Reference.oneBit _ _,?_⟩
  rw [actualLog, Option.isSome_map]
  exact Reference.survivesNewMark _ _ _

#print axioms learnedReference
#print axioms otherPractice
#print axioms finalStateWithoutReply
#print axioms oneReply
#print axioms atDecision
#print axioms eitherLabel
#print axioms transfer
#print axioms drift
#print axioms leaveOpen
#print axioms extraMark

end ReturnSignal
