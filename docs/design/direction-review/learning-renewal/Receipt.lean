import AcquiredBinding
import Reference
import Timing

/-!
Receive a report after the two practices and calibration, before assessment.
The channel receives only two signals and the reference. The same local
program keeps the full state. Assessment also requires the local feedback
fields. The word reader spends its own support for a single delivery.
The wrapper adds no delivery charge to the practice account.
-/
namespace Receipt

section Words

open Generative.AcquiredBinding Generative.AcquiredSegmentation Generative.CompositionalAcquisition

def send (l : Lexicon) (xs : List Bool) : Option (List Bool) :=
  (execute (encode xs) l).map Prod.fst

def instruct (src : Nat) (f : Bool → Bool) (s : Lexicon) : Lexicon :=
  encounter (word true) [.atom (f true), extra] src
    (encounter (word false) [.atom (f false), extra] src
      (encounter (word true) [p0, p1] src
        (encounter (word false) [p0, p1] src s)))

def dispute (n : Nat) (f : Bool → Bool) : Lexicon :=
  teach (instruct 9 f (emptyBinding n))

def bySource (src : Nat) (f : Bool → Bool) : Lexicon :=
  excludeSource src (dispute 37 f)

theorem original (s : Lexicon) : instruct 0 id s = teach s := rfl

private theorem allReadings (f : Bool → Bool) (p : (Bool → Bool) → Prop)
    (h : ∀ x y : Bool, p (fun b => if b then y else x)) : p f := by
  have eq : f = (fun b => if b then f true else f false) := by funext b; cases b <;> rfl
  rw [eq]
  exact h _ _

theorem learnedSends (a b r : Bool) : send (learned 32) [a,b,r] = some [a,b,r] := by
  cases a <;> cases b <;> cases r <;> decide

theorem corrected (f : Bool → Bool) (a b r : Bool) :
    send (bySource 9 f) [a,b,r] = some [a,b,r] := by
  refine allReadings f (fun g => send (bySource 9 g) [a,b,r] = some [a,b,r]) ?_
  intro x y
  cases x <;> cases y <;> cases a <;> cases b <;> cases r <;> decide

theorem alternate (f : Bool → Bool) (a b r : Bool) :
    send (bySource 0 f) [a,b,r] = some [f a,f b,f r] := by
  refine allReadings f (fun g => send (bySource 0 g) [a,b,r] = some [g a,g b,g r]) ?_
  intro x y
  cases x <;> cases y <;> cases a <;> cases b <;> cases r <;> decide

theorem sameRecords (f : Bool → Bool) :
    (bySource 9 f).records = (bySource 0 f).records ∧ (bySource 9 f).records.length = 8 := by
  exact ⟨rfl, rfl⟩

theorem suspended :
    send (dispute 37 (fun _ => true)) [true,false,false] = none ∧
    send (dispute 37 Bool.not) [true,false,false] = none := by decide

theorem unable :
    (Generative.AcquiredBinding.interpret (learned 31) (encode [true, false, false])).isSome = true ∧
    send (learned 31) [true, false, false] = none := by
  decide

end Words

open GoalFormationRevision LearnedChoice Timing
open Generative.AcquiredBinding (Lexicon learned)

/-- A failed interpretation or execution produces no packet. -/
abbrev Channel := Bool → Bool → Bool → Option (List Bool)

def via (l : Lexicon) : Channel := fun a t r => send l [a,t,r]

def translate (f : Practice → Bool → Bool) (g : Bool → Bool) : Channel :=
  fun a t r => some [f .attendance a, f .learning t, g r]

def shared (g : Bool → Bool) := translate (fun _ => g) g

theorem learnedChannel : via (learned 32) = shared id :=
  funext fun a => funext fun t => funext fun r => learnedSends a t r

theorem twoSources (f : Bool → Bool) :
    via (bySource 9 f) = shared id ∧ via (bySource 0 f) = shared f :=
  ⟨funext fun a => funext fun t => funext fun r => corrected f a t r,
   funext fun a => funext fun t => funext fun r => alternate f a t r⟩

def deliver (k : Channel) (s : State) : Option State := do
  let a ← s.evidence.attendanceSignal
  let t ← s.evidence.learningSignal
  let r ← s.evidence.reference
  let [a',t',r'] ← k a t r | none
  pure { s with evidence := { s.evidence with
    attendanceSignal := some a', learningSignal := some t', reference := some r' } }

def hear (k : Channel) (c : Conditions) : Option State := do
  let a ← experience c .attendance (start .attendance)
  let b ← experience c .learning a
  let d ← calibrate c b
  let s ← deliver k d
  assess s

/-- The willingness to revise and the authorization to reform are independent.
If the goal stays at attendance, the program makes no proposal to reform. -/
def accept (k : Channel) (willing auth : Bool) (c : Conditions) : Option State := do
  let h ← hear k c
  let s ← reviseGoal willing h
  let g ← s.ground
  if auth && willing && callsForRevision g then reform true s else some s

def succeedsNow (k : Channel) (willing auth : Bool) (c : Conditions) : Prop :=
  succeeds auth c (accept k willing auth c >>= attempt c)

theorem originalProgram (auth : Bool) (c : Conditions) :
    accept (via (learned 32)) true auth c = handoff auth c := by
  rw [learnedChannel]
  cases c with
  | mk a t r => cases a <;> cases t <;> cases r <;> cases auth <;> rfl

/-- 'deliver' reads the evidence written by the two trials and calibration. -/
private theorem heard (k : Channel) (c : Conditions) :
    hear k c = hear (fun _ _ _ => k (encode c.reversed c.accessLoss)
      (encode c.reversed c.transitionLoss) (encode c.reversed false)) c := by
  cases c with
  | mk a t r => cases a <;> cases t <;> cases r <;> rfl

private theorem canAct (c : Conditions) :
    (∃ p, LearnedChoice.ok c p) ↔ c.accessLoss = false ∨ c.transitionLoss = false := by
  constructor
  · rintro ⟨p,h⟩
    cases p
    · exact Or.inl ((ok_attendance_iff c).mp h)
    · exact Or.inr ((ok_learning_iff c).mp h)
  · exact fun h => h.elim (fun ha => ⟨_, (ok_attendance_iff c).mpr ha⟩)
      (fun ht => ⟨_, (ok_learning_iff c).mpr ht⟩)

/-- The program tries attendance unless the report signals a loss there.
If both are unsafe the program must stop deliberately. -/
private theorem decision (w auth : Bool) (c : Conditions) (a t r : Bool) :
    succeedsNow (fun _ _ _ => some [a,t,r]) w auth c ↔
      if c.accessLoss then
        a ≠ r ∧ (if c.transitionLoss then (w = true → t ≠ r) else w = true ∧ t = r)
      else a = r ∨ (c.transitionLoss = false ∧ w = true ∧ t = r) := by
  unfold succeedsNow succeeds
  rw [canAct]
  cases c with
  | mk x y z =>
    cases x <;> cases y <;> cases z <;> cases w <;> cases auth <;>
      cases a <;> cases t <;> cases r <;> decide

private theorem received (f : Practice → Bool → Bool) (g : Bool → Bool)
    (w auth : Bool) (x y r : Bool) :
    succeedsNow (translate f g) w auth ⟨x,y,r⟩ ↔
      succeedsNow (fun _ _ _ => some
        [f .attendance (encode r x), f .learning (encode r y), g r]) w auth ⟨x,y,r⟩ := by
  unfold succeedsNow accept
  rw [heard (translate f g)]
  cases r <;> rfl

/-- Among fixed, field-by-field translations, success across all conditions
requires willingness and the alignment needed for literal comparison.
A free choice of reader allows the weaker conditions in Reference.reportIff. -/
theorem successIff (f : Practice → Bool → Bool) (g : Bool → Bool) (w auth : Bool) :
    (∀ c, succeedsNow (translate f g) w auth c) ↔
      w = true ∧ Function.Injective g ∧ ∀ p, f p = g := by
  have zero (r : Bool) : encode r false = r := by cases r <;> rfl
  have one (r : Bool) : encode r true = !r := by cases r <;> rfl
  constructor
  · intro h
    have needs (r : Bool) : f .attendance (!r) ≠ g r ∧ w = true ∧ f .learning r = g r := by
      have ht := h ⟨true,false,r⟩
      rw [received, decision, one, zero] at ht
      exact ht
    have eq (r : Bool) : f .attendance r = g r := by
      have ha := h ⟨false,true,r⟩
      rw [received, decision, zero] at ha
      simpa using ha
    refine ⟨(needs false).2.1, ?_, ?_⟩
    · have diff : g true ≠ g false := (eq true) ▸ (needs false).1
      intro x y hxy
      cases x <;> cases y <;> first | rfl | exact False.elim (diff hxy) | exact False.elim (diff hxy.symm)
    · intro p
      cases p
      · exact funext eq
      · exact funext fun r => (needs r).2.2
  · rintro ⟨rfl,hg,hf⟩ ⟨x,y,r⟩
    rw [received, decision, hf, hf]
    have diff : g (!r) ≠ g r := fun he => Bool.not_ne_self r (hg he)
    cases x <;> cases y <;> simp [zero, one, diff]

theorem successIffLiteral (f : Practice → Bool → Bool) (g : Bool → Bool) (w auth : Bool) :
    (∀ c, succeedsNow (translate f g) w auth c) ↔ w = true ∧
      ∀ s p, (Reference.read f g s).1 p = (Reference.read f g s).2 ↔ Reference.ok s p := by
  haveI : Nonempty Practice := ⟨.attendance⟩
  rw [successIff, Reference.literalIff]

/-- Given willingness, both exclusions permit the guarded next step
to succeed. The two maps reverse all names relative to one another. -/
theorem invertingBoth (auth : Bool) (c : Conditions) :
    succeedsNow (via (bySource 9 Bool.not)) true auth c ∧
    succeedsNow (via (bySource 0 Bool.not)) true auth c := by
  rw [(twoSources _).1, (twoSources _).2]
  refine ⟨(successIff _ id true auth).mpr ⟨rfl,fun _ _ h => h,fun _ => rfl⟩ c,
    (successIff _ Bool.not true auth).mpr ⟨rfl,?_,fun _ => rfl⟩ c⟩
  intro x y h
  cases x <;> cases y <;> first | rfl | contradiction

/-- The same training record can stop the program, support a useful
change, or let it repeat a harmful practice. Check the retained aim,
whether the guard let the program act, and the resulting loss count. -/
def immediate (k : Channel) (willing : Bool) : Option (Goal × Bool × Nat) := do
  let s ← accept k willing false harmful
  let goal ← s.goal
  let out ← attempt harmful s
  pure (goal, out.actedNow, out.losses)

theorem sameEncounters :
    let f : Bool → Bool := fun _ => true
    immediate (via (dispute 37 f)) true = none ∧
    immediate (via (bySource 9 f)) true = some (.learning,true,1) ∧
    immediate (via (bySource 9 f)) false = some (.attendance,false,1) ∧
    immediate (via (bySource 0 f)) true = some (.attendance,true,2) := by
  dsimp only
  rw [(twoSources _).1, (twoSources _).2]
  decide

/-! ### Grouping with a supplied comparison -/

open Generative.AcquiredSegmentation
  (chunks bond experienced context reordered expose ready
   learned_grouping_transfers_to_every_word_sequence
   equal_event_frequencies_do_not_identify_grouping)

/-- Unpriced relative comparison of three grouped chunks against the third. -/
def byGrouping (s : Generative.AcquiredSegmentation.State) : Channel := fun a t r =>
  match chunks (bond s.log) (Generative.AcquiredSegmentation.encode [a,t,r]) with
  | [x,y,z] => some [decide (x ≠ z), decide (y ≠ z), false]
  | _ => none

/-- The comparator recovers both relative judgments from learned chunks. -/
theorem relative (a t r : Bool) :
    byGrouping (experienced 28) a t r =
      some [GoalFormationRevision.decode a r, GoalFormationRevision.decode t r, false] := by
  simp only [byGrouping, learned_grouping_transfers_to_every_word_sequence, List.map]
  cases a <;> cases t <;> cases r <;> rfl

/-- Accepting the unpriced relative channel agrees with the unreversed handoff state. -/
theorem groupingAgreement (auth : Bool) (c : Conditions) :
    accept (byGrouping (experienced 28)) true auth c =
      LearnedChoice.handoff auth {c with reversed := false} := by
  have hch : byGrouping (experienced 28) = fun a t r =>
      some [GoalFormationRevision.decode a r, GoalFormationRevision.decode t r, false] :=
    funext fun a => funext fun t => funext fun r => relative a t r
  rw [hch]
  cases c with
  | mk a t r => cases a <;> cases t <;> cases r <;> cases auth <;> rfl

/-- The relative channel succeeds on the guarded step by agreement and `Timing.attainable`. -/
theorem byGroupingSucceeds (auth : Bool) (c : Conditions) :
    succeedsNow (byGrouping (experienced 28)) true auth c := by
  let c₀ : Conditions := {c with reversed := false}
  have hPerf : GoalFormationRevision.perform c = GoalFormationRevision.perform c₀ :=
    funext fun p => by cases p <;> rfl
  have hAtt : Timing.attempt c = Timing.attempt c₀ := by
    funext s; simp only [Timing.attempt, GoalFormationRevision.operate, hPerf]
  have hOk : LearnedChoice.ok c = LearnedChoice.ok c₀ := by
    funext p; simp only [LearnedChoice.ok, GoalFormationRevision.protects, hPerf]
  have hLoss : (LearnedChoice.handoff auth c).map GoalFormationRevision.State.losses =
      (LearnedChoice.handoff auth c₀).map GoalFormationRevision.State.losses := by
    cases auth <;> cases c with | mk a t r => cases a <;> cases t <;> cases r <;> rfl
  have hBase := (Timing.attainable auth c₀).2.2
  unfold succeedsNow Timing.succeeds at hBase ⊢
  rw [groupingAgreement, hAtt, hLoss, hOk]
  exact hBase

/-- Identical sound counts in a different order break chunking and yield `none`. -/
theorem orderMatters :
    (∀ x, context.count x = reordered.count x) ∧
    byGrouping (experienced 28) true false false = some [true, false, false] ∧
    byGrouping (expose (reordered.map some) (ready 28)) true false false = none :=
  ⟨equal_event_frequencies_do_not_identify_grouping, by decide, by decide⟩

#print axioms original
#print axioms learnedSends
#print axioms corrected
#print axioms alternate
#print axioms sameRecords
#print axioms suspended
#print axioms unable
#print axioms learnedChannel
#print axioms twoSources
#print axioms originalProgram
#print axioms successIff
#print axioms successIffLiteral
#print axioms invertingBoth
#print axioms sameEncounters
#print axioms relative
#print axioms groupingAgreement
#print axioms byGroupingSucceeds
#print axioms orderMatters

end Receipt
