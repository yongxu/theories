import Receipt

/-!
The evidence for two failed practices can prompt a fresh trial. Replacing
one reading can invalidate a previously adequate translation. Abstract
updates describe the record. Each successful experience realizes one such
step and incurs the cost and loss of the actual trial.
-/

namespace Reconsider
open GoalFormationRevision Timing Receipt

def profile (a t r : Bool) : (Practice → Bool) × Bool :=
  ((fun p => match p with | .attendance => a | .learning => t), r)

def snapshot (e : Evidence) : Option ((Practice → Bool) × Bool) := do
  let a ← e.attendanceSignal
  let t ← e.learningSignal
  let r ← e.reference
  pure (profile a t r)

def replace := Reference.step (A := Practice) (X := Bool) (fun _ _ => True) (fun _ => False)

theorem newExperience {c : Conditions} {p : Practice}
    {s u : GoalFormationRevision.State} {q : (Practice → Bool) × Bool}
    (hq : snapshot s.evidence = some q) (h : experience c p s = some u) :
    snapshot u.evidence =
      some (replace q (.inl ⟨(p, encode c.reversed (match p with
        | .attendance => c.accessLoss | .learning => c.transitionLoss)), trivial⟩)) := by
  cases ha : s.evidence.attendanceSignal <;> cases ht : s.evidence.learningSignal <;>
    cases hr : s.evidence.reference <;> simp [snapshot, ha, ht, hr] at hq
  subst hq
  cases hc : charge 1 s.account with
  | none => simp [experience, hc] at h
  | some _ =>
    cases p <;> simp [experience, hc, perform] at h <;> subst h <;>
      simp [snapshot, ha, ht, hr, replace, Reference.step] <;>
      exact Prod.ext (funext fun x => by cases x <;> rfl) rfl

/-- The two dispute-resolution channels in `Receipt.invertingBoth` yield snapshots after assessment
that agree on all current `Reference.answers`, yet fail `Same replace Reference.answers`
by `Reference.newSamples` because their references are opposite. -/
theorem separatedByNewSamples (c : Conditions) :
    ∃ x y, (hear (via (bySource 9 Bool.not)) c).bind (fun s => snapshot s.evidence) = some x ∧
      (hear (via (bySource 0 Bool.not)) c).bind (fun s => snapshot s.evidence) = some y ∧
      (∀ p, Reference.answers p x ↔ Reference.answers p y) ∧
      ¬ Dao.Core.Continuation.Same replace Reference.answers x y := by
  let a := encode c.reversed c.accessLoss
  let t := encode c.reversed c.transitionLoss
  let r := encode c.reversed false
  refine ⟨profile a t r, profile (!a) (!t) (!r), ?_, ?_, ?_, ?_⟩
  · rw [(twoSources Bool.not).1]
    cases c with | mk x y z => cases x <;> cases y <;> cases z <;> rfl
  · rw [(twoSources Bool.not).2]
    cases c with | mk x y z => cases x <;> cases y <;> cases z <;> rfl
  · intro p
    cases p <;> dsimp [Reference.answers, Reference.ok, profile]
    · cases a <;> cases r <;> decide
    · cases t <;> cases r <;> decide
  · haveI : Nonempty Practice := ⟨.attendance⟩
    intro hSame
    exact Bool.not_ne_self r ((Reference.newSamples _ _).mp hSame).2.symm

/-! ### One further trial after a reported conflict -/

/-- The schedule permits another learning trial only after a reported
conflict. Nothing in this test can inspect the later conditions. -/
def tryLearning (later : Conditions) (s : State) : Option State := do
  let g ← s.ground
  if g.accessLoss && g.transitionLoss then experience later .learning s else none

def retry (k : Channel) (first later : Conditions) := hear k first >>= tryLearning later

/-- Carry the old attendance comparison into the new alphabet. The
observation retains its old date. It cannot certify present conditions. -/
def reexpress (old : Evidence) (d : State) : Option State := do
  let x ← old.attendanceSignal
  let r ← old.reference
  let r' ← d.evidence.reference
  pure {d with evidence := {d.evidence with attendanceSignal := some (encode r' (decode x r))}}

/-- Only the archive's calibration operation sees the world. -/
def reconcile (c : Conditions) (s : State) : Option State :=
  calibrate c s >>= reexpress s.evidence

/-- No additional calibration. The fresh raw signal has replaced just one
entry. Its alignment with the old reference is untested. -/
def keep (_ : Conditions) (s : State) : Option State := some s

/-- Delay the first goal revision until the new trial has been assessed.
Neither authorization to reform nor a new practice is supplied here. -/
def review (update : Conditions → State → Option State) (k : Channel)
    (first later : Conditions) : Option Step := do
  let s ← retry k first later
  let d ← update later s
  let u ← assess d
  let v ← reviseGoal true u
  attempt later v

def result (update : Conditions → State → Option State) (k : Channel)
    (first later : Conditions) : Option (Bool × Nat) :=
  (review update k first later).map fun out => (out.actedNow,out.losses)

def straight := via (bySource 9 Bool.not)
def inverted := via (bySource 0 Bool.not)

/-- Two readings of the same eight encounters. Both detect the first
conflict. A common reversal becomes material after one unpaired update. -/
theorem firstSplit :
    result keep straight conflict harmful = some (true,2) ∧
    result keep inverted conflict harmful = some (false,2) ∧
    result keep straight conflict conflict = some (false,3) ∧
    result keep inverted conflict conflict = some (true,4) := by
  unfold straight inverted
  rw [(twoSources Bool.not).1, (twoSources Bool.not).2]
  decide

/-- If the latest orientation may also change, *all* surviving evidence
fields can coincide. One continuation permits learning alone and the other
requires abstention. The full archive and loss count are outside this view. -/
theorem unpaired (k : Channel) :
    ¬ ∃ choose : Option Evidence → Bool, ∀ t r : Bool,
      choose ((retry k conflict ⟨true,t,r⟩).map State.evidence) = !t := by
  rintro ⟨choose,h⟩
  have eq : (retry k conflict ⟨true,false,false⟩).map State.evidence =
      (retry k conflict ⟨true,true,true⟩).map State.evidence := by
    unfold retry tryLearning
    cases hear k conflict with
    | none => rfl
    | some s =>
      cases hg : s.ground with
      | none => simp [hg]
      | some _ =>
        cases hx : charge 1 s.account <;> simp [hg, experience, hx]
        all_goals rfl
  have e := (h false false).symm.trans ((congrArg choose eq).trans (h true true))
  contradiction

/-- Replacing the reference alone corrupts the old indication of access
loss. Keeping its comparison uses the same trial and calibration charges. -/
theorem movingTheReference :
    result calibrate inverted conflict conflict = some (true,4) ∧
    result reconcile inverted conflict conflict = some (false,3) := by
  unfold inverted
  rw [(twoSources Bool.not).2]
  decide

/-- When access loss persists, either initial reading works with any new
orientation. The initial losses and the trial loss are retained. -/
theorem recovered (f : Bool → Bool) (hf : Function.Injective f) (r t r' : Bool) :
    result reconcile (via (bySource 0 f)) ⟨true,true,r⟩ ⟨true,t,r'⟩ =
      some (!t, if t then 3 else 2) := by
  rw [(twoSources f).2]
  have h : f = id ∨ f = Bool.not := by
    have ne : f false ≠ f true := fun eq => Bool.noConfusion (hf eq)
    cases hx : f false <;> cases hy : f true
    · exact False.elim (ne (hx.trans hy.symm))
    · left; funext b; cases b <;> assumption
    · right; funext b; cases b <;> assumption
    · exact False.elim (ne (hx.trans hy.symm))
  rcases h with rfl | rfl <;> cases r <;> cases t <;> cases r' <;> decide

/-- The comparison of chunks standardizes the reference to false. Even
a stable reversed code then defeats an unadjusted overwrite. -/
theorem groupedLater :
    let k := byGrouping (Generative.AcquiredSegmentation.experienced 28)
    let before : Conditions := ⟨true,true,true⟩
    let after : Conditions := ⟨true,false,true⟩
    result keep straight before after = some (true,2) ∧
    result keep k before after = some (false,2) ∧
    result reconcile k before after = some (true,2) := by
  unfold straight
  rw [(twoSources Bool.not).1]
  have h : byGrouping (Generative.AcquiredSegmentation.experienced 28) =
      fun a t r => some [decode a r,decode t r,false] :=
    funext fun a => funext fun t => funext fun r => relative a t r
  rw [h]
  decide

/-- Attendance now works, yet no new attendance trial took place. -/
theorem oldClaimCanChange :
    result reconcile straight conflict ⟨false,true,false⟩ = some (false,3) ∧
    LearnedChoice.ok ⟨false,true,false⟩ .attendance := by
  unfold straight
  rw [(twoSources Bool.not).1, LearnedChoice.ok_attendance_iff]
  decide

#print axioms newExperience
#print axioms separatedByNewSamples
#print axioms firstSplit
#print axioms unpaired
#print axioms movingTheReference
#print axioms recovered
#print axioms groupedLater
#print axioms oldClaimCanChange

end Reconsider
