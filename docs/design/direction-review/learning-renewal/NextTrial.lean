import ReturnSignal

/-!
Reacquisition starts with one post-conflict learning trial (`firstTrial`) and
then decides, from that prefix alone, whether to add an attendance trial before
arbitrary later permissions. The first trial's loss reply suffices for
adaptation (choosing learning when reported unharmed and allowed, otherwise
attendance). Accurate reporting, even given the full observed archive and that
extra reply, holds if and only if the schedule adds the attendance trial on
every reachable prefix.
-/

namespace NextTrial

open GoalFormationRevision LearnedChoice LaterChoice Receipt Reconsider ReturnSignal

abbrev Prefix := Option (State × Bool)

abbrev Schedule := Prefix → Bool

def observe (again : Schedule) (c : Conditions) : Bool × Prefix :=
  let h := firstTrial c
  let both := again h
  (both, if both then h >>= addAttendance c else h)

def seen (again : Schedule) (c : Conditions) := (observe again c).2

def reply (h : Prefix) : Bool := (h.map Prod.snd).getD false

/-- The first post-conflict learning trial reports whether learning incurs a
transition loss. -/
theorem firstReply (c : Conditions) : reply (firstTrial c) = c.transitionLoss := by
  unfold reply firstTrial
  rw [show inverted = shared Bool.not from (twoSources Bool.not).2]
  cases c with | mk a t r => cases a <;> cases t <;> cases r <;> rfl

/-- Before any new attendance trial, the observed prefix is independent of
`accessLoss`. -/
theorem indistinguishable (a b t r : Bool) :
    firstTrial ⟨a,t,r⟩ = firstTrial ⟨b,t,r⟩ := by
  unfold firstTrial
  rw [show inverted = shared Bool.not from (twoSources Bool.not).2]
  cases a <;> cases b <;> cases t <;> cases r <;> rfl

/-- One bit suffices when only required to choose an admissible permitted
practice whenever one exists. Choose learning if reported unharmed and
permitted, else attendance. -/
theorem adaptation : CanAdapt (fun c => reply (firstTrial c)) LearnedChoice.ok := by
  classical
  intro permit
  refine ⟨fun b => if b = false ∧ permit .learning then .learning else .attendance, ?_⟩
  rintro c ⟨p, hp, hok⟩
  dsimp only
  rw [firstReply]
  by_cases h : c.transitionLoss = false ∧ permit .learning
  · rw [if_pos h]
    exact ⟨h.2, (ok_learning_iff c).mpr h.1⟩
  · rw [if_neg h]
    cases p with
    | attendance => exact ⟨hp, hok⟩
    | learning => exact False.elim (h ⟨(ok_learning_iff c).mp hok, hp⟩)

/-- Even with the full observed state and reply, reporting across arbitrary
later permissions holds iff the schedule adds the attendance trial after every
first-trial prefix. -/
theorem reportingIff (again : Schedule) :
    CanReport (seen again) LearnedChoice.ok ↔ ∀ c, again (firstTrial c) = true := by
  rw [canReport_iff_losses]
  constructor
  · intro hRep c
    cases c with
    | mk a t r =>
      cases h : again (firstTrial ⟨a,t,r⟩) with
      | true => rfl
      | false =>
        have hPre : firstTrial ⟨a,t,r⟩ = firstTrial ⟨!a,t,r⟩ := indistinguishable a (!a) t r
        have hSeen : seen again ⟨a,t,r⟩ = seen again ⟨!a,t,r⟩ := by
          simp [seen, observe, ← hPre, h]
        have hAcc := (hRep ⟨a,t,r⟩ ⟨!a,t,r⟩ hSeen).1
        cases a <;> cases hAcc
  · intro hAll c₁ c₂ hSeen
    have hNotice : notice c₁ = notice c₂ := by
      have h1 : seen again c₁ = trials c₁ c₁ := by simp [seen, observe, hAll c₁, trials]
      have h2 : seen again c₂ = trials c₂ c₂ := by simp [seen, observe, hAll c₂, trials]
      unfold notice
      rw [← h1, ← h2, hSeen]
    exact (canReport_iff_losses notice).mp oneReply c₁ c₂ hNotice

/-! ### A decision needed now when both practices are permitted -/

/-- Decisions to try again only read the state and reply after learning.
When attendance is skipped, the old warning is about the earlier encounter.
Its current truth is deliberately left untested. -/
def run (again : Schedule) (c : Conditions) : Option Timing.Step :=
  let (both, h) := observe again c
  h >>= reassess both >>= Timing.attempt c

def trialLosses (both : Bool) (c : Conditions) : Nat :=
  2 + c.transitionLoss.toNat + (if both then c.accessLoss.toNat else 0)

def choice (both : Bool) (c : Conditions) : Option Practice :=
  if both && !c.accessLoss then some .attendance
  else if c.transitionLoss then none else some .learning

/-- Read the actual operation and loss count from the archive. Skipping
attendance uses learning if its trial succeeded. Otherwise it stops. -/
theorem actual (again : Schedule) (c : Conditions) :
    (run again c).map outcome =
      some (choice (again (firstTrial c)) c, trialLosses (again (firstTrial c)) c) := by
  unfold run observe
  dsimp only
  cases h : again (firstTrial c)
  · unfold firstTrial
    rw [show inverted = shared Bool.not from (twoSources Bool.not).2]
    cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide
  · change (carryOut c c).map outcome = _
    rw [transfer]
    cases c with | mk a t r => cases a <;> cases t <;> rfl

/-- Act if a harmless practice exists, otherwise abstain. No operation
may add to the losses of the trials. Failed evaluations do not count. -/
def meets (again : Schedule) (c : Conditions) : Prop :=
  ((run again c).map outcome).map (fun h => (h.1.isSome,h.2)) =
    some (!(c.accessLoss && c.transitionLoss), trialLosses (again (firstTrial c)) c)

private theorem localIff (again : Schedule) (c : Conditions) :
    meets again c ↔
      (c.accessLoss = false → c.transitionLoss = true → again (firstTrial c) = true) := by
  unfold meets
  rw [actual]
  cases c with | mk a t r =>
    generalize again (firstTrial _) = b
    cases a <;> cases t <;> cases b <;> cases r <;> decide

/-- Even a free terminal response cannot tell attendance alone from
having no option, on the same full prefix after a harmful learning trial. -/
theorem noEarlyVerdict (r : Bool) :
    ¬ ∃ verdict : Prefix → Bool, ∀ a : Bool,
      verdict (firstTrial ⟨a,true,r⟩) = !a := by
  rintro ⟨verdict,h⟩
  have eq := h false
  rw [indistinguishable false true, h] at eq
  contradiction

/-- Exact requirement for this program, independently of signal orientation. -/
theorem needsMore (again : Schedule) :
    (∀ c, meets again c) ↔
      ∀ c, c.transitionLoss = true → again (firstTrial c) = true := by
  constructor
  · rintro h ⟨a,t,r⟩ ht
    rw [indistinguishable a false]
    exact (localIff _ _).mp (h ⟨false,t,r⟩) rfl ht
  · exact fun h c => (localIff _ _).mpr fun _ => h c

/-- Branching on the reply attains this lower bound. It does not meet
the stronger demand to answer any later withdrawal of permission. -/
theorem selective :
    (∀ c, meets reply c) ∧ ¬ CanReport (seen reply) LearnedChoice.ok := by
  constructor
  · exact (needsMore _).mpr fun c ht => (firstReply c).trans ht
  · intro h
    have bad := (reportingIff _).mp h safe
    rw [firstReply] at bad
    cases bad

/-- Omitting attendance avoids one loss when only learning is harmless. Even the entire
final state cannot tell that situation from both practices being harmless.
The early attendance warning in it is historical. -/
theorem savedTrial :
    (run reply harmful).map outcome = some (some .learning,2) ∧
    (run (fun _ => true) harmful).map outcome = some (some .learning,3) ∧
    run reply harmful = run reply safe := by
  rw [actual, actual, firstReply]
  refine ⟨rfl,rfl,?_⟩
  unfold run observe
  dsimp only
  rw [firstReply, firstReply]
  unfold firstTrial
  rw [show inverted = shared Bool.not from (twoSources Bool.not).2]
  rfl

#print axioms firstReply
#print axioms indistinguishable
#print axioms adaptation
#print axioms reportingIff
#print axioms actual
#print axioms noEarlyVerdict
#print axioms needsMore
#print axioms selective
#print axioms savedTrial

end NextTrial
