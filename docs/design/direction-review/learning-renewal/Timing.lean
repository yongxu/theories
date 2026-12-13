import LearnedChoice

/-!
A successor who can choose either practice still has to be able to start
it. The original program `operate` instead uses its retained goal. Compare
both without changing the initial conditions.
-/

namespace Timing
open GoalFormationRevision LaterChoice LearnedChoice

/-- Admissible `p` with a succeeding next `cycle` from `earnedHistory authorized c`. -/
def funded (authorized : Bool) (c : Conditions) (p : Practice) : Prop :=
  LearnedChoice.ok c p ∧
    ((earnedHistory authorized c).bind (fun s => cycle s.selector p s.account)).isSome = true

/-- Constant (uninformative) reading of `Conditions`. -/
def constRead : Conditions → Unit := fun _ => ()

/-- Authorized reform forecloses every later cycle on `accessLoss ∧ ¬transitionLoss`. -/
theorem funded_true_iff (c : Conditions) (p : Practice) :
    funded true c p ↔
      LearnedChoice.ok c p ∧ ¬ (c.accessLoss = true ∧ c.transitionLoss = false) :=
  and_congr_right fun _ => by
    cases c with | mk a t r => cases a <;> cases t <;> cases r <;> cases p <;> decide

/-- Without reform, every earned history retains enough work for a cycle. -/
theorem funded_false_iff (c : Conditions) (p : Practice) :
    funded false c p ↔ LearnedChoice.ok c p :=
  ⟨And.left, fun h => ⟨h, by
    cases c with | mk a t r => cases a <;> cases t <;> cases r <;> cases p <;> decide⟩⟩

/-- With authorization and both trials, pick attendance whenever permitted.
The history where only learning was safe no longer constrains this rule. -/
theorem canAdapt_constRead_funded_true : CanAdapt constRead (funded true) := by
  intro permit
  classical
  refine ⟨fun _ => if permit .attendance then .attendance else .learning, fun c ⟨p, hp, hf⟩ => ?_⟩
  by_cases ha : permit .attendance
  · rw [if_pos ha]
    obtain ⟨hok, hnot⟩ := (funded_true_iff c p).mp hf
    refine ⟨ha, (funded_true_iff c .attendance).mpr ?_⟩
    cases c with | mk a t r =>
      cases a <;> cases t <;> cases p <;> simp_all [ok_attendance_iff, ok_learning_iff]
  · rw [if_neg ha]
    cases p
    · exact False.elim (ha hp)
    · exact ⟨hp, hf⟩

/-- Without authorization, the constant read cannot answer `CanAdapt` for `funded false`. -/
theorem not_canAdapt_constRead_funded_false : ¬ CanAdapt constRead (funded false) := by
  rw [show funded false = LearnedChoice.ok from
    funext fun c => funext fun p => propext (funded_false_iff c p)]
  exact (no_adapt_or_report_if_confounded constRead rfl).1

/-- `CanReport` from a constant read remains impossible under `funded`. -/
theorem not_canReport_constRead_funded (authorized : Bool) :
    ¬ CanReport constRead (funded authorized) := by
  intro hRep
  have hEq := (reportIffEqual constRead (funded authorized)).mp hRep safe conflict rfl .attendance
  have hSafe : funded authorized safe .attendance := by
    cases authorized
    · exact (funded_false_iff safe .attendance).mpr ((ok_attendance_iff safe).mpr rfl)
    · exact (funded_true_iff safe .attendance).mpr ⟨(ok_attendance_iff safe).mpr rfl, by decide⟩
  exact Bool.noConfusion ((ok_attendance_iff conflict).mp (hEq.mp hSafe).1)

/-- The loss is measured on the very same history at `harmful`. -/
theorem foreclosure_at_harmful :
    funded false harmful .learning ∧ ¬ ∃ p, funded true harmful p :=
  ⟨(funded_false_iff harmful .learning).mpr ((ok_learning_iff harmful).mpr rfl),
   fun ⟨p, hp⟩ => ((funded_true_iff harmful p).mp hp).2 ⟨rfl, rfl⟩⟩

/-- Both branches run the two extra trials. Even perfect information
cannot restore the opportunity lost under this schedule. -/
theorem lostOpportunity {M : Type} (read : Conditions → M) :
    ¬ CanCarry read (funded false) id (funded true) := by
  intro h
  obtain ⟨p, _, hp⟩ := singletonLoss h foreclosure_at_harmful.1
  exact foreclosure_at_harmful.2 ⟨p, hp⟩

/-- Timing control on `harmful` using actual archive `operate`/`operateMany`. -/
theorem timing_control_harmful :
    earnedHistory true harmful =
      (completed harmful >>= experience harmful .learning >>= experience harmful .learning) ∧
    (completed harmful).map State.losses = some 1 ∧
    (completed harmful >>= operateMany harmful 5).map State.losses = some 1 ∧
    (earnedHistory true harmful).map (fun s => (s.account, s.losses)) =
      some (⟨1,8,9⟩, 1) ∧
    charge 2 ⟨1,8,9⟩ = none ∧
    (earnedHistory true harmful >>= operate harmful) = none ∧
    (earnedHistory false harmful).map State.losses = some 1 ∧
    (earnedHistory false harmful >>= operate harmful).map State.losses = some 2 :=
  ⟨by decide, revision_preserves_formation_and_losses.2.1,
   continued_practice_preserves_actual_consequences.2.1, by decide, by decide, by decide,
   by decide, by decide⟩

/-! Testing a change of timing. Both practices remain permitted. A caller
can withhold action but cannot replace the learned aim. -/

inductive Step where
  | abstained (state : State)
  | acted (state : State)

def Step.losses : Step → Nat
  | .abstained s | .acted s => s.losses

def Step.actedNow : Step → Bool
  | .abstained _ => false
  | .acted _ => true

/-- The caller sees the retained goal and calibrated signals. Only the
actual operation uses the hidden conditions. Failure stays distinct from abstention. -/
def attempt (c : Conditions) (s : State) : Option Step := do
  let g ← s.goal
  let (a,t) ← decodeLosses s.evidence
  let harm := match meansFor g with
    | .attendance => a
    | .learning => t
  if harm then pure (.abstained s) else (operate c s).map Step.acted

/-- The supplied timing rule sees evidence available *before* the extra trials. -/
def follow (again : Evidence → Bool) (auth : Bool) (c : Conditions) : Option Step := do
  let s ← handoff auth c
  let t ← if again s.evidence then twoTrials c s else some s
  attempt c t

/-- Both practices remain permitted. The one-step requirement includes
any harm due to repeated trials, a missed operation or a failed attempt. -/
def succeeds (auth : Bool) (c : Conditions) (out : Option Step) : Prop :=
  out.isSome = true ∧ out.map Step.losses = (handoff auth c).map State.losses ∧
  (out.map Step.actedNow = some true ↔ ∃ p, ok c p)

private theorem exists_ok_iff (c : Conditions) :
    (∃ p, ok c p) ↔ c.accessLoss = false ∨ c.transitionLoss = false :=
  ⟨fun ⟨p, hp⟩ => by cases p <;> simp_all [ok_attendance_iff, ok_learning_iff],
   fun h => h.elim (fun ha => ⟨.attendance, (ok_attendance_iff c).mpr ha⟩)
                   (fun ht => ⟨.learning, (ok_learning_iff c).mpr ht⟩)⟩

private theorem fixed (b auth : Bool) (c : Conditions) :
    succeeds auth c (follow (fun _ => b) auth c) ↔
      (b = true → c.accessLoss = false ∧ c.transitionLoss = false) := by
  unfold succeeds
  rw [exists_ok_iff]
  cases auth <;> cases b <;> cases c with
  | mk a t r => cases a <;> cases t <;> cases r <;> decide

/-- When attendance alone causes harm, two trials cause avoidable abstention
without reform and a failed start with reform. Harm from learning counts even
if the next operation is harmless. -/
theorem timingIff (again : Evidence → Bool) (auth : Bool) (c : Conditions) :
    succeeds auth c (follow again auth c) ↔
      ∀ s, handoff auth c = some s → again s.evidence = true →
        c.accessLoss = false ∧ c.transitionLoss = false := by
  have completed : (handoff auth c).isSome = true := by
    cases auth <;> cases c with
    | mk a t r => cases a <;> cases t <;> cases r <;> decide
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp completed
  simpa [follow, hs] using fixed (again s.evidence) auth c

/-- Taking both trials exactly when supported by the two readings attains
that bound. Simply skipping them always works for this one-step criterion too. -/
def allowTrials (e : Evidence) := decodeLosses e == some (false, false)

theorem attainable (auth : Bool) (c : Conditions) :
    (handoff auth c).map (fun s => allowTrials s.evidence) =
       some (!c.accessLoss && !c.transitionLoss) ∧
    succeeds auth c (follow allowTrials auth c) ∧
    succeeds auth c (follow (fun _ => false) auth c) := by
  have hit : (handoff auth c).map (fun s => allowTrials s.evidence) =
       some (!c.accessLoss && !c.transitionLoss) := by
    cases auth <;> cases c with
    | mk a t r => cases a <;> cases t <;> cases r <;> decide
  refine ⟨hit, (timingIff ..).mpr ?_, (fixed ..).mpr (by simp)⟩
  intro s hs allow
  simpa [hs, allow] using hit.symm

/-! A single handoff before the trials. The question may be asked later.
For practice selection, the practice menu may change. For reporting on
timing, only the timing menu may change and both practices remain allowed. -/

/-- Repeating (`true`) or skipping (`false`) the two trials succeeds on the guarded step. -/
def timely (auth : Bool) (c : Conditions) (b : Bool) : Prop :=
  succeeds auth c (follow (fun _ => b) auth c)

/-- Single bit reading `allowTrials` from the actual `handoff auth c` state. -/
def handoffAllow (auth : Bool) (c : Conditions) : Bool :=
  ((handoff auth c).map fun s => allowTrials s.evidence).getD false

/-- Single bit reading whether the actual `handoff auth c` goal is `.learning`. -/
def handoffGoalBit (auth : Bool) (c : Conditions) : Bool :=
  ((handoff auth c).bind State.goal) == some .learning

/-- Three messages. Here `none` is a letter saying trials can be repeated.
The default after a missing handoff is unreachable by `attainable`. -/
def handoffThree (auth : Bool) (c : Conditions) : Option Bool :=
  ((handoff auth c).map fun s =>
    if allowTrials s.evidence then none else some (s.goal == some .learning)).getD (some false)

private theorem timely_iff (auth : Bool) (c : Conditions) (b : Bool) :
    timely auth c b ↔ (b = true → handoffAllow auth c = true) := by
  have hAtt := (attainable auth c).1
  cases h : handoff auth c with
  | none => simp [h] at hAtt
  | some s =>
    simp [h] at hAtt
    simp [timely, timingIff, h, handoffAllow, hAtt]

/-- Reporting timing admissibility holds iff equal readings force equal `handoffAllow` bits. -/
theorem canReport_timely_iff {M : Type} (auth : Bool) (read : Conditions → M) :
    CanReport read (timely auth) ↔
      ∀ c₁ c₂, read c₁ = read c₂ → handoffAllow auth c₁ = handoffAllow auth c₂ := by
  rw [reportIffEqual]
  refine ⟨fun h c₁ c₂ hEq => ?_, fun h c₁ c₂ hEq b => by simp [timely_iff, h c₁ c₂ hEq]⟩
  have := (timely_iff auth c₁ true).symm.trans ((h c₁ c₂ hEq true).trans (timely_iff auth c₂ true))
  cases h1 : handoffAllow auth c₁ <;> cases h2 : handoffAllow auth c₂ <;> simp_all

/-- The revised goal alone suffices for choosing a protected practice when possible. -/
theorem canAdapt_handoffGoalBit (auth : Bool) : CanAdapt (handoffGoalBit auth) ok := by
  have hMsg (c : Conditions) : message true c =
      if handoffGoalBit auth c then some .learning else some .attendance := by
    cases auth <;> cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide
  intro permit
  obtain ⟨f, hf⟩ := (canAdapt_message_iff true).mpr rfl permit
  exact ⟨fun b => f (if b then some .learning else some .attendance), fun c hc => by
    simpa [hMsg c] using hf c hc⟩

/-- Three distinct letters are necessary for the two uses together,
even if the encoder is given the hidden conditions themselves. -/
theorem jointSeparates {M : Type} (auth : Bool) (q : Conditions → M)
    (hAdapt : CanAdapt q ok) (hRep : CanReport q (timely auth)) :
    q safe ≠ q harmful ∧ q safe ≠ q ⟨false, true, true⟩ ∧
      q harmful ≠ q ⟨false, true, true⟩ := by
  have hAllow := (canReport_timely_iff auth q).mp hRep
  have hSH : q safe ≠ q harmful := fun h => by
    simpa [handoffAllow, (attainable auth _).1, safe, harmful] using hAllow safe harmful h
  have hS01 : q safe ≠ q ⟨false, true, true⟩ := fun h => by
    simpa [handoffAllow, (attainable auth _).1, safe] using hAllow safe ⟨false, true, true⟩ h
  have hH01 : q harmful ≠ q ⟨false, true, true⟩ := fun h =>
    (no_adapt_or_report_if_confounded q h).1 hAdapt
  exact ⟨hSH, hS01, hH01⟩

/-- Three letters suffice for either authorization. They still conflate
the case where only attendance is safe with the one where neither is safe. -/
theorem handoffThree_joint (auth : Bool) :
    CanAdapt (handoffThree auth) ok ∧
    CanReport (handoffThree auth) (timely auth) ∧
    ¬ CanReport (handoffThree auth) ok := by
  refine ⟨?_, ?_, ?_⟩
  · have hGoal (c : Conditions) : handoffGoalBit auth c = (handoffThree auth c).getD false := by
      cases auth <;> cases c with | mk a t r => cases a <;> cases t <;> cases r <;> decide
    intro permit
    obtain ⟨f, hf⟩ := canAdapt_handoffGoalBit auth permit
    exact ⟨fun m => f (m.getD false), fun c hc => by simpa [hGoal c] using hf c hc⟩
  · refine (canReport_timely_iff auth (handoffThree auth)).mpr fun c₁ c₂ hEq => ?_
    have hIsNone (c : Conditions) : (handoffThree auth c).isNone = handoffAllow auth c := by
      unfold handoffThree handoffAllow
      cases handoff auth c with
      | none => rfl
      | some s => dsimp; cases allowTrials s.evidence <;> rfl
    rw [← hIsNone c₁, ← hIsNone c₂, hEq]
  · intro hRep
    have hSame : handoffThree auth ⟨false, true, false⟩ = handoffThree auth conflict := by
      cases auth <;> decide
    simpa [conflict] using ((canReport_iff_losses (handoffThree auth)).mp hRep _ _ hSame).1

#print axioms funded_true_iff
#print axioms funded_false_iff
#print axioms canAdapt_constRead_funded_true
#print axioms not_canAdapt_constRead_funded_false
#print axioms not_canReport_constRead_funded
#print axioms foreclosure_at_harmful
#print axioms lostOpportunity
#print axioms timing_control_harmful
#print axioms timingIff
#print axioms attainable
#print axioms canReport_timely_iff
#print axioms canAdapt_handoffGoalBit
#print axioms jointSeparates
#print axioms handoffThree_joint

end Timing
