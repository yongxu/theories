import GoalFormationRevision
import LaterChoice

/-!
Run the archived episode through two more learning trials. Compare what a
successor can tell from the acquired goal and from the remaining observations.
The two protected claims, trial schedule, willingness and permissions are inputs.
-/

namespace LearnedChoice
open GoalFormationRevision LaterChoice

/-- A practice is admissible under `c` iff it protects every claim. -/
def ok (c : Conditions) (p : Practice) : Prop :=
  ∀ b, protects c p b

theorem ok_attendance_iff (c : Conditions) :
    ok c .attendance ↔ c.accessLoss = false := by
  constructor
  · intro h
    simpa [protects, perform] using h false
  · intro h b
    cases b <;> simp [protects, perform, h]

theorem ok_learning_iff (c : Conditions) :
    ok c .learning ↔ c.transitionLoss = false := by
  constructor
  · intro h
    simpa [protects, perform] using h true
  · intro h b
    cases b <;> simp [protects, perform, h]

/-- The original rule changes only where the assessment calls for it
and the change is authorized. Willingness to revise is supplied in both arms. -/
def handoff (authorized : Bool) (c : Conditions) : Option State := do
  let s ← revised c true
  let g ← s.ground
  if authorized && callsForRevision g then reform true s else some s

def twoTrials (c : Conditions) (s : State) : Option State :=
  experience c .learning s >>= experience c .learning

def earnedHistory (authorized : Bool) (c : Conditions) : Option State :=
  handoff authorized c >>= twoTrials c

/-- The final learned goal. Failure remains `none`. -/
def message (authorized : Bool) (c : Conditions) : Option Goal :=
  (earnedHistory authorized c).bind State.goal

/-- The acquired aim after two more trials. Neither branch fails. -/
theorem message_eq (authorized : Bool) (c : Conditions) :
    message authorized c =
      if authorized && c.accessLoss && !c.transitionLoss
      then some .learning
      else some .attendance := by
  cases authorized <;> cases c with
  | mk a t r => cases a <;> cases t <;> cases r <;> decide

private theorem canAdapt_iff_nested {M : Type} (q : Conditions → M) :
    CanAdapt q ok ↔
      ∀ i j, q i = q j → (∀ p, ok i p → ok j p) ∨ (∀ p, ok j p → ok i p) := by
  haveI : Nonempty Practice := ⟨.attendance⟩
  haveI : Finite Practice :=
    Finite.of_injective (fun p : Practice => decide (p = .attendance))
      (by intro a b; cases a <;> cases b <;> decide)
  exact adaptIffFiniteActions q ok

/-- Accurate reporting requires retaining exactly the distinctions made
by the two loss indicators. Other distinctions may be retained too. -/
theorem canReport_iff_losses {M : Type} (q : Conditions → M) :
    CanReport q ok ↔
      ∀ c₁ c₂ : Conditions, q c₁ = q c₂ →
        c₁.accessLoss = c₂.accessLoss ∧ c₁.transitionLoss = c₂.transitionLoss := by
  rw [reportIffEqual q ok]
  constructor
  · intro h c₁ c₂ hq
    have ha := (ok_attendance_iff c₁).symm.trans
      ((h c₁ c₂ hq .attendance).trans (ok_attendance_iff c₂))
    have hl := (ok_learning_iff c₁).symm.trans
      ((h c₁ c₂ hq .learning).trans (ok_learning_iff c₂))
    constructor
    · cases h1 : c₁.accessLoss <;> cases h2 : c₂.accessLoss <;> simp_all
    · cases h1 : c₁.transitionLoss <;> cases h2 : c₂.transitionLoss <;> simp_all
  · intro h c₁ c₂ hq p
    obtain ⟨ha, hl⟩ := h c₁ c₂ hq
    cases p
    · rw [ok_attendance_iff, ok_attendance_iff, ha]
    · rw [ok_learning_iff, ok_learning_iff, hl]

/-- One world only admits learning, the other only attendance. -/
theorem no_adapt_or_report_if_confounded {M : Type} (q : Conditions → M)
    (same : q ⟨true, false, false⟩ = q ⟨false, true, true⟩) :
    ¬ CanAdapt q ok ∧ ¬ CanReport q ok := by
  constructor
  · intro h
    rcases (canAdapt_iff_nested q).mp h _ _ same with h₁ | h₂
    · exact Bool.noConfusion ((ok_learning_iff _).mp (h₁ .learning ((ok_learning_iff _).mpr rfl)))
    · exact Bool.noConfusion ((ok_attendance_iff _).mp (h₂ .attendance ((ok_attendance_iff _).mpr rfl)))
  · intro h
    exact Bool.noConfusion ((canReport_iff_losses q).mp h _ _ same).1

/-- Admissibility alone. This test ignores cycle costs and places no
obligation on the caller when both practices violate a protected claim. -/
theorem canAdapt_message_iff (authorized : Bool) :
    CanAdapt (message authorized) ok ↔ authorized = true := by
  constructor
  · intro hAdapt
    cases authorized with
    | true => rfl
    | false =>
      exact False.elim ((no_adapt_or_report_if_confounded (message false) (by decide)).1 hAdapt)
  · rintro rfl
    rw [canAdapt_iff_nested]
    intro c₁ c₂ hEq
    rw [message_eq, message_eq] at hEq
    cases c₁ with
    | mk a₁ t₁ r₁ =>
      cases c₂ with
      | mk a₂ t₂ r₂ =>
        cases a₁ <;> cases t₁ <;> cases a₂ <;> cases t₂
        all_goals
          solve
          | simp at hEq
          | (left; intro p hp; cases p <;> simp_all [ok_attendance_iff, ok_learning_iff])
          | (right; intro p hp; cases p <;> simp_all [ok_attendance_iff, ok_learning_iff])

/-- The earned message never suffices for `CanReport`, even when authorized. -/
theorem not_canReport_message (authorized : Bool) :
    ¬ CanReport (message authorized) ok := by
  intro hRep
  have hSame : message authorized safe = message authorized conflict := by
    simp [message_eq, safe, conflict]
  have hLosses := (canReport_iff_losses (message authorized)).mp hRep safe conflict hSame
  cases hLosses.1

/-- The two further `.learning` experiences themselves incur two additional losses
whenever `c.transitionLoss = true`, regardless of authorization. -/
theorem further_learning_experiences_incur_harm (authorized : Bool) (c : Conditions)
    (ht : c.transitionLoss = true) :
    (earnedHistory authorized c).map State.losses =
      ((revised c true).map State.losses).map (· + 2) := by
  cases authorized <;> cases c with
  | mk a t r =>
    cases t
    · cases ht
    · cases a <;> cases r <;> decide

/-- The two signals alone still confound the same pair when the reference
is withheld. This says nothing about someone with the whole archive. -/
def signals (auth : Bool) (c : Conditions) :=
  (earnedHistory auth c).map fun s =>
    (s.evidence.attendanceSignal, s.evidence.learningSignal)

theorem unreferenced (auth : Bool) :
    ¬ CanAdapt (signals auth) ok ∧ ¬ CanReport (signals auth) ok :=
  no_adapt_or_report_if_confounded _ (by cases auth <;> decide)

/-- Decode `(accessLoss, transitionLoss)` solely from the two observed signals and
calibrated reference in `Evidence`, using `decode`. -/
def decodeLosses (e : Evidence) : Option (Bool × Bool) := do
  let sa ← e.attendanceSignal
  let sb ← e.learningSignal
  let ref ← e.reference
  pure (decode sa ref, decode sb ref)

/-- Read both harms from the final surviving evidence of `earnedHistory`. -/
def survivingLosses (authorized : Bool) (c : Conditions) :
    Option (Bool × Bool) :=
  (earnedHistory authorized c).bind (fun s => decodeLosses s.evidence)

/-- The old assessment has been cleared, yet the two harms can be read
from the surviving signals. The reference was obtained by calibration. -/
theorem finalEvidence (auth : Bool) (c : Conditions) :
    (earnedHistory auth c).map State.ground = some none ∧
    survivingLosses auth c = some (c.accessLoss, c.transitionLoss) := by
  cases auth <;> cases c with
  | mk a t r => cases a <;> cases t <;> cases r <;> decide

/-- The default is unreachable on these histories by `finalEvidence`. -/
def recoded (auth : Bool) (c : Conditions) : Bool × Bool :=
  (survivingLosses auth c).getD (false, false)

theorem canReport_recoded (auth : Bool) : CanReport (recoded auth) ok := by
  rw [canReport_iff_losses]
  intro i j h
  simp only [recoded, (finalEvidence auth i).2, (finalEvidence auth j).2, Option.getD_some] at h
  exact Prod.mk.inj h

/-- Old attendance feedback and new learning feedback no longer identify
a single formative rule. Decoding harm is a different question. -/
theorem mixedFeedback :
    (earnedHistory true harmful).map (fun s =>
      (s.evidence.attendanceFeedback, s.evidence.learningFeedback, interpret s.evidence,
       decodeLosses s.evidence)) = some (some 2, some 2, none, some (true, false)) := by decide

/-- No binary supplement to `message true` (even an arbitrary bit of `Conditions`)
achieves `CanReport`: `00` (`safe`), `01`, and `11` (`conflict`) share one fibre. -/
theorem no_binary_supplement_to_message_canReport
    (extra : Conditions → Bool) :
    ¬ CanReport (fun c => (message true c, extra c)) ok := by
  intro hRep
  have hLoss := (canReport_iff_losses _).mp hRep
  let c01 : Conditions := ⟨false, true, false⟩
  have h0 : message true safe = some .attendance := by decide
  have h1 : message true c01 = some .attendance := by decide
  have h2 : message true conflict = some .attendance := by decide
  cases e0 : extra safe <;> cases e1 : extra c01 <;> cases e2 : extra conflict
  all_goals first
    | (have h := hLoss _ _ (Prod.ext (h0.trans h1.symm) (e0.trans e1.symm));
       simp [safe, c01] at h)
    | (have h := hLoss _ _ (Prod.ext (h0.trans h2.symm) (e0.trans e2.symm));
       simp [safe, conflict] at h)
    | (have h := hLoss _ _ (Prod.ext (h1.trans h2.symm) (e1.trans e2.symm));
       simp [c01, conflict] at h)

#print axioms ok_attendance_iff
#print axioms ok_learning_iff
#print axioms message_eq
#print axioms canReport_iff_losses
#print axioms no_adapt_or_report_if_confounded
#print axioms canAdapt_message_iff
#print axioms not_canReport_message
#print axioms further_learning_experiences_incur_harm
#print axioms unreferenced
#print axioms finalEvidence
#print axioms canReport_recoded
#print axioms mixedFeedback
#print axioms no_binary_supplement_to_message_canReport

end LearnedChoice
