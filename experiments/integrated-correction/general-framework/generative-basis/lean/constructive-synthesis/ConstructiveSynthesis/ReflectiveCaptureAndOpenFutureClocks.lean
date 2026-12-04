import ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory

/-!
# Reflective Competing Clocks Iff Law (`ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks`)

Split Section 3 (`CompetingClocks`) of `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`.
-/

namespace ConstructiveSynthesis.ReflectiveCapture

open Becoming Generative

universe u v w z

/-! ## Section 3: Sharp Reflective Competing Clocks Iff Law -/

section CompetingClocks

/-- Constructive `Bool` test for `a ≤ b` (`0` axioms). -/
def natLeBool (a b : Nat) : Bool :=
  match Nat.decLe a b with
  | isTrue _ => true
  | isFalse _ => false

/-- Constructive `Bool` test for `a < b` (`0` axioms). -/
def natLtBool (a b : Nat) : Bool :=
  match Nat.decLt a b with
  | isTrue _ => true
  | isFalse _ => false

theorem natLeBool_eq_true {a b : Nat} (h : a ≤ b) : natLeBool a b = true := by
  unfold natLeBool
  cases Nat.decLe a b with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem natLeBool_eq_false {a b : Nat} (h : ¬ a ≤ b) : natLeBool a b = false := by
  unfold natLeBool
  cases Nat.decLe a b with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem natLtBool_eq_true {a b : Nat} (h : a < b) : natLtBool a b = true := by
  unfold natLtBool
  cases Nat.decLt a b with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem natLtBool_eq_false {a b : Nat} (h : ¬ a < b) : natLtBool a b = false := by
  unfold natLtBool
  cases Nat.decLt a b with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem of_natLtBool_eq_true {a b : Nat} (h : natLtBool a b = true) : a < b := by
  unfold natLtBool at h
  cases hdec : Nat.decLt a b with
  | isTrue ht => exact ht
  | isFalse _ =>
    rw [hdec] at h
    exact Bool.noConfusion h

/-- `0`-axiom `min` order helpers on `Nat`. -/
theorem nat_min_le_left (a b : Nat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact Nat.le_refl a
  | isFalse h =>
    rw [if_neg h]
    exact Nat.le_of_lt (Nat.gt_of_not_le h)

theorem nat_min_le_right (a b : Nat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact h
  | isFalse h =>
    rw [if_neg h]
    exact Nat.le_refl b

theorem nat_lt_min_of_lt {x a b : Nat} (ha : x < a) (hb : x < b) : x < min a b := by
  change x < (if a ≤ b then a else b)
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact ha
  | isFalse h =>
    rw [if_neg h]
    exact hb

/-- Parameters of a reflective competing-clocks race: two unavoidable sequential action delays
(`τ_detect`, `τ_switch`) racing three irreversible failure clocks (`τ_deplete`, `τ_lockout`,
`τ_self_blind`). -/
structure CompetingClocks where
  τ_detect : Nat
  τ_switch : Nat
  τ_deplete : Nat
  τ_lockout : Nat
  τ_self_blind : Nat

/-- Effective irreversible deadline: `min τ_deplete (min τ_lockout τ_self_blind)`. -/
def CompetingClocks.deadline (C : CompetingClocks) : Nat :=
  min C.τ_deplete (min C.τ_lockout C.τ_self_blind)

/-- One concrete disturbance realization of the race environment: `draining = false` is a benign
nominal regime (no anomaly ever arises); `draining = true` is a draining/capturing regime whose
signal is masked until `revealDelay`, whose switch takes `execDelay` steps, and whose three
irreversible clocks strike at `depleteAt`, `lockoutAt`, `blindAt`. -/
structure RaceEnv where
  draining : Bool
  revealDelay : Nat
  execDelay : Nat
  depleteAt : Nat
  lockoutAt : Nat
  blindAt : Nat

/-- Admissible disturbance family bounded by the clock parameters `C`. -/
def AdmissibleEnv (C : CompetingClocks) (E : RaceEnv) : Prop :=
  E.revealDelay ≤ C.τ_detect ∧
    E.execDelay ≤ C.τ_switch ∧
    C.τ_deplete ≤ E.depleteAt ∧
    C.τ_lockout ≤ E.lockoutAt ∧
    C.τ_self_blind ≤ E.blindAt

/-- Worst-case draining realization hitting every delay upper bound and every deadline lower bound. -/
def worstDrainingEnv (C : CompetingClocks) : RaceEnv where
  draining := true
  revealDelay := C.τ_detect
  execDelay := C.τ_switch
  depleteAt := C.τ_deplete
  lockoutAt := C.τ_lockout
  blindAt := C.τ_self_blind

/-- Benign nominal twin of an environment `E` (identical parameters except `draining = false`). -/
def nominalTwin (E : RaceEnv) : RaceEnv where
  draining := false
  revealDelay := E.revealDelay
  execDelay := E.execDelay
  depleteAt := E.depleteAt
  lockoutAt := E.lockoutAt
  blindAt := E.blindAt

theorem worstDrainingEnv_admissible (C : CompetingClocks) :
    AdmissibleEnv C (worstDrainingEnv C) :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem nominalTwin_admissible {C : CompetingClocks} {E : RaceEnv} (hAdm : AdmissibleEnv C E) :
    AdmissibleEnv C (nominalTwin E) :=
  hAdm

/-- Instantaneous observation emitted at step `t`: anomalous signal is visible iff the regime is
draining, `revealDelay ≤ t`, and self-blinding has not yet closed (`t < blindAt`). -/
def obsAt (E : RaceEnv) (t : Nat) : Bool :=
  E.draining && natLeBool E.revealDelay t && natLtBool t E.blindAt

/-- Causal observation prefix up to and including step `t` (most recent observation at head). -/
def obsHist (E : RaceEnv) : Nat → List Bool
  | 0 => [obsAt E 0]
  | t + 1 => obsAt E (t + 1) :: obsHist E t

/-- A causal switching policy inspects only the observation prefix up to the current step `t`. -/
abbrev CausalPolicy := List Bool → Bool

/-- Operational phase of the switching actuator. -/
inductive SwitchPhase where
  | idle : SwitchPhase
  | switching (elapsed : Nat) : SwitchPhase
  | switched : SwitchPhase

/-- Operational step-by-step state of the reflective competing-clocks run at time `t`. -/
structure RaceState where
  time : Nat
  alive : Bool
  unlocked : Bool
  unblinded : Bool
  phase : SwitchPhase

/-- Actuator phase transition when triggered from `.idle` at step `t`. -/
def triggerPhase (E : RaceEnv) (π : CausalPolicy) (t : Nat) : SwitchPhase :=
  if π (obsHist E t) && natLtBool t E.lockoutAt && natLtBool t E.depleteAt then
    match E.execDelay with
    | 0 => .switched
    | _ + 1 => .switching 0
  else
    .idle

/-- One-step phase transition helper from phase `ph` at step `t` into step `t + 1`. -/
def stepPhase (E : RaceEnv) (π : CausalPolicy) (t : Nat) : SwitchPhase → SwitchPhase
  | .switched => .switched
  | .switching k =>
    match Nat.decLe E.execDelay (k + 1) with
    | isTrue _ => .switched
    | isFalse _ => .switching (k + 1)
  | .idle => triggerPhase E π (t + 1)

/-- Step-by-step actuator phase along `(E, π)`. -/
def phaseAt (E : RaceEnv) (π : CausalPolicy) : Nat → SwitchPhase
  | 0 => triggerPhase E π 0
  | t + 1 => stepPhase E π t (phaseAt E π t)

theorem phaseAt_succ (E : RaceEnv) (π : CausalPolicy) (t : Nat) :
    phaseAt E π (t + 1) = stepPhase E π t (phaseAt E π t) := rfl

theorem stepPhase_switched (E : RaceEnv) (π : CausalPolicy) (t : Nat) :
    stepPhase E π t .switched = .switched := rfl

theorem stepPhase_switching (E : RaceEnv) (π : CausalPolicy) (t k : Nat) :
    stepPhase E π t (.switching k) =
      match Nat.decLe E.execDelay (k + 1) with
      | isTrue _ => .switched
      | isFalse _ => .switching (k + 1) := rfl

theorem stepPhase_idle (E : RaceEnv) (π : CausalPolicy) (t : Nat) :
    stepPhase E π t .idle = triggerPhase E π (t + 1) := rfl

/-- Full operational run state at step `t`: substrate alive (`t < depleteAt`), capture unlocked
(`t < lockoutAt`), observer unblinded (`t < blindAt`), and actuator phase `phaseAt E π t`.
Tie priority is explicit: at `t = deadline`, survival/unlock/unblind is ALREADY `false`. -/
def raceStateAt (E : RaceEnv) (π : CausalPolicy) (t : Nat) : RaceState where
  time := t
  alive := natLtBool t E.depleteAt
  unlocked := natLtBool t E.lockoutAt
  unblinded := natLtBool t E.blindAt
  phase := phaseAt E π t

/-- Independent operational escape predicate on one run: there exists a completion time `t_done`
at which switching has completed AND at every step `t ≤ t_done` the system remained alive,
unlocked, and unblinded. -/
def EscapesRun (E : RaceEnv) (π : CausalPolicy) : Prop :=
  ∃ t_done : Nat,
    (raceStateAt E π t_done).phase = .switched ∧
      ∀ t, t ≤ t_done →
        (raceStateAt E π t).alive = true ∧
          (raceStateAt E π t).unlocked = true ∧
          (raceStateAt E π t).unblinded = true

/-- Nominal soundness: on every admissible benign environment (`draining = false`), the causal
policy never issues a false switch trigger. -/
def NominalSound (C : CompetingClocks) (π : CausalPolicy) : Prop :=
  ∀ E, AdmissibleEnv C E → E.draining = false → ∀ t, π (obsHist E t) = false

/-- Escape across the entire admissible disturbance family under nominal soundness. -/
def EscapesEveryDisturbance (C : CompetingClocks) (π : CausalPolicy) : Prop :=
  NominalSound C π ∧ ∀ E, AdmissibleEnv C E → E.draining = true → EscapesRun E π

theorem obsAt_nominal (E : RaceEnv) (t : Nat) : obsAt (nominalTwin E) t = false := rfl

theorem obsAt_before_reveal {E : RaceEnv} {t : Nat} (hlt : t < E.revealDelay) :
    obsAt E t = false := by
  unfold obsAt
  rw [natLeBool_eq_false (Nat.not_le_of_gt hlt)]
  cases E.draining <;> rfl

/-- Before `E.revealDelay`, the causal observation history of `E` is identical to its nominal twin. -/
theorem obsHist_eq_nominal_before_reveal (E : RaceEnv) :
    ∀ t, t < E.revealDelay → obsHist E t = obsHist (nominalTwin E) t
  | 0, hlt => by
    unfold obsHist
    rw [obsAt_before_reveal hlt, obsAt_nominal]
  | t + 1, hlt => by
    unfold obsHist
    rw [obsAt_before_reveal hlt, obsAt_nominal,
      obsHist_eq_nominal_before_reveal E t (Nat.lt_of_succ_lt hlt)]

/-- Under nominal soundness, no causal policy can leave `.idle` before `E.revealDelay`. -/
theorem phaseAt_idle_before_reveal {C : CompetingClocks} {E : RaceEnv} {π : CausalPolicy}
    (hAdm : AdmissibleEnv C E) (hSound : NominalSound C π) :
    ∀ t, t < E.revealDelay → phaseAt E π t = .idle
  | 0, hlt => by
    unfold phaseAt triggerPhase
    have hEq := obsHist_eq_nominal_before_reveal E 0 hlt
    have hFalse : π (obsHist E 0) = false :=
      (congrArg π hEq).trans (hSound (nominalTwin E) (nominalTwin_admissible hAdm) rfl 0)
    rw [hFalse]
    rfl
  | t + 1, hlt => by
    have ih := phaseAt_idle_before_reveal hAdm hSound t (Nat.lt_of_succ_lt hlt)
    rw [phaseAt_succ, ih, stepPhase_idle]
    unfold triggerPhase
    have hEq := obsHist_eq_nominal_before_reveal E (t + 1) hlt
    have hFalse : π (obsHist E (t + 1)) = false :=
      (congrArg π hEq).trans (hSound (nominalTwin E) (nominalTwin_admissible hAdm) rfl (t + 1))
    rw [hFalse]
    rfl

/-- Causal step-by-step lower-bound invariant on switch completion time. -/
theorem causal_phase_lower_bound {C : CompetingClocks} {E : RaceEnv} {π : CausalPolicy}
    (hAdm : AdmissibleEnv C E) (hSound : NominalSound C π) :
    ∀ t, (∀ k, phaseAt E π t = .switching k → E.revealDelay + k ≤ t) ∧
      (phaseAt E π t = .switched → E.revealDelay + E.execDelay ≤ t)
  | 0 => by
    cases Nat.eq_zero_or_pos E.revealDelay with
    | inr hpos =>
      have hidle := phaseAt_idle_before_reveal hAdm hSound 0 hpos
      refine ⟨fun k hk => ?_, fun hs => ?_⟩
      · rw [hidle] at hk
        exact SwitchPhase.noConfusion hk
      · rw [hidle] at hs
        exact SwitchPhase.noConfusion hs
    | inl hzero =>
      refine ⟨fun k hk => ?_, fun hs => ?_⟩
      · unfold phaseAt triggerPhase at hk
        cases hcond : π (obsHist E 0) && natLtBool 0 E.lockoutAt && natLtBool 0 E.depleteAt with
        | false =>
          rw [hcond] at hk
          exact SwitchPhase.noConfusion hk
        | true =>
          rw [hcond] at hk
          cases hd : E.execDelay with
          | zero =>
            rw [hd] at hk
            exact SwitchPhase.noConfusion hk
          | succ _ =>
            rw [hd] at hk
            cases hk
            rw [hzero]
            exact Nat.le_refl 0
      · unfold phaseAt triggerPhase at hs
        cases hcond : π (obsHist E 0) && natLtBool 0 E.lockoutAt && natLtBool 0 E.depleteAt with
        | false =>
          rw [hcond] at hs
          exact SwitchPhase.noConfusion hs
        | true =>
          rw [hcond] at hs
          cases hd : E.execDelay with
          | zero =>
            rw [hzero]
            exact Nat.le_refl 0
          | succ _ =>
            rw [hd] at hs
            exact SwitchPhase.noConfusion hs
  | t + 1 => by
    have ih := causal_phase_lower_bound hAdm hSound t
    cases hp : phaseAt E π t with
    | switched =>
      have hdone : E.revealDelay + E.execDelay ≤ t := ih.2 hp
      refine ⟨fun k hk => ?_, fun _ => Nat.le_succ_of_le hdone⟩
      rw [phaseAt_succ, hp] at hk
      exact SwitchPhase.noConfusion hk
    | switching k =>
      have hsw : E.revealDelay + k ≤ t := ih.1 k hp
      refine ⟨fun k' hk' => ?_, fun hs => ?_⟩
      · rw [phaseAt_succ, hp, stepPhase_switching] at hk'
        cases hdec : Nat.decLe E.execDelay (k + 1) with
        | isTrue _ =>
          rw [hdec] at hk'
          exact SwitchPhase.noConfusion hk'
        | isFalse _ =>
          rw [hdec] at hk'
          cases hk'
          exact Nat.succ_le_succ hsw
      · rw [phaseAt_succ, hp, stepPhase_switching] at hs
        cases hdec : Nat.decLe E.execDelay (k + 1) with
        | isTrue hle =>
          exact Nat.le_trans (Nat.add_le_add_left hle E.revealDelay) (Nat.succ_le_succ hsw)
        | isFalse _ =>
          rw [hdec] at hs
          exact SwitchPhase.noConfusion hs
    | idle =>
      cases Nat.lt_or_ge (t + 1) E.revealDelay with
      | inl hlt =>
        have hidle := phaseAt_idle_before_reveal hAdm hSound (t + 1) hlt
        refine ⟨fun k hk => ?_, fun hs => ?_⟩
        · rw [hidle] at hk
          exact SwitchPhase.noConfusion hk
        · rw [hidle] at hs
          exact SwitchPhase.noConfusion hs
      | inr hge =>
        refine ⟨fun k hk => ?_, fun hs => ?_⟩
        · rw [phaseAt_succ, hp] at hk
          change triggerPhase E π (t + 1) = .switching k at hk
          unfold triggerPhase at hk
          cases hcond :
              π (obsHist E (t + 1)) && natLtBool (t + 1) E.lockoutAt && natLtBool (t + 1) E.depleteAt with
          | false =>
            rw [hcond] at hk
            exact SwitchPhase.noConfusion hk
          | true =>
            rw [hcond] at hk
            cases hd : E.execDelay with
            | zero =>
              rw [hd] at hk
              exact SwitchPhase.noConfusion hk
            | succ _ =>
              rw [hd] at hk
              cases hk
              exact (Nat.add_zero E.revealDelay).symm ▸ hge
        · rw [phaseAt_succ, hp] at hs
          change triggerPhase E π (t + 1) = .switched at hs
          unfold triggerPhase at hs
          cases hcond :
              π (obsHist E (t + 1)) && natLtBool (t + 1) E.lockoutAt && natLtBool (t + 1) E.depleteAt with
          | false =>
            rw [hcond] at hs
            exact SwitchPhase.noConfusion hs
          | true =>
            rw [hcond] at hs
            cases hd : E.execDelay with
            | zero =>
              exact (Nat.add_zero E.revealDelay).symm ▸ hge
            | succ _ =>
              rw [hd] at hs
              exact SwitchPhase.noConfusion hs

/-- **Canonical earliest-trigger causal policy:** triggers as soon as the latest causal
observation reveals an anomaly. -/
def earliestCausalPolicy : CausalPolicy
  | [] => false
  | b :: _ => b

theorem earliestCausalPolicy_sound (C : CompetingClocks) :
    NominalSound C earliestCausalPolicy := by
  intro E _ hNom t
  cases t with
  | zero =>
    change (E.draining && natLeBool E.revealDelay 0 && natLtBool 0 E.blindAt) = false
    rw [hNom]
    rfl
  | succ t =>
    change (E.draining && natLeBool E.revealDelay (t + 1) && natLtBool (t + 1) E.blindAt) = false
    rw [hNom]
    rfl

/-- Exact phase attained by `earliestCausalPolicy` at `t = E.revealDelay`. -/
theorem earliest_at_reveal {C : CompetingClocks} {E : RaceEnv}
    (hAdm : AdmissibleEnv C E) (hDrain : E.draining = true)
    (hLtDeplete : E.revealDelay < E.depleteAt)
    (hLtLockout : E.revealDelay < E.lockoutAt)
    (hLtBlind : E.revealDelay < E.blindAt) :
    phaseAt E earliestCausalPolicy E.revealDelay =
      match E.execDelay with
      | 0 => .switched
      | _ + 1 => .switching 0 := by
  have hTrig : triggerPhase E earliestCausalPolicy E.revealDelay =
      match E.execDelay with
      | 0 => .switched
      | _ + 1 => .switching 0 := by
    unfold triggerPhase
    have hPi : earliestCausalPolicy (obsHist E E.revealDelay) = true := by
      cases hr : E.revealDelay with
      | zero =>
        change (E.draining && natLeBool E.revealDelay 0 && natLtBool 0 E.blindAt) = true
        rw [hDrain, hr, natLeBool_eq_true (Nat.le_refl 0), natLtBool_eq_true (hr ▸ hLtBlind)]
        rfl
      | succ r' =>
        change (E.draining && natLeBool E.revealDelay (r' + 1) && natLtBool (r' + 1) E.blindAt) = true
        rw [hDrain, hr, natLeBool_eq_true (Nat.le_refl _), natLtBool_eq_true (hr ▸ hLtBlind)]
        rfl
    rw [hPi, natLtBool_eq_true hLtLockout, natLtBool_eq_true hLtDeplete]
    rfl
  cases hr : E.revealDelay with
  | zero =>
    unfold phaseAt
    exact hr ▸ hTrig
  | succ r' =>
    have hidle : phaseAt E earliestCausalPolicy r' = .idle :=
      phaseAt_idle_before_reveal hAdm (earliestCausalPolicy_sound C) r'
        (hr.symm ▸ Nat.lt_succ_self r')
    rw [phaseAt_succ, hidle, stepPhase_idle]
    exact hr ▸ hTrig

/-- Switching countdown progression under `earliestCausalPolicy` when `E.execDelay = s' + 1`. -/
theorem earliest_switching_progress {E : RaceEnv} {π : CausalPolicy} {s' : Nat}
    (hExec : E.execDelay = s' + 1)
    (hStart : phaseAt E π E.revealDelay = .switching 0) :
    ∀ k, k ≤ s' → phaseAt E π (E.revealDelay + k) = .switching k
  | 0, _ => hStart
  | k + 1, hle => by
    have ih := earliest_switching_progress hExec hStart k (Nat.le_of_succ_le hle)
    rw [← Nat.add_assoc, phaseAt_succ, ih, stepPhase_switching]
    have hNotLe : ¬ E.execDelay ≤ k + 1 := by
      rw [hExec]
      exact Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.lt_of_succ_le hle))
    cases hdec : Nat.decLe E.execDelay (k + 1) with
    | isTrue ht => exact absurd ht hNotLe
    | isFalse _ => rfl

/-- Under `earliestCausalPolicy`, switching completes at exact time `E.revealDelay + E.execDelay`. -/
theorem earliest_completes_at_sum {C : CompetingClocks} {E : RaceEnv}
    (hAdm : AdmissibleEnv C E) (hDrain : E.draining = true)
    (hLtDeplete : E.revealDelay < E.depleteAt)
    (hLtLockout : E.revealDelay < E.lockoutAt)
    (hLtBlind : E.revealDelay < E.blindAt) :
    phaseAt E earliestCausalPolicy (E.revealDelay + E.execDelay) = .switched := by
  have hAt := earliest_at_reveal hAdm hDrain hLtDeplete hLtLockout hLtBlind
  cases hs : E.execDelay with
  | zero =>
    rw [hs] at hAt
    exact hAt
  | succ s' =>
    rw [hs] at hAt
    have hPrev : phaseAt E earliestCausalPolicy (E.revealDelay + s') = .switching s' :=
      earliest_switching_progress hs hAt s' (Nat.le_refl s')
    rw [← Nat.add_assoc, phaseAt_succ, hPrev, stepPhase_switching]
    have hDone : E.execDelay ≤ s' + 1 := hs ▸ Nat.le_refl (s' + 1)
    cases hdec : Nat.decLe E.execDelay (s' + 1) with
    | isTrue _ => rfl
    | isFalse hf => exact absurd hDone hf

/-- **Sharp Reflective Competing Clocks Iff Theorem (within `AdmissibleEnv C`):**
inside the modeled causal-delay disturbance family `AdmissibleEnv C` (worst-case reveal delay
`τ_detect`, execution delay `τ_switch`, deadline lower bounds `τ_deplete, τ_lockout, τ_self_blind`,
explicit strict tie priority, and `NominalSound` forbidding false aborts on benign twins), a
nominally sound causal policy escapes every admissible disturbance iff
`τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)`. -/
theorem reflective_competing_clocks_iff (C : CompetingClocks) :
    (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) := by
  constructor
  · intro ⟨π, hSound, hAll⟩
    have hAdmW : AdmissibleEnv C (worstDrainingEnv C) := worstDrainingEnv_admissible C
    obtain ⟨t_done, hSwitched, hAliveAll⟩ := hAll (worstDrainingEnv C) hAdmW rfl
    have hLow : C.τ_detect + C.τ_switch ≤ t_done :=
      (causal_phase_lower_bound hAdmW hSound t_done).2 hSwitched
    have hAtDone := hAliveAll t_done (Nat.le_refl t_done)
    have hLtDeplete : t_done < C.τ_deplete := of_natLtBool_eq_true hAtDone.1
    have hLtLockout : t_done < C.τ_lockout := of_natLtBool_eq_true hAtDone.2.1
    have hLtBlind : t_done < C.τ_self_blind := of_natLtBool_eq_true hAtDone.2.2
    have hLtDead : t_done < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) :=
      nat_lt_min_of_lt hLtDeplete (nat_lt_min_of_lt hLtLockout hLtBlind)
    exact Nat.lt_of_le_of_lt hLow hLtDead
  · intro hWindow
    refine ⟨earliestCausalPolicy, earliestCausalPolicy_sound C, fun E hAdm hDrain => ?_⟩
    have hSumLe : E.revealDelay + E.execDelay ≤ C.τ_detect + C.τ_switch :=
      Nat.add_le_add hAdm.1 hAdm.2.1
    have hSumLtDead : E.revealDelay + E.execDelay < C.deadline :=
      Nat.lt_of_le_of_lt hSumLe hWindow
    have hDeadDeplete : C.deadline ≤ E.depleteAt :=
      Nat.le_trans (nat_min_le_left _ _) hAdm.2.2.1
    have hDeadLockout : C.deadline ≤ E.lockoutAt :=
      Nat.le_trans (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _)) hAdm.2.2.2.1
    have hDeadBlind : C.deadline ≤ E.blindAt :=
      Nat.le_trans (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _)) hAdm.2.2.2.2
    have hSumDeplete : E.revealDelay + E.execDelay < E.depleteAt :=
      Nat.lt_of_lt_of_le hSumLtDead hDeadDeplete
    have hSumLockout : E.revealDelay + E.execDelay < E.lockoutAt :=
      Nat.lt_of_lt_of_le hSumLtDead hDeadLockout
    have hSumBlind : E.revealDelay + E.execDelay < E.blindAt :=
      Nat.lt_of_lt_of_le hSumLtDead hDeadBlind
    have hRevLe : E.revealDelay ≤ E.revealDelay + E.execDelay := Nat.le_add_right _ _
    refine ⟨E.revealDelay + E.execDelay,
      earliest_completes_at_sum hAdm hDrain
        (Nat.lt_of_le_of_lt hRevLe hSumDeplete)
        (Nat.lt_of_le_of_lt hRevLe hSumLockout)
        (Nat.lt_of_le_of_lt hRevLe hSumBlind),
      fun t ht =>
        ⟨natLtBool_eq_true (Nat.lt_of_le_of_lt ht hSumDeplete),
         natLtBool_eq_true (Nat.lt_of_le_of_lt ht hSumLockout),
         natLtBool_eq_true (Nat.lt_of_le_of_lt ht hSumBlind)⟩⟩

/-- **Exact boundary sharpness witness:** for any delays `d, s : Nat`, hitting the exact tie
`deadline = d + s` fails escape under disturbances, while adding a single step of headroom
(`deadline = d + s + 1`) succeeds. -/
theorem reflective_clocks_boundary_sharpness (d s : Nat) :
    let D := d + s
    let C_tie : CompetingClocks := ⟨d, s, D, D + 1, D + 2⟩
    let C_ok : CompetingClocks := ⟨d, s, D + 1, D + 2, D + 3⟩
    (¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C_tie π) ∧
      (∃ π : CausalPolicy, EscapesEveryDisturbance C_ok π) := by
  intro D C_tie C_ok
  refine ⟨fun hEsc => ?_, (reflective_competing_clocks_iff C_ok).mpr ?_⟩
  · have hLt := (reflective_competing_clocks_iff C_tie).mp hEsc
    exact Nat.lt_irrefl D (Nat.lt_of_lt_of_le hLt (nat_min_le_left D _))
  · exact nat_lt_min_of_lt (Nat.lt_succ_self D)
      (nat_lt_min_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self D))
        (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self D))))

/-- Depletion alone blocks escape whenever `τ_deplete ≤ τ_detect + τ_switch`, even if lockout
and self-blinding are arbitrarily far away. -/
theorem depletion_bottleneck_blocks (C : CompetingClocks) (h : C.τ_deplete ≤ C.τ_detect + C.τ_switch) :
    ¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π := fun hEsc =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le ((reflective_competing_clocks_iff C).mp hEsc) (nat_min_le_left _ _)) h)

/-- Capture lockout alone blocks escape whenever `τ_lockout ≤ τ_detect + τ_switch`. -/
theorem lockout_bottleneck_blocks (C : CompetingClocks) (h : C.τ_lockout ≤ C.τ_detect + C.τ_switch) :
    ¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π := fun hEsc =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le ((reflective_competing_clocks_iff C).mp hEsc)
      (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _))) h)

/-- Self-blinding closure alone blocks escape whenever `τ_self_blind ≤ τ_detect + τ_switch`. -/
theorem self_blinding_bottleneck_blocks (C : CompetingClocks)
    (h : C.τ_self_blind ≤ C.τ_detect + C.τ_switch) :
    ¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π := fun hEsc =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le ((reflective_competing_clocks_iff C).mp hEsc)
      (Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _))) h)

end CompetingClocks


end ConstructiveSynthesis.ReflectiveCapture
