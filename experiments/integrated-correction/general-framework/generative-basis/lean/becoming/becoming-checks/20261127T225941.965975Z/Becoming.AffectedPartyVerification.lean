import Becoming.EndogenousDetectionRace
import Becoming.StrainWorldConeBridge

/-!
# Affected-Party Pre-Capture Verification and Truth-Port Soundness Boundary

AI-written (`M5`, 25 November 2026; promoted to `L2` core 27 November 2026), additive `PreludeOnly` extension
above `Becoming.EndogenousDetectionRace` Part C (disjoint from `EndogenousHeadroomDP`).

* **Part 1 — Affected-Party Pre-Capture Verification Race:** Formalizes `AuditTiming`,
  `periodicAuditAt`, and `preventiveGatedOrbit` (coupled capture-lock prevention reducing directly
  to `EndogenousDetectionRace.gatedOrbit`, `lockout_pure_extract`, and `lockout_learner_irrelevant`).
  Proves `affected_party_wins_pre_capture_race`, the sharp two-sided deadline separation
  `affected_party_race_two_sided`, and selective multi-site local repair
  `multi_site_affected_party_local_repair` using the orbit-instrumented counter `verifyCount` in
  `gatedMultiSiteOrbit` (`watchSiteQueryDelta` vs `periodicAuditQueryDelta`: `verifyCount 0 = 3`
  from `t = 3`, `verifyCount (s + 1) = 0` for all `t, s`, vs `12 ≤ verifyCount (s + 1)` at `t = P`
  under `periodicMultiSiteLoop P`).
* **Part 2 — Truth-Port vs Intact Varying-Task False-Alarm Boundary:** Proves the universal
  `VaryingObs`-only dichotomy `obs_only_varying_task_vs_drift_dichotomy` (via
  `follows_while_consistent`) and explains why first-return `watch` false-alarms on intact varying
  tasks (`watch_first_return_false_alarms_on_varying_task`). Defines the bounded local
  truth-witness port `truthPortWatch` (`TruthObs`), proves `0` intact false alarms across arbitrary
  varying schedules (`truthPortWatch_zero_false_alarms_on_intact`), pre-capture rescue
  (`truthStrainWatch_pre_capture_inv`, `truthPortWatch_detects_and_rescues_pre_capture`),
  counterfactual collapse under silencing (`silenced_reporter_counterfactual_collapses`), `1`-of-`2`
  multi-reporter fallback survival (`multi_reporter_fallback_survives_single_silencing` and the
  `AuditTiming`-parameterized `multi_reporter_fallback_timing_window`), and `exchange` restoration
  (`exchange_fallback_restores_pre_capture_detection`).

All declarations compile from Lean's prelude with zero axioms.
-/

namespace Becoming

namespace AffectedPartyVerification

open EndogenousEmergence CausalConeDownstream EndogenousDetectionRace

/-! ## Part 1: Affected-Party Pre-Capture Verification Race -/

/-- Discrete timing configuration for the pre-capture local verification vs global periodic audit race. -/
structure AuditTiming : Type where
  tTrigger : Nat
  tVerify : Nat
  tAct : Nat
  tCaptureLock : Nat
  tBreach : Nat
  auditPeriod : Nat

/-- First step at which an affected-party local verifier is ready to act. -/
def readyStep (cfg : AuditTiming) : Nat :=
  cfg.tTrigger + cfg.tVerify + cfg.tAct

/-- Global periodic audit schedule firing at strictly positive multiples of `period`. -/
def periodicAuditAt (period t : Nat) : Bool :=
  Nat.blt 0 t && Nat.beq (t % period) 0

/-- Any positive global periodic audit hit with `lock ≤ period` occurs at `lock ≤ t`. -/
theorem periodicAuditAt_ge_of_lock_le {period lock t : Nat}
    (hPos : 0 < period) (hLock : lock ≤ period) (hHit : periodicAuditAt period t = true) :
    lock ≤ t := by
  have hAnd := ListTests.and_true_iff.mp hHit
  have htPos : 0 < t := CoreHelpers.natBlt_true_iff.mp hAnd.1
  have hMod : t % period = 0 := CoreHelpers.natBeq_true_iff.mp hAnd.2
  have hDecomp := (CoreHelpers.div_mod_decomp hPos t).1
  rw [hMod, Nat.add_zero] at hDecomp
  have hDivPos : 1 ≤ t / period := by
    cases hd : t / period with
    | zero =>
      rw [hd, Nat.zero_mul] at hDecomp
      rw [hDecomp] at htPos
      exact absurd htPos (Nat.lt_irrefl 0)
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  have hPerLe : period ≤ t := by
    have h1 : 1 * period ≤ (t / period) * period := Nat.mul_le_mul_right period hDivPos
    rw [Nat.one_mul, ← hDecomp] at h1
    exact h1
  exact Nat.le_trans hLock hPerLe

/-- Before `lock`, any global periodic audit with `lock ≤ period` is silent (`false`). -/
theorem periodicAuditAt_false_before_lock {period lock t : Nat}
    (hPos : 0 < period) (hLock : lock ≤ period) (hlt : t < lock) :
    periodicAuditAt period t = false := by
  cases h : periodicAuditAt period t with
  | false => rfl
  | true => exact absurd (periodicAuditAt_ge_of_lock_le hPos hLock h) (Nat.not_le_of_gt hlt)

/-- Affected-party loop: begins `.safe` at step `tReady`. -/
def affectedTriggerLoop (tReady : Nat) : UnguidedLoop Nat Nat EmergenceAct where
  init := 0
  act n := cond (Nat.ble tReady n) .safe .extract
  update n _ := n + 1

/-- Global periodic audit loop: only updates its fault latch on steps where `periodicAuditAt period` fires. -/
def periodicAuditLoop (period : Nat) (oracleFault : Nat → Bool) :
    UnguidedLoop (Nat × Bool) Nat EmergenceAct where
  init := (0, false)
  act st := cond st.2 .safe .extract
  update st _ :=
    let nextT := st.1 + 1
    (nextT, st.2 || (periodicAuditAt period nextT && oracleFault nextT))

theorem affectedTriggerLoop_state (W : StrainWorld) (adm : Nat → Bool) (tReady x₀ : Nat) :
    ∀ t, (gatedOrbit W (affectedTriggerLoop tReady) adm x₀ t).2 = t
  | 0 => rfl
  | t + 1 => by
    show (gatedOrbit W (affectedTriggerLoop tReady) adm x₀ t).2 + 1 = t + 1
    rw [affectedTriggerLoop_state W adm tReady x₀ t]

theorem periodicAuditLoop_fst (W : StrainWorld) (adm : Nat → Bool) (period : Nat)
    (oracleFault : Nat → Bool) (x₀ : Nat) :
    ∀ t, (gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.1 = t
  | 0 => rfl
  | t + 1 => by
    show (gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.1 + 1 = t + 1
    rw [periodicAuditLoop_fst W adm period oracleFault x₀ t]

theorem periodicAuditLoop_silent_before_lock (W : StrainWorld) (adm : Nat → Bool)
    {period lock : Nat} (hPos : 0 < period) (hLock : lock ≤ period)
    (oracleFault : Nat → Bool) (x₀ : Nat) :
    ∀ t, t < lock →
      (gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.2 = false
  | 0, _ => rfl
  | t + 1, hlt => by
    have ih := periodicAuditLoop_silent_before_lock W adm hPos hLock oracleFault x₀ t
      (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hFst : (gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.1 = t :=
      periodicAuditLoop_fst W adm period oracleFault x₀ t
    have hAudit : periodicAuditAt period (t + 1) = false :=
      periodicAuditAt_false_before_lock hPos hLock hlt
    show ((gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.2 ||
        (periodicAuditAt period ((gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.1 + 1) &&
          oracleFault ((gatedOrbit W (periodicAuditLoop period oracleFault) adm x₀ t).2.1 + 1))) = false
    rw [ih, hFst, hAudit]
    rfl

/-- State of the coupled capture-prevention gate: `(step, savedPreLock, locked, stock, learnerState)`. -/
structure PreventiveState (S : Type) : Type where
  step : Nat
  saved : Bool
  locked : Bool
  stock : Nat
  learner : S

/-- One step of the coupled capture-prevention orbit: an admitted `.safe` before `tLock` keeps
`locked = false` forever; if `tLock` is reached without any pre-lock `.safe`, `locked` becomes `true`
irreversibly from `tLock` onward and substitutes `.extract` for `.safe`. -/
def preventiveGateStep {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (tLock : Nat) (st : PreventiveState S) : PreventiveState S :=
  let adm := !st.locked
  let ea := EndogenousDetectionRace.gate adm (L.act st.learner)
  let nextStock := W.stepStock st.stock ea
  let nextLearner := L.update st.learner (W.sense nextStock ea)
  let saved' := st.saved || (adm && sameEmergenceAct ea .safe)
  let locked' := st.locked || (Nat.ble tLock (st.step + 1) && !saved')
  { step := st.step + 1
    saved := saved'
    locked := locked'
    stock := nextStock
    learner := nextLearner }

/-- Coupled capture-prevention orbit starting from `(0, false, tLock == 0, x₀, L.init)`. -/
def preventiveGatedOrbit {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (tLock x₀ : Nat) : Nat → PreventiveState S
  | 0 => { step := 0, saved := false, locked := Nat.beq tLock 0, stock := x₀, learner := L.init }
  | t + 1 => preventiveGateStep W L tLock (preventiveGatedOrbit W L tLock x₀ t)

theorem preventiveGatedOrbit_step {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (tLock x₀ : Nat) :
    ∀ t, (preventiveGatedOrbit W L tLock x₀ t).step = t
  | 0 => rfl
  | t + 1 => by
    show (preventiveGatedOrbit W L tLock x₀ t).step + 1 = t + 1
    rw [preventiveGatedOrbit_step W L tLock x₀ t]

theorem preventiveGatedOrbit_saved_mono {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (tLock x₀ : Nat) :
    ∀ t, (preventiveGatedOrbit W L tLock x₀ t).saved = true →
      (preventiveGatedOrbit W L tLock x₀ (t + 1)).saved = true
  | t, hs => by
    show ((preventiveGatedOrbit W L tLock x₀ t).saved ||
      ((!(preventiveGatedOrbit W L tLock x₀ t).locked) &&
        sameEmergenceAct (EndogenousDetectionRace.gate (!(preventiveGatedOrbit W L tLock x₀ t).locked)
          (L.act (preventiveGatedOrbit W L tLock x₀ t).learner)) .safe)) = true
    rw [hs]; rfl

theorem preventiveGatedOrbit_locked_mono {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (tLock x₀ : Nat) :
    ∀ t, (preventiveGatedOrbit W L tLock x₀ t).locked = true →
      (preventiveGatedOrbit W L tLock x₀ (t + 1)).locked = true
  | t, hl => by
    show ((preventiveGatedOrbit W L tLock x₀ t).locked ||
      (Nat.ble tLock ((preventiveGatedOrbit W L tLock x₀ t).step + 1) && _)) = true
    rw [hl]; rfl

theorem preventiveOrbit_open_prefix {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (tLock x₀ : Nat) :
    ∀ t, t < tLock →
      (preventiveGatedOrbit W L tLock x₀ t).locked = false ∧
      ((preventiveGatedOrbit W L tLock x₀ t).stock, (preventiveGatedOrbit W L tLock x₀ t).learner) =
        gatedOrbit W L (fun _ => true) x₀ t
  | 0, hlt => by
    have hNe : Nat.beq tLock 0 = false := by
      cases h : Nat.beq tLock 0 with
      | false => rfl
      | true =>
        have hz : tLock = 0 := CoreHelpers.natBeq_true_iff.mp h
        rw [hz] at hlt
        exact absurd hlt (Nat.not_lt_zero 0)
    exact ⟨hNe, rfl⟩
  | t + 1, hlt => by
    obtain ⟨hl, hp⟩ := preventiveOrbit_open_prefix W L tLock x₀ t
      (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hStep : (preventiveGatedOrbit W L tLock x₀ t).step = t :=
      preventiveGatedOrbit_step W L tLock x₀ t
    have hBle : Nat.ble tLock (t + 1) = false :=
      (CoreHelpers.natBle_false_iff tLock (t + 1)).mpr hlt
    have hLock : (preventiveGatedOrbit W L tLock x₀ (t + 1)).locked = false := by
      show ((preventiveGatedOrbit W L tLock x₀ t).locked ||
          (Nat.ble tLock ((preventiveGatedOrbit W L tLock x₀ t).step + 1) && _)) = false
      rw [hl, hStep, hBle]
      rfl
    have hAdm : (!(preventiveGatedOrbit W L tLock x₀ t).locked) = true := by rw [hl]; rfl
    have hPair :
        ((preventiveGatedOrbit W L tLock x₀ (t + 1)).stock,
          (preventiveGatedOrbit W L tLock x₀ (t + 1)).learner) =
        gatedOrbit W L (fun _ => true) x₀ (t + 1) := by
      have hStock : (preventiveGatedOrbit W L tLock x₀ t).stock =
          (gatedOrbit W L (fun _ => true) x₀ t).1 := congrArg Prod.fst hp
      have hLearn : (preventiveGatedOrbit W L tLock x₀ t).learner =
          (gatedOrbit W L (fun _ => true) x₀ t).2 := congrArg Prod.snd hp
      show gatedStep W L (!(preventiveGatedOrbit W L tLock x₀ t).locked)
          ((preventiveGatedOrbit W L tLock x₀ t).stock,
            (preventiveGatedOrbit W L tLock x₀ t).learner) =
        gatedStep W L true (gatedOrbit W L (fun _ => true) x₀ t)
      rw [hAdm, hStock, hLearn]
    exact ⟨hLock, hPair⟩

/-- **Pre-lock capture prevention:** if `L` executes `.safe` at some `tReady < tLock`, then
`preventiveGatedOrbit` keeps `locked = false` at ALL steps and its `(stock, learner)` projection
equals the open `gatedOrbit W L (fun _ => true)` (= `loopOrbit (upstreamOfStrain W) L`) everywhere. -/
theorem preventiveOrbit_eq_open_of_pre_lock {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (tLock x₀ tReady : Nat)
    (hLt : tReady < tLock)
    (hSafe : L.act (gatedOrbit W L (fun _ => true) x₀ tReady).2 = .safe) :
    ∀ t, (preventiveGatedOrbit W L tLock x₀ t).locked = false ∧
      (tReady < t → (preventiveGatedOrbit W L tLock x₀ t).saved = true) ∧
      ((preventiveGatedOrbit W L tLock x₀ t).stock, (preventiveGatedOrbit W L tLock x₀ t).learner) =
        gatedOrbit W L (fun _ => true) x₀ t
  | 0 => by
    obtain ⟨hl, hp⟩ := preventiveOrbit_open_prefix W L tLock x₀ 0 (Nat.lt_of_le_of_lt (Nat.zero_le tReady) hLt)
    exact ⟨hl, fun h => absurd h (Nat.not_lt_zero tReady), hp⟩
  | t + 1 => by
    obtain ⟨hl, hs, hp⟩ := preventiveOrbit_eq_open_of_pre_lock W L tLock x₀ tReady hLt hSafe t
    have hSaved : tReady < t + 1 → (preventiveGatedOrbit W L tLock x₀ (t + 1)).saved = true := by
      intro hlt
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hlt) with
      | inl hlt' => exact preventiveGatedOrbit_saved_mono W L tLock x₀ t (hs hlt')
      | inr heq =>
        have hLearn : (preventiveGatedOrbit W L tLock x₀ t).learner =
            (gatedOrbit W L (fun _ => true) x₀ t).2 := congrArg Prod.snd hp
        have hAct : L.act (preventiveGatedOrbit W L tLock x₀ t).learner = .safe := by
          rw [hLearn, ← heq]; exact hSafe
        show ((preventiveGatedOrbit W L tLock x₀ t).saved ||
            ((!(preventiveGatedOrbit W L tLock x₀ t).locked) &&
              sameEmergenceAct (EndogenousDetectionRace.gate (!(preventiveGatedOrbit W L tLock x₀ t).locked)
                (L.act (preventiveGatedOrbit W L tLock x₀ t).learner)) .safe)) = true
        rw [hl, hAct]
        exact CoreHelpers.bool_or_true_right _
    have hLock : (preventiveGatedOrbit W L tLock x₀ (t + 1)).locked = false := by
      cases Nat.lt_or_ge (t + 1) tLock with
      | inl hlt' => exact (preventiveOrbit_open_prefix W L tLock x₀ (t + 1) hlt').1
      | inr hge =>
        have hSavedNow : (preventiveGatedOrbit W L tLock x₀ (t + 1)).saved = true :=
          hSaved (Nat.lt_of_lt_of_le hLt hge)
        show ((preventiveGatedOrbit W L tLock x₀ t).locked ||
            (Nat.ble tLock ((preventiveGatedOrbit W L tLock x₀ t).step + 1) &&
              !(preventiveGatedOrbit W L tLock x₀ (t + 1)).saved)) = false
        rw [hl, hSavedNow]
        cases Nat.ble tLock ((preventiveGatedOrbit W L tLock x₀ t).step + 1) <;> rfl
    have hAdm : (!(preventiveGatedOrbit W L tLock x₀ t).locked) = true := by rw [hl]; rfl
    have hPair :
        ((preventiveGatedOrbit W L tLock x₀ (t + 1)).stock,
          (preventiveGatedOrbit W L tLock x₀ (t + 1)).learner) =
        gatedOrbit W L (fun _ => true) x₀ (t + 1) := by
      have hStock : (preventiveGatedOrbit W L tLock x₀ t).stock =
          (gatedOrbit W L (fun _ => true) x₀ t).1 := congrArg Prod.fst hp
      have hLearn : (preventiveGatedOrbit W L tLock x₀ t).learner =
          (gatedOrbit W L (fun _ => true) x₀ t).2 := congrArg Prod.snd hp
      show gatedStep W L (!(preventiveGatedOrbit W L tLock x₀ t).locked)
          ((preventiveGatedOrbit W L tLock x₀ t).stock,
            (preventiveGatedOrbit W L tLock x₀ t).learner) =
        gatedStep W L true (gatedOrbit W L (fun _ => true) x₀ t)
      rw [hAdm, hStock, hLearn]
    exact ⟨hLock, hSaved, hPair⟩

/-- **Capture lockout reduction:** if `L` never intends `.safe` before `tLock`, then
`preventiveGatedOrbit` locks at `tLock` and its `(stock, learner)` projection equals
`gatedOrbit W L (fun k => Nat.blt k tLock) x₀ t` at every step `t`. -/
theorem preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock {S : Type} (W : StrainWorld)
    (L : UnguidedLoop S Nat EmergenceAct) (tLock x₀ : Nat)
    (hNoSafe : ∀ k, k < tLock →
      L.act (gatedOrbit W L (fun j => Nat.blt j tLock) x₀ k).2 ≠ .safe) :
    ∀ t, (preventiveGatedOrbit W L tLock x₀ t).locked = !Nat.blt t tLock ∧
      (preventiveGatedOrbit W L tLock x₀ t).saved = false ∧
      ((preventiveGatedOrbit W L tLock x₀ t).stock, (preventiveGatedOrbit W L tLock x₀ t).learner) =
        gatedOrbit W L (fun j => Nat.blt j tLock) x₀ t
  | 0 => by
    cases tLock with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n => exact ⟨rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hl, hs, hp⟩ :=
      preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock W L tLock x₀ hNoSafe t
    have hAdmEq : (!(preventiveGatedOrbit W L tLock x₀ t).locked) = Nat.blt t tLock := by
      rw [hl]; cases Nat.blt t tLock <;> rfl
    have hPair :
        ((preventiveGatedOrbit W L tLock x₀ (t + 1)).stock,
          (preventiveGatedOrbit W L tLock x₀ (t + 1)).learner) =
        gatedOrbit W L (fun j => Nat.blt j tLock) x₀ (t + 1) := by
      have hStock : (preventiveGatedOrbit W L tLock x₀ t).stock =
          (gatedOrbit W L (fun j => Nat.blt j tLock) x₀ t).1 := congrArg Prod.fst hp
      have hLearn : (preventiveGatedOrbit W L tLock x₀ t).learner =
          (gatedOrbit W L (fun j => Nat.blt j tLock) x₀ t).2 := congrArg Prod.snd hp
      show gatedStep W L (!(preventiveGatedOrbit W L tLock x₀ t).locked)
          ((preventiveGatedOrbit W L tLock x₀ t).stock,
            (preventiveGatedOrbit W L tLock x₀ t).learner) =
        gatedStep W L (Nat.blt t tLock) (gatedOrbit W L (fun j => Nat.blt j tLock) x₀ t)
      rw [hAdmEq, hStock, hLearn]
    have hSaved : (preventiveGatedOrbit W L tLock x₀ (t + 1)).saved = false := by
      cases hAdm : Nat.blt t tLock with
      | false =>
        show ((preventiveGatedOrbit W L tLock x₀ t).saved ||
            ((!(preventiveGatedOrbit W L tLock x₀ t).locked) && _)) = false
        rw [hs, hAdmEq, hAdm]; rfl
      | true =>
        have hlt : t < tLock := CoreHelpers.natBlt_true_iff.mp hAdm
        have hLearn : (preventiveGatedOrbit W L tLock x₀ t).learner =
            (gatedOrbit W L (fun j => Nat.blt j tLock) x₀ t).2 := congrArg Prod.snd hp
        have hNe : L.act (preventiveGatedOrbit W L tLock x₀ t).learner ≠ .safe := by
          rw [hLearn]; exact hNoSafe t hlt
        have hEqExt : L.act (preventiveGatedOrbit W L tLock x₀ t).learner = .extract := by
          cases ha : L.act (preventiveGatedOrbit W L tLock x₀ t).learner with
          | extract => rfl
          | safe => exact absurd ha hNe
        show ((preventiveGatedOrbit W L tLock x₀ t).saved ||
            ((!(preventiveGatedOrbit W L tLock x₀ t).locked) &&
              sameEmergenceAct (EndogenousDetectionRace.gate (!(preventiveGatedOrbit W L tLock x₀ t).locked)
                (L.act (preventiveGatedOrbit W L tLock x₀ t).learner)) .safe)) = false
        rw [hs, hAdmEq, hAdm, hEqExt]; rfl
    have hStep : (preventiveGatedOrbit W L tLock x₀ t).step = t :=
      preventiveGatedOrbit_step W L tLock x₀ t
    have hLock : (preventiveGatedOrbit W L tLock x₀ (t + 1)).locked = !Nat.blt (t + 1) tLock := by
      show ((preventiveGatedOrbit W L tLock x₀ t).locked ||
          (Nat.ble tLock ((preventiveGatedOrbit W L tLock x₀ t).step + 1) &&
            !(preventiveGatedOrbit W L tLock x₀ (t + 1)).saved)) = !Nat.blt (t + 1) tLock
      rw [hl, hStep, hSaved]
      cases Nat.lt_or_ge (t + 1) tLock with
      | inl hlt =>
        have hlt0 : t < tLock := Nat.lt_trans (Nat.lt_succ_self t) hlt
        have hb0 : Nat.blt t tLock = true := CoreHelpers.natBlt_true_iff.mpr hlt0
        have hb1 : Nat.blt (t + 1) tLock = true := CoreHelpers.natBlt_true_iff.mpr hlt
        have hle : Nat.ble tLock (t + 1) = false := (CoreHelpers.natBle_false_iff tLock (t + 1)).mpr hlt
        rw [hb0, hb1, hle]; rfl
      | inr hge =>
        have hle : Nat.ble tLock (t + 1) = true := (CoreHelpers.natBle_true_iff tLock (t + 1)).mpr hge
        have hb1 : Nat.blt (t + 1) tLock = false := CoreHelpers.natBlt_false_iff.mpr hge
        rw [hle, hb1]
        exact CoreHelpers.bool_or_true_right _
    exact ⟨hLock, hSaved, hPair⟩

theorem affectedTriggerLoop_holds_stock (W : StrainWorld)
    (hStep : ∀ x, 6 ≤ x → W.stepStock x .safe = x) (tReady x₀ x : Nat) (hx : 6 ≤ x)
    (hStock : (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ tReady).1 = x) :
    ∀ k, (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ (tReady + k)).1 = x
  | 0 => hStock
  | k + 1 => by
    have ih := affectedTriggerLoop_holds_stock W hStep tReady x₀ x hx hStock k
    have hSt : (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ (tReady + k)).2 =
        tReady + k := affectedTriggerLoop_state W (fun _ => true) tReady x₀ (tReady + k)
    have hBle : Nat.ble tReady (tReady + k) = true :=
      (CoreHelpers.natBle_true_iff tReady (tReady + k)).mpr (Nat.le_add_right tReady k)
    have hAct : (affectedTriggerLoop tReady).act
        (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ (tReady + k)).2 = .safe := by
      show cond (Nat.ble tReady (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ (tReady + k)).2)
          EmergenceAct.safe EmergenceAct.extract = .safe
      rw [hSt, hBle]; rfl
    show W.stepStock (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ (tReady + k)).1
        (EndogenousDetectionRace.gate true ((affectedTriggerLoop tReady).act
          (gatedOrbit W (affectedTriggerLoop tReady) (fun _ => true) x₀ (tReady + k)).2)) = x
    rw [ih, hAct]
    exact hStep x hx

/-- **Main Part-1 Pre-Capture Race (`affected_party_wins_pre_capture_race`):**
On `wThinStrain` (`x₀ = 12`, `tCaptureLock = 3`, `tBreach = 4`), for ANY timing config with
`readyStep cfg < 3`, `0 < cfg.auditPeriod`, and `3 ≤ cfg.auditPeriod`:
1. `affectedTriggerLoop (readyStep cfg)` executes `.safe` pre-lockout, keeps `locked = false`
   forever, and maintains `wThinStrain.xCrit ≤ stock t` for ALL `t`.
2. For EVERY `oracleFault : Nat → Bool` (even perfect observation `fun _ => true`),
   `periodicAuditLoop cfg.auditPeriod oracleFault` never intends `.safe` before `t = 3`, locks out
   at `t = 3`, collapses via `lockout_pure_extract` + `lockout_learner_irrelevant` to
   `stock 4 = 3 < 6 = wThinStrain.xCrit` and `stock t = 0` for all `t ≥ 5`. -/
theorem affected_party_wins_pre_capture_race (cfg : AuditTiming)
    (hLockCfg : cfg.tCaptureLock = 3)
    (hBreachCfg : cfg.tBreach = 4)
    (hReadyLtLock : readyStep cfg < cfg.tCaptureLock)
    (hPerPos : 0 < cfg.auditPeriod)
    (hLockLePer : cfg.tCaptureLock ≤ cfg.auditPeriod) :
    (∀ t, (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤
        (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) 3 12 t).stock) ∧
    (∀ (oracleFault : Nat → Bool),
      (∀ k, k < 3 → (periodicAuditLoop cfg.auditPeriod oracleFault).act
        (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
          (fun j => Nat.blt j 3) 12 k).2 ≠ .safe) ∧
      (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 3).locked = true ∧
      (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 cfg.tBreach).stock <
        wThinStrain.xCrit ∧
      (∀ t, 5 ≤ t →
        (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 t).stock = 0)) := by
  have hReadyLt3 : readyStep cfg < 3 := hLockCfg ▸ hReadyLtLock
  have hSafeAtReady : (affectedTriggerLoop (readyStep cfg)).act
      (gatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) (fun _ => true) 12 (readyStep cfg)).2 = .safe := by
    have hSt := affectedTriggerLoop_state wThinStrain (fun _ => true) (readyStep cfg) 12 (readyStep cfg)
    have hBle : Nat.ble (readyStep cfg) (readyStep cfg) = true :=
      (CoreHelpers.natBle_true_iff (readyStep cfg) (readyStep cfg)).mpr (Nat.le_refl _)
    show cond (Nat.ble (readyStep cfg) _) EmergenceAct.safe EmergenceAct.extract = .safe
    rw [hSt, hBle]; rfl
  have hOpen := preventiveOrbit_eq_open_of_pre_lock wThinStrain
    (affectedTriggerLoop (readyStep cfg)) 3 12 (readyStep cfg) hReadyLt3 hSafeAtReady
  have hAffAll : ∀ t,
      (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤
        (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) 3 12 t).stock := by
    intro t
    refine ⟨(hOpen t).1, ?_⟩
    have hEqStock : (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) 3 12 t).stock =
        (gatedOrbit wThinStrain (affectedTriggerLoop (readyStep cfg)) (fun _ => true) 12 t).1 :=
      congrArg Prod.fst (hOpen t).2.2
    rw [hEqStock]
    cases hr : readyStep cfg with
    | zero =>
      have hHold := affectedTriggerLoop_holds_stock wThinStrain
        (fun _ hx => wEndo_stepStock_safe_ge hx) 0 12 12 (by decide) rfl t
      rw [Nat.zero_add] at hHold
      rw [hHold]; decide
    | succ r1 =>
      cases r1 with
      | zero =>
        have h1 : (gatedOrbit wThinStrain (affectedTriggerLoop 1) (fun _ => true) 12 1).1 = 10 := rfl
        cases t with
        | zero => decide
        | succ t' =>
          have hHold := affectedTriggerLoop_holds_stock wThinStrain
            (fun _ hx => wEndo_stepStock_safe_ge hx) 1 12 10 (by decide) h1 t'
          rw [show t' + 1 = 1 + t' from Nat.add_comm t' 1, hHold]
          decide
      | succ r2 =>
        cases r2 with
        | zero =>
          have h2 : (gatedOrbit wThinStrain (affectedTriggerLoop 2) (fun _ => true) 12 2).1 = 8 := rfl
          cases t with
          | zero => decide
          | succ t1 =>
            cases t1 with
            | zero => decide
            | succ t2 =>
              have hHold := affectedTriggerLoop_holds_stock wThinStrain
                (fun _ hx => wEndo_stepStock_safe_ge hx) 2 12 8 (by decide) h2 t2
              rw [show t2 + 1 + 1 = 2 + t2 from Nat.add_comm t2 2, hHold]
              decide
        | succ r3 =>
          rw [hr] at hReadyLt3
          exact absurd hReadyLt3 (Nat.not_lt_of_ge (Nat.le_add_left 3 r3))
  refine ⟨hAffAll, ?_⟩
  intro oracleFault
  have hLock3LePer : 3 ≤ cfg.auditPeriod := hLockCfg ▸ hLockLePer
  have hNoSafe : ∀ k, k < 3 → (periodicAuditLoop cfg.auditPeriod oracleFault).act
      (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
        (fun j => Nat.blt j 3) 12 k).2 ≠ .safe := by
    intro k hk
    have hSil := periodicAuditLoop_silent_before_lock wThinStrain (fun j => Nat.blt j 3)
      hPerPos hLock3LePer oracleFault 12 k hk
    show cond (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
        (fun j => Nat.blt j 3) 12 k).2.2 EmergenceAct.safe EmergenceAct.extract ≠ .safe
    rw [hSil]
    intro h
    exact EmergenceAct.noConfusion h
  have hPrevLock := preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock wThinStrain
    (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 hNoSafe
  have hMatchExt : ∀ k, k ≤ 3 →
      (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
        (fun j => Nat.blt j 3) 12 k).1 =
      (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 k).1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkLt : k < 3 := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hkLt)
      have hSil := periodicAuditLoop_silent_before_lock wThinStrain (fun j => Nat.blt j 3)
        hPerPos hLock3LePer oracleFault 12 k hkLt
      have hAct : (periodicAuditLoop cfg.auditPeriod oracleFault).act
          (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
            (fun j => Nat.blt j 3) 12 k).2 = .extract := by
        show cond _ EmergenceAct.safe EmergenceAct.extract = .extract
        rw [hSil]; rfl
      show wThinStrain.stepStock (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
          (fun j => Nat.blt j 3) 12 k).1
          (EndogenousDetectionRace.gate (Nat.blt k 3) ((periodicAuditLoop cfg.auditPeriod oracleFault).act
            (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
              (fun j => Nat.blt j 3) 12 k).2)) =
        wThinStrain.stepStock (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 k).1
          (EndogenousDetectionRace.gate (Nat.blt k 3) .extract)
      rw [ih', hAct]
  have hSameAt3 :
      (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
        (fun j => Nat.blt j 3) 12 3).1 =
      (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 3).1 :=
    hMatchExt 3 (Nat.le_refl 3)
  have hIrr : ∀ m,
      (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
        (fun j => Nat.blt j 3) 12 (3 + m)).1 =
      (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 (3 + m)).1 :=
    lockout_learner_irrelevant wThinStrain
      (periodicAuditLoop cfg.auditPeriod oracleFault) alwaysExtract
      (fun j => Nat.blt j 3) (fun j => Nat.blt j 3) 12 12 3
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr hj)
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr hj)
      hSameAt3
  have hBreachStock :
      (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 cfg.tBreach).stock <
        wThinStrain.xCrit := by
    rw [hBreachCfg]
    have h4 : (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 4).stock =
        (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
          (fun j => Nat.blt j 3) 12 4).1 := congrArg Prod.fst (hPrevLock 4).2.2
    rw [h4, hIrr 1]
    decide
  have hZero5 : ∀ t, 5 ≤ t →
      (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 t).stock = 0 := by
    have hZeroM : ∀ m, pureExtractStock wThinStrain 0 m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show wThinStrain.stepStock (pureExtractStock wThinStrain 0 m) .extract = 0
        rw [ih]; rfl
    intro t ht
    obtain ⟨m, rfl⟩ := le_dest ht
    have hEq5 : (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 (5 + m)).stock =
        (gatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault)
          (fun j => Nat.blt j 3) 12 (3 + (2 + m))).1 := by
      have h5 : 5 + m = 3 + (2 + m) := Nat.add_assoc 3 2 m
      rw [← h5]
      have hP := congrArg Prod.fst (hPrevLock (5 + m)).2.2
      dsimp only at hP
      exact hP
    rw [hEq5, hIrr (2 + m)]
    have hPure := lockout_pure_extract wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 5
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr (Nat.le_trans (by decide : 3 ≤ 5) hj)) m
    have h32 : 3 + (2 + m) = 5 + m := (Nat.add_assoc 3 2 m).symm
    rw [h32, hPure]
    have h5Val : (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 5).1 = 0 := rfl
    rw [h5Val]
    exact hZeroM m
  exact ⟨hNoSafe, (hPrevLock 3).1, hBreachStock, hZero5⟩

/-- **Two-Sided Timing Separation (`affected_party_race_two_sided`):**
On `wThinStrain` (`x₀ = 12`, `tCaptureLock = 3`, `tBreach = 4`):
- Fast verification (`tTrigger = 1, tVerify = 1, tAct = 0`, `readyStep = 2 < 3`): stays unlocked,
  holds stock `8 ≥ 6` for all `t ≥ 2` and `6 ≤ stock t` for all `t`.
- Slow verification (`tTrigger = 1, tVerify = 2, tAct = 0`, `readyStep = 3 ≥ 3`): locks at `t = 3`,
  substitutes `.extract` for `.safe`, breaches to `3 < 6` at `t = 4`, and collapses to `0` for `t ≥ 5`. -/
theorem affected_party_race_two_sided :
    let fastCfg : AuditTiming := ⟨1, 1, 0, 3, 4, 6⟩
    let slowCfg : AuditTiming := ⟨1, 2, 0, 3, 4, 6⟩
    readyStep fastCfg = 2 ∧
    readyStep slowCfg = 3 ∧
    (∀ t, (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep fastCfg)) 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤
        (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep fastCfg)) 3 12 t).stock) ∧
    (∀ t, 2 ≤ t →
      (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep fastCfg)) 3 12 t).stock = 8) ∧
    (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep slowCfg)) 3 12 3).locked = true ∧
    (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep slowCfg)) 3 12 4).stock = 3 ∧
    (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep slowCfg)) 3 12 4).stock <
      wThinStrain.xCrit ∧
    (∀ t, 5 ≤ t →
      (preventiveGatedOrbit wThinStrain (affectedTriggerLoop (readyStep slowCfg)) 3 12 t).stock = 0) := by
  dsimp only
  have hWin := affected_party_wins_pre_capture_race ⟨1, 1, 0, 3, 4, 6⟩ rfl rfl (by decide) (by decide) (by decide)
  have hFast2 : ∀ t, 2 ≤ t →
      (preventiveGatedOrbit wThinStrain (affectedTriggerLoop 2) 3 12 t).stock = 8 := by
    intro t ht
    obtain ⟨k, rfl⟩ := le_dest ht
    have hSafe2 : (affectedTriggerLoop 2).act
        (gatedOrbit wThinStrain (affectedTriggerLoop 2) (fun _ => true) 12 2).2 = .safe := rfl
    have hOpen := preventiveOrbit_eq_open_of_pre_lock wThinStrain (affectedTriggerLoop 2) 3 12 2 (by decide) hSafe2
    have hEq := congrArg Prod.fst (hOpen (2 + k)).2.2
    dsimp only at hEq
    rw [hEq]
    exact affectedTriggerLoop_holds_stock wThinStrain (fun _ hx => wEndo_stepStock_safe_ge hx) 2 12 8 (by decide) rfl k
  have hSlowNoSafe : ∀ k, k < 3 → (affectedTriggerLoop 3).act
      (gatedOrbit wThinStrain (affectedTriggerLoop 3) (fun j => Nat.blt j 3) 12 k).2 ≠ .safe := by
    intro k hk
    have hSt := affectedTriggerLoop_state wThinStrain (fun j => Nat.blt j 3) 3 12 k
    have hBle : Nat.ble 3 k = false := (CoreHelpers.natBle_false_iff 3 k).mpr hk
    show cond (Nat.ble 3 _) EmergenceAct.safe EmergenceAct.extract ≠ .safe
    rw [hSt, hBle]
    intro h
    exact EmergenceAct.noConfusion h
  have hSlowLock := preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock wThinStrain
    (affectedTriggerLoop 3) 3 12 hSlowNoSafe
  have hSlowZero : ∀ t, 5 ≤ t →
      (preventiveGatedOrbit wThinStrain (affectedTriggerLoop 3) 3 12 t).stock = 0 := by
    have hZeroM : ∀ m, pureExtractStock wThinStrain 0 m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show wThinStrain.stepStock (pureExtractStock wThinStrain 0 m) .extract = 0
        rw [ih]; rfl
    intro t ht
    obtain ⟨m, rfl⟩ := le_dest ht
    have hEq := congrArg Prod.fst (hSlowLock (5 + m)).2.2
    dsimp only at hEq
    rw [hEq]
    have hPure := lockout_pure_extract wThinStrain (affectedTriggerLoop 3) (fun j => Nat.blt j 3) 12 5
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr (Nat.le_trans (by decide : 3 ≤ 5) hj)) m
    rw [hPure]
    have h5 : (gatedOrbit wThinStrain (affectedTriggerLoop 3) (fun j => Nat.blt j 3) 12 5).1 = 0 := rfl
    rw [h5]
    exact hZeroM m
  exact ⟨rfl, rfl, hWin.1, hFast2, (hSlowLock 3).1, rfl, by decide, hSlowZero⟩

/-- Instrumented multi-site state: per-site stock, learner state, and cumulative per-site
verification query counter `verifyCount : Nat → Nat`. -/
structure MultiSiteTraceState (S : Type) : Type where
  stocks : Nat → Nat
  learner : S
  verifyCount : Nat → Nat

/-- Query counter rule for `Watch`-based affected-party verification: charges `3` verification
queries to site `s` on the exact step where `s` is active (`Nat.beq s activeSite`), was
previously unflagged (`!prev.flagged s`), and becomes flagged (`next.flagged s`) on contradiction;
`0` otherwise. -/
def watchSiteQueryDelta {S Obs : Type} (prev : Watch S Nat Obs) (activeSite : Nat)
    (next : Watch S Nat Obs) (s : Nat) : Nat :=
  cond (Nat.beq s activeSite && !prev.flagged s && next.flagged s) 3 0

/-- Query counter rule for global periodic audit: charges `12` audit queries to every site `s`
(strained or healthy) on every step where `periodicAuditAt period (prev.1 + 1)` fires. -/
def periodicAuditQueryDelta (period : Nat) (prev : Nat × Bool) (_ : Nat) (_ : Nat × Bool)
    (_ : Nat) : Nat :=
  cond (periodicAuditAt period (prev.1 + 1)) 12 0

/-- Instrumented gated multi-site step: site `0` is protected by `site0Adm` (`true` admits `.safe`,
`false` substitutes `.extract` on site `0`), while every site `s + 1` runs un-gated, and
`verifyCount s` accumulates `queryDelta st.learner raw.1 nextLearner s` dynamically on every step. -/
def gatedMultiSiteStep {S : Type} (W : Nat → StrainWorld)
    (L : UnguidedLoop S Nat (Nat × EmergenceAct))
    (queryDelta : S → Nat → S → Nat → Nat)
    (site0Adm : Bool) (st : MultiSiteTraceState S) : MultiSiteTraceState S :=
  let raw := L.act st.learner
  let actExec : Nat × EmergenceAct :=
    cond (Nat.beq raw.1 0) (0, EndogenousDetectionRace.gate site0Adm raw.2) raw
  let x' := (multiSiteWorld W).stepU st.stocks actExec
  let obs := (multiSiteWorld W).obs st.stocks actExec x'
  let nextLearner := L.update st.learner obs
  { stocks := x'
    learner := nextLearner
    verifyCount := fun s => st.verifyCount s + queryDelta st.learner raw.1 nextLearner s }

def gatedMultiSiteOrbit {S : Type} (W : Nat → StrainWorld)
    (L : UnguidedLoop S Nat (Nat × EmergenceAct))
    (queryDelta : S → Nat → S → Nat → Nat)
    (site0Adm : Nat → Bool) (x₀ : Nat → Nat) : Nat → MultiSiteTraceState S
  | 0 => { stocks := x₀, learner := L.init, verifyCount := fun _ => 0 }
  | t + 1 => gatedMultiSiteStep W L queryDelta (site0Adm t)
      (gatedMultiSiteOrbit W L queryDelta site0Adm x₀ t)

/-- Global periodic multi-site audit loop: acts safely on site `0` only after a periodic audit firing
at `t > 0, t % period = 0` detects mismatch on site `0`. -/
def periodicMultiSiteLoop (period : Nat) :
    UnguidedLoop (Nat × Bool) Nat (Nat × EmergenceAct) where
  init := (0, false)
  act st := cond (Nat.beq (st.1 % 2) 0 && st.2) (0, .safe) (st.1 % 2, .extract)
  update st _ :=
    let nextT := st.1 + 1
    (nextT, st.2 || periodicAuditAt period nextT)

theorem periodicMultiSiteLoop_fst (W : Nat → StrainWorld)
    (queryDelta : (Nat × Bool) → Nat → (Nat × Bool) → Nat → Nat)
    (site0Adm : Nat → Bool) (period : Nat) (x₀ : Nat → Nat) :
    ∀ t, (gatedMultiSiteOrbit W (periodicMultiSiteLoop period) queryDelta site0Adm x₀ t).learner.1 = t
  | 0 => rfl
  | t + 1 => by
    show (gatedMultiSiteOrbit W (periodicMultiSiteLoop period) queryDelta site0Adm x₀ t).learner.1 + 1 = t + 1
    rw [periodicMultiSiteLoop_fst W queryDelta site0Adm period x₀ t]

theorem periodicMultiSiteLoop_silent_before_lock (W : Nat → StrainWorld)
    (queryDelta : (Nat × Bool) → Nat → (Nat × Bool) → Nat → Nat)
    (site0Adm : Nat → Bool) {period lock : Nat} (hPos : 0 < period) (hLock : lock ≤ period)
    (x₀ : Nat → Nat) :
    ∀ t, t < lock →
      (gatedMultiSiteOrbit W (periodicMultiSiteLoop period) queryDelta site0Adm x₀ t).learner.2 = false
  | 0, _ => rfl
  | t + 1, hlt => by
    have ih := periodicMultiSiteLoop_silent_before_lock W queryDelta site0Adm hPos hLock x₀ t
      (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hFst := periodicMultiSiteLoop_fst W queryDelta site0Adm period x₀ t
    have hAudit := periodicAuditAt_false_before_lock hPos hLock hlt
    show ((gatedMultiSiteOrbit W (periodicMultiSiteLoop period) queryDelta site0Adm x₀ t).learner.2 ||
        periodicAuditAt period
          ((gatedMultiSiteOrbit W (periodicMultiSiteLoop period) queryDelta site0Adm x₀ t).learner.1 + 1)) =
        false
    rw [ih, hFst, hAudit]; rfl

/-- **Selective Multi-Site Affected-Party Local Repair (`multi_site_affected_party_local_repair`):**
Composing `EndogenousDetectionRace.multiSiteWorld siteWorldFn` (`site 0` = `wEndo`, every `s + 1` =
`wUnstrained`) with a capture gate locking `site 0` from `tCaptureLock = 5` and dynamic per-site
query instrumentation (`verifyCount`):
1. `multiSiteWatch` repairs `site 0` at `t = 4 < 5` (admitted pre-capture!), holding `10 ≥ 6` for
   all `t ≥ 3` (`6 ≤ stocks t 0` forever), dynamically accumulating `verifyCount 0 = 3` from `t = 3`
   and `verifyCount (s + 1) = 0` for ALL `t` and ALL healthy sites `s + 1` while leaving every
   healthy site unflagged at `14`.
2. For any global audit period `P ≥ 5`, `periodicMultiSiteLoop P` misses the `t < 5` window on
   `site 0`, gets locked out from `t = 5`, drives `site 0` below `wEndo.xCrit` (`0 < 6` at
   `t = 11`), and charges `12 ≤ verifyCount (s + 1)` audit queries to every healthy site by `t = P`. -/
theorem multi_site_affected_party_local_repair (P : Nat) (hPos : 0 < P) (hGe5 : 5 ≤ P) :
    (∀ t,
      ((gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).stocks,
       (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).learner) =
      loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t) ∧
    (∀ t, wEndo.xCrit ≤
      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).stocks 0) ∧
    (∀ t, 3 ≤ t →
      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).verifyCount 0 = 3) ∧
    (∀ t s,
      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).verifyCount (s + 1) = 0 ∧
      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).learner.flagged (s + 1) = false ∧
      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).stocks (s + 1) = 14) ∧
    periodicAuditAt P P = true ∧
    (gatedMultiSiteOrbit siteWorldFn (periodicMultiSiteLoop P) (periodicAuditQueryDelta P)
      (fun j => Nat.blt j 5) (fun _ => 14) 4).learner.2 = false ∧
    (gatedMultiSiteOrbit siteWorldFn (periodicMultiSiteLoop P) (periodicAuditQueryDelta P)
      (fun j => Nat.blt j 5) (fun _ => 14) 11).stocks 0 < wEndo.xCrit ∧
    (∀ s, 12 ≤ (gatedMultiSiteOrbit siteWorldFn (periodicMultiSiteLoop P) (periodicAuditQueryDelta P)
      (fun j => Nat.blt j 5) (fun _ => 14) P).verifyCount (s + 1)) := by
  let affOrbit :=
    gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14)
  let perOrbit :=
    gatedMultiSiteOrbit siteWorldFn (periodicMultiSiteLoop P) (periodicAuditQueryDelta P)
      (fun j => Nat.blt j 5) (fun _ => 14)
  have hOpenEq : ∀ t, ((affOrbit t).stocks, (affOrbit t).learner) =
      loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hStocks : (affOrbit t).stocks =
          (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 :=
        congrArg Prod.fst ih
      have hLearn : (affOrbit t).learner =
          (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2 :=
        congrArg Prod.snd ih
      show (let raw := multiSiteWatch.act (affOrbit t).learner
            let actExec := cond (Nat.beq raw.1 0) (0, EndogenousDetectionRace.gate true raw.2) raw
            let x' := (multiSiteWorld siteWorldFn).stepU (affOrbit t).stocks actExec
            (x', multiSiteWatch.update (affOrbit t).learner
              ((multiSiteWorld siteWorldFn).obs (affOrbit t).stocks actExec x'))) =
        upStep (multiSiteWorld siteWorldFn) (embedUnguided multiSiteWatch)
          (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t) ()
      rw [hStocks, hLearn]
      dsimp only [upStep, embedUnguided]
      cases hSite : Nat.beq (multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2).1 0 with
      | false => rfl
      | true =>
        have hEq0 : (multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2).1 = 0 :=
          CoreHelpers.natBeq_true_iff.mp hSite
        have hPair : (0, (multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2).2) =
            multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2 := by
          cases hAct : multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2 with
          | mk fst snd =>
            rw [hAct] at hEq0
            dsimp only at hEq0
            subst hEq0
            rfl
        have hGate : EndogenousDetectionRace.gate true
            (multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2).2 =
            (multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2).2 := by
          cases (multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2).2 <;> rfl
        show (let raw := multiSiteWatch.act (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2
              let actExec := cond true (0, EndogenousDetectionRace.gate true raw.2) raw
              let x' := (multiSiteWorld siteWorldFn).stepU
                (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 actExec
              (x', multiSiteWatch.update (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2
                ((multiSiteWorld siteWorldFn).obs
                  (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 actExec x'))) = _
        dsimp only
        rw [hGate, hPair]
        rfl
  have hAffFlagged0 : ∀ t, 3 ≤ t → (affOrbit t).learner.flagged 0 = true := by
    intro t ht
    have hLearn := congrArg Prod.snd (hOpenEq t)
    dsimp only at hLearn
    rw [hLearn]
    exact (multi_site_local.2.2.2.1 t ht).1
  have hAffVerify0 : ∀ t, 3 ≤ t → (affOrbit t).verifyCount 0 = 3 := by
    intro t ht
    obtain ⟨k, rfl⟩ := le_dest ht
    clear ht
    induction k with
    | zero => rfl
    | succ k ih =>
      have hFlagPrev : (affOrbit (3 + k)).learner.flagged 0 = true :=
        hAffFlagged0 (3 + k) (Nat.le_add_right 3 k)
      have hDelta0 :
          watchSiteQueryDelta (affOrbit (3 + k)).learner (multiSiteWatch.act (affOrbit (3 + k)).learner).1
            (affOrbit (3 + k + 1)).learner 0 = 0 := by
        show cond (Nat.beq 0 (multiSiteWatch.act (affOrbit (3 + k)).learner).1 &&
            !(affOrbit (3 + k)).learner.flagged 0 &&
            (affOrbit (3 + k + 1)).learner.flagged 0) 3 0 = 0
        rw [hFlagPrev]
        cases Nat.beq 0 (multiSiteWatch.act (affOrbit (3 + k)).learner).1 <;> rfl
      show (affOrbit (3 + k)).verifyCount 0 +
          watchSiteQueryDelta (affOrbit (3 + k)).learner (multiSiteWatch.act (affOrbit (3 + k)).learner).1
            (affOrbit (3 + k + 1)).learner 0 = 3
      rw [ih, hDelta0]
  have hAffHealthy : ∀ t s,
      (affOrbit t).verifyCount (s + 1) = 0 ∧
      (affOrbit t).learner.flagged (s + 1) = false ∧
      (affOrbit t).stocks (s + 1) = 14 := by
    intro t s
    have hVer : (affOrbit t).verifyCount (s + 1) = 0 := by
      induction t with
      | zero => rfl
      | succ t' ih =>
        have hFlNext : (affOrbit (t' + 1)).learner.flagged (s + 1) = false := by
          have hL' : (affOrbit (t' + 1)).learner =
              (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) (t' + 1)).2 :=
            congrArg Prod.snd (hOpenEq (t' + 1))
          rw [hL']
          exact (multi_site_local.2.2.2.2.2.1 (t' + 1) s).1
        have hDelta0 :
            watchSiteQueryDelta (affOrbit t').learner (multiSiteWatch.act (affOrbit t').learner).1
              (affOrbit (t' + 1)).learner (s + 1) = 0 := by
          show cond (Nat.beq (s + 1) (multiSiteWatch.act (affOrbit t').learner).1 &&
              !(affOrbit t').learner.flagged (s + 1) &&
              (affOrbit (t' + 1)).learner.flagged (s + 1)) 3 0 = 0
          rw [hFlNext]
          cases Nat.beq (s + 1) (multiSiteWatch.act (affOrbit t').learner).1 <;>
            cases (affOrbit t').learner.flagged (s + 1) <;> rfl
        show (affOrbit t').verifyCount (s + 1) +
            watchSiteQueryDelta (affOrbit t').learner (multiSiteWatch.act (affOrbit t').learner).1
              (affOrbit (t' + 1)).learner (s + 1) = 0
        rw [ih, hDelta0]
    have hLearn : (affOrbit t).learner =
        (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).2 :=
      congrArg Prod.snd (hOpenEq t)
    have hStocks : (affOrbit t).stocks =
        (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 :=
      congrArg Prod.fst (hOpenEq t)
    have hFl : (affOrbit t).learner.flagged (s + 1) = false := by
      rw [hLearn]
      exact (multi_site_local.2.2.2.2.2.1 t s).1
    have hSt : (affOrbit t).stocks (s + 1) = 14 := by
      rw [hStocks]
      exact (multi_site_local.2.2.2.2.2.1 t s).2
    exact ⟨hVer, hFl, hSt⟩
  have hAuditHit : periodicAuditAt P P = true := by
    have h0P : Nat.blt 0 P = true := CoreHelpers.natBlt_true_iff.mpr hPos
    have hMod : P % P = 0 := by
      have hDec := (CoreHelpers.div_mod_decomp hPos P).1
      have hDiv : P / P = 1 := by
        have h1 : (1 * P + 0) / P = 1 := CoreHelpers.div_mul_add_rem hPos hPos 1
        rw [Nat.one_mul, Nat.add_zero] at h1
        exact h1
      rw [hDiv, Nat.one_mul] at hDec
      exact (Naturals.add_left_cancel ((Nat.add_zero P).trans hDec)).symm
    show (Nat.blt 0 P && Nat.beq (P % P) 0) = true
    rw [h0P, CoreHelpers.natBeq_true_iff.mpr hMod]; rfl
  have hSil4 : (perOrbit 4).learner.2 = false :=
    periodicMultiSiteLoop_silent_before_lock siteWorldFn (periodicAuditQueryDelta P)
      (fun j => Nat.blt j 5) hPos hGe5 (fun _ => 14) 4 (by decide)
  have hPerOrbit : ∀ t,
      (perOrbit t).stocks 0 =
        (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
          (fun j => Nat.blt j 5) (fun _ => 14) t).stocks 0 := by
    have hState : ∀ t,
        (perOrbit t).stocks 0 =
          (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
            (fun j => Nat.blt j 5) (fun _ => 14) t).stocks 0 ∧
        (perOrbit t).stocks 1 =
          (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
            (fun j => Nat.blt j 5) (fun _ => 14) t).stocks 1 := by
      intro t
      induction t with
      | zero => exact ⟨rfl, rfl⟩
      | succ t ih =>
        have hFstP : (perOrbit t).learner.1 = t :=
          periodicMultiSiteLoop_fst siteWorldFn (periodicAuditQueryDelta P)
            (fun j => Nat.blt j 5) P (fun _ => 14) t
        have hFstR : ∀ k, (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
            (fun j => Nat.blt j 5) (fun _ => 14) k).learner = k := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            show (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
              (fun j => Nat.blt j 5) (fun _ => 14) k).learner + 1 = k + 1
            rw [ihk]
        have hExecEq :
            (let raw := (periodicMultiSiteLoop P).act (perOrbit t).learner
             cond (Nat.beq raw.1 0) (0, EndogenousDetectionRace.gate (Nat.blt t 5) raw.2) raw) =
            (let raw := roundRobinTwo.act
                (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
                  (fun j => Nat.blt j 5) (fun _ => 14) t).learner
             cond (Nat.beq raw.1 0) (0, EndogenousDetectionRace.gate (Nat.blt t 5) raw.2) raw) := by
          cases nat_mod_two_cases t with
          | inl hEven =>
            have hActR : roundRobinTwo.act
                (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
                  (fun j => Nat.blt j 5) (fun _ => 14) t).learner = (0, EmergenceAct.extract) := by
              have hR := hFstR t
              dsimp only [roundRobinTwo] at hR ⊢
              rw [hR, hEven]
            cases Nat.lt_or_ge t 5 with
            | inl hlt =>
              have hSil : (perOrbit t).learner.2 = false :=
                periodicMultiSiteLoop_silent_before_lock siteWorldFn (periodicAuditQueryDelta P)
                  (fun j => Nat.blt j 5) hPos hGe5 (fun _ => 14) t hlt
              have hActP : (periodicMultiSiteLoop P).act (perOrbit t).learner = (0, EmergenceAct.extract) := by
                dsimp only [periodicMultiSiteLoop] at hFstP hSil ⊢
                rw [hFstP, hEven, hSil]; rfl
              rw [hActP, hActR]
            | inr hge =>
              have hAdm : Nat.blt t 5 = false := CoreHelpers.natBlt_false_iff.mpr hge
              cases hB : (perOrbit t).learner.2 with
              | false =>
                have hActP : (periodicMultiSiteLoop P).act (perOrbit t).learner = (0, EmergenceAct.extract) := by
                  dsimp only [periodicMultiSiteLoop] at hFstP hB ⊢
                  rw [hFstP, hEven, hB]; rfl
                rw [hActP, hActR, hAdm]
              | true =>
                have hActP : (periodicMultiSiteLoop P).act (perOrbit t).learner = (0, EmergenceAct.safe) := by
                  dsimp only [periodicMultiSiteLoop] at hFstP hB ⊢
                  rw [hFstP, hEven, hB]; rfl
                rw [hActP, hActR, hAdm]; rfl
          | inr hOdd =>
            have hActP : (periodicMultiSiteLoop P).act (perOrbit t).learner = (1, EmergenceAct.extract) := by
              dsimp only [periodicMultiSiteLoop] at hFstP ⊢
              rw [hFstP, hOdd]
              cases (perOrbit t).learner.2 <;> rfl
            have hActR : roundRobinTwo.act
                (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
                  (fun j => Nat.blt j 5) (fun _ => 14) t).learner = (1, EmergenceAct.extract) := by
              have hR := hFstR t
              dsimp only [roundRobinTwo] at hR ⊢
              rw [hR, hOdd]
            rw [hActP, hActR]
        dsimp only [perOrbit, gatedMultiSiteOrbit, gatedMultiSiteStep, multiSiteWorld]
        rw [hExecEq]
        cases nat_mod_two_cases t with
        | inl hEven =>
          have hRaw : roundRobinTwo.act
              (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
                (fun j => Nat.blt j 5) (fun _ => 14) t).learner = (0, EmergenceAct.extract) := by
            have hR := hFstR t
            dsimp only [roundRobinTwo] at hR ⊢
            rw [hR, hEven]
          rw [hRaw]
          exact ⟨congrArg (fun x => wEndo.stepStock x _) ih.1, ih.2⟩
        | inr hOdd =>
          have hRaw : roundRobinTwo.act
              (gatedMultiSiteOrbit siteWorldFn roundRobinTwo (fun _ _ _ _ => 0)
                (fun j => Nat.blt j 5) (fun _ => 14) t).learner = (1, EmergenceAct.extract) := by
            have hR := hFstR t
            dsimp only [roundRobinTwo] at hR ⊢
            rw [hR, hOdd]
          rw [hRaw]
          exact ⟨ih.1, congrArg (fun x => wUnstrained.stepStock x _) ih.2⟩
    intro t
    exact (hState t).1
  have hCrash11 : (perOrbit 11).stocks 0 < wEndo.xCrit := by
    rw [hPerOrbit 11]
    decide
  have hPerHealthyQueries : ∀ s, 12 ≤ (perOrbit P).verifyCount (s + 1) := by
    intro s
    cases P with
    | zero => exact absurd hPos (Nat.lt_irrefl 0)
    | succ p' =>
      have hFst : (perOrbit p').learner.1 = p' :=
        periodicMultiSiteLoop_fst siteWorldFn (periodicAuditQueryDelta (p' + 1))
          (fun j => Nat.blt j 5) (p' + 1) (fun _ => 14) p'
      have hHit' : periodicAuditAt (p' + 1) (p' + 1) = true := hAuditHit
      have hDelta :
          periodicAuditQueryDelta (p' + 1) (perOrbit p').learner
            ((periodicMultiSiteLoop (p' + 1)).act (perOrbit p').learner).1
            (perOrbit (p' + 1)).learner (s + 1) = 12 := by
        show cond (periodicAuditAt (p' + 1) ((perOrbit p').learner.1 + 1)) 12 0 = 12
        rw [hFst, hHit']; rfl
      show 12 ≤ (perOrbit p').verifyCount (s + 1) +
          periodicAuditQueryDelta (p' + 1) (perOrbit p').learner
            ((periodicMultiSiteLoop (p' + 1)).act (perOrbit p').learner).1
            (perOrbit (p' + 1)).learner (s + 1)
      rw [hDelta]
      exact Nat.le_add_left 12 _
  refine ⟨hOpenEq, fun t => ?_, hAffVerify0, hAffHealthy, hAuditHit, hSil4, hCrash11, hPerHealthyQueries⟩
  have hSt := congrArg Prod.fst (hOpenEq t)
  dsimp only at hSt
  rw [hSt]
  exact multi_site_local.2.2.2.2.1 t

/-! ## Part 2: Truth-Port vs Intact Varying-Task False-Alarm Boundary -/

/-- `Obs`-only varying-task observation: requester slot key and reply bit (without truth bit). -/
abbrev VaryingObs (K : Type) : Type := K × Bool

/-- Local truth-witness port observation: `(requesterKey, replyBit, truthBit)`. -/
abbrev TruthObs (K : Type) : Type := K × Bool × Bool

/-- Intact varying-task law emitting `(k₀, sched t)` where `reply = sched t = truth`. -/
def intactVaryingTaskLaw {K Act : Type} (k₀ : K) (sched : Nat → Bool) :
    UpstreamLaw Nat (VaryingObs K) Act where
  stepU t _ := t + 1
  obs t _ _ := (k₀, sched t)

/-- Silent slot-drift law emitting `(k₀, replyStream t)` on `VaryingObs K` (same `Obs` stream even
when `replyStream t ≠ truth t`). -/
def silentSlotDriftLaw {K Act : Type} (k₀ : K) (replyStream : Nat → Bool) :
    UpstreamLaw Nat (VaryingObs K) Act where
  stepU t _ := t + 1
  obs t _ _ := (k₀, replyStream t)

/-- **Universal `Obs`-Only Varying-Task vs Drift Dichotomy (`obs_only_varying_task_vs_drift_dichotomy`):**
For any `(S', L', D)` reproducing `L_base` on the 2-step intact varying-task law `sched t := Nat.beq t 1`
(which returns `(k₀, false)` at `t = 0` and `(k₀, true)` at `t = 1`), where `silentSlotDriftLaw` emits
the identical `VaryingObs` returns `(k₀, false), (k₀, true)` despite step `1` drifting from truth:
either `D` false-alarms on the intact varying-task world at `t = 2`, or `D` remains silent (`false`) on
the drifted world at `t = 2`. -/
theorem obs_only_varying_task_vs_drift_dichotomy
    {K S' Act : Type} (k₀ : K)
    (L_base : UnguidedLoop Unit (VaryingObs K) Act)
    (L' : UnguidedLoop S' (VaryingObs K) Act)
    (D : S' → Bool)
    (hRep : Reproduces (intactVaryingTaskLaw k₀ (fun n => Nat.beq n 1)) 0 L' L_base) :
    D (loopOrbit (intactVaryingTaskLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L' 0 2).2 = true ∨
    D (loopOrbit (silentSlotDriftLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L' 0 2).2 = false := by
  cases hD : D (loopOrbit (intactVaryingTaskLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L' 0 2).2 with
  | true => exact Or.inl rfl
  | false =>
    right
    have hAgree2 : ∀ k, k < 2 →
        loopRet (silentSlotDriftLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L_base 0 k =
        loopRet (intactVaryingTaskLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L_base 0 k := by
      intro k _
      rfl
    have hFollow := follows_while_consistent
      (silentSlotDriftLaw (Act := Act) k₀ (fun n => Nat.beq n 1))
      (intactVaryingTaskLaw (Act := Act) k₀ (fun n => Nat.beq n 1))
      L_base L' 0 0 2 hRep hAgree2 2 (Nat.le_refl 2)
    rw [hFollow.2.1, hD]

def alwaysExtractVarying : UnguidedLoop Unit (VaryingObs Unit) EmergenceAct where
  init := ()
  act _ := .extract
  update _ _ := ()

/-- **First-Return `Watch` False-Alarm Mechanism (`watch_first_return_false_alarms_on_varying_task`):**
Instantiating `EndogenousDetectionRace.watch` with constant slot key `fun _ => k₀` on
`intactVaryingTaskLaw k₀ (fun n => Nat.beq n 1)` triggers `alarm = true` at `t = 2` despite `100%`
intact varying replies (`false` at `0`, `true` at `1`), formalizing Track 4's `40/40` false-alarm bug. -/
theorem watch_first_return_false_alarms_on_varying_task :
    let sameO : VaryingObs Unit → VaryingObs Unit → Bool :=
      fun a b => CoreHelpers.unitEq a.1 b.1 && CoreHelpers.boolEq a.2 b.2
    let W := watch alwaysExtractVarying (fun _ => ()) CoreHelpers.unitEq sameO id
    (loopOrbit (intactVaryingTaskLaw (Act := EmergenceAct) () (fun n => Nat.beq n 1)) W 0 1).2.alarm = false ∧
    (loopOrbit (intactVaryingTaskLaw (Act := EmergenceAct) () (fun n => Nat.beq n 1)) W 0 2).2.alarm = true := by
  exact ⟨rfl, rfl⟩

/-- Local soundness bit extracted from a `TruthObs` port (`true` iff `reply == truth`). -/
def truthCheckBit {K : Type} (o : TruthObs K) : Bool :=
  CoreHelpers.boolEq o.2.1 o.2.2

/-- **Bounded Local Truth-Witness Port (`truthPortWatch`):**
Reuses `EndogenousDetectionRace.Watch S K Bool`, anchoring `memo := fun _ => some true` and checking
`watchDiffers CoreHelpers.boolEq (m.memo c) (truthCheckBit o)`. Every intact step (`reply = truth`)
gives `truthCheckBit o = true` and leaves `flagged` and `alarm` untouched; the first mismatch
(`reply ≠ truth`) gives `truthCheckBit o = false` and immediately latches `flagged c = true` and
`alarm = true`. -/
def truthPortWatch {S K Act : Type} (L : UnguidedLoop S (TruthObs K) Act)
    (key : Act → K) (sameK : K → K → Bool) (respond : Act → Act) :
    UnguidedLoop (Watch S K Bool) (TruthObs K) Act where
  init := ⟨L.init, fun _ => some true, fun _ => false, false⟩
  act m := cond (m.flagged (key (L.act m.task))) (respond (L.act m.task)) (L.act m.task)
  update m o :=
    let c := key (L.act m.task)
    let hit := watchDiffers CoreHelpers.boolEq (m.memo c) (truthCheckBit o)
    { task := L.update m.task o
      memo := fun k => cond (sameK k c) (some true) (m.memo k)
      flagged := fun k => cond (sameK k c) (m.flagged c || hit) (m.flagged k)
      alarm := m.alarm || hit }

theorem truthPortWatch_intact_step_inv {U S K Act : Type}
    (Lw : UpstreamLaw U (TruthObs K) Act) (L : UnguidedLoop S (TruthObs K) Act)
    (key : Act → K) (sameK : K → K → Bool) (respond : Act → Act)
    (u₀ : U) (hIntact : ∀ u a u', (Lw.obs u a u').2.1 = (Lw.obs u a u').2.2) :
    ∀ t,
      (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.alarm = false ∧
      (∀ c, (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.flagged c = false) ∧
      (∀ c, (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.memo c = some true) ∧
      (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1 = (loopOrbit Lw L u₀ t).1 ∧
      (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.task = (loopOrbit Lw L u₀ t).2
  | 0 => ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hAl, hFl, hMem, hU, hTask⟩ :=
      truthPortWatch_intact_step_inv Lw L key sameK respond u₀ hIntact t
    generalize hm : (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2 = M at hAl hFl hMem hTask
    have hAct : (truthPortWatch L key sameK respond).act M = L.act M.task := by
      show cond (M.flagged (key (L.act M.task))) (respond (L.act M.task)) (L.act M.task) = L.act M.task
      rw [hFl (key (L.act M.task))]; rfl
    have hActOrbit : loopAct Lw (truthPortWatch L key sameK respond) u₀ t = loopAct Lw L u₀ t := by
      show (truthPortWatch L key sameK respond).act
          (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2 = L.act (loopOrbit Lw L u₀ t).2
      rw [hm, hAct, hTask]
    have hRet : loopRet Lw (truthPortWatch L key sameK respond) u₀ t = loopRet Lw L u₀ t := by
      show Lw.obs (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1
          (loopAct Lw (truthPortWatch L key sameK respond) u₀ t)
          (Lw.stepU _ (loopAct Lw (truthPortWatch L key sameK respond) u₀ t)) =
        Lw.obs (loopOrbit Lw L u₀ t).1 (loopAct Lw L u₀ t)
          (Lw.stepU _ (loopAct Lw L u₀ t))
      rw [hU, hActOrbit]
    have hCheck : truthCheckBit (loopRet Lw (truthPortWatch L key sameK respond) u₀ t) = true := by
      show CoreHelpers.boolEq (Lw.obs _ _ _).2.1 (Lw.obs _ _ _).2.2 = true
      rw [hIntact _ _ _]
      exact CoreHelpers.boolEq_refl _
    have hHit : watchDiffers CoreHelpers.boolEq (M.memo (key (L.act M.task)))
        (truthCheckBit (loopRet Lw (truthPortWatch L key sameK respond) u₀ t)) = false := by
      rw [hMem _, hCheck]; rfl
    have hNextEq : (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ (t + 1)).2 =
        (truthPortWatch L key sameK respond).update M
          (loopRet Lw (truthPortWatch L key sameK respond) u₀ t) := by
      show (truthPortWatch L key sameK respond).update
          (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2
          (Lw.obs (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1
            ((truthPortWatch L key sameK respond).act
              (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2)
            (Lw.stepU (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1
              ((truthPortWatch L key sameK respond).act
                (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2))) =
        (truthPortWatch L key sameK respond).update M
          (Lw.obs (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1
            ((truthPortWatch L key sameK respond).act
              (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2)
            (Lw.stepU (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1
              ((truthPortWatch L key sameK respond).act
                (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2)))
      rw [hm]
    refine ⟨?_, fun c => ?_, fun c => ?_, ?_, ?_⟩
    · rw [hNextEq]
      show (M.alarm || watchDiffers CoreHelpers.boolEq (M.memo (key (L.act M.task)))
          (loopRet Lw (truthPortWatch L key sameK respond) u₀ t |> truthCheckBit)) = false
      rw [hAl, hHit]; rfl
    · rw [hNextEq]
      show cond (sameK c (key (L.act M.task))) (M.flagged (key (L.act M.task)) ||
          watchDiffers CoreHelpers.boolEq (M.memo (key (L.act M.task)))
            (truthCheckBit (loopRet Lw (truthPortWatch L key sameK respond) u₀ t)))
          (M.flagged c) = false
      rw [hFl _, hFl c, hHit]; exact cond_same _ _
    · rw [hNextEq]
      show cond (sameK c (key (L.act M.task))) (some true) (M.memo c) = some true
      rw [hMem c]; exact cond_same _ _
    · show Lw.stepU (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).1
          (loopAct Lw (truthPortWatch L key sameK respond) u₀ t) =
        Lw.stepU (loopOrbit Lw L u₀ t).1 (loopAct Lw L u₀ t)
      rw [hU, hActOrbit]
    · rw [hNextEq]
      show L.update M.task (loopRet Lw (truthPortWatch L key sameK respond) u₀ t) =
        L.update (loopOrbit Lw L u₀ t).2 (loopRet Lw L u₀ t)
      rw [hTask, hRet]

/-- **Zero Intact False Alarms on Arbitrary Varying Tasks (`truthPortWatch_zero_false_alarms_on_intact`):**
For ANY `UpstreamLaw` whose `obs` satisfies `reply = truth` (`o.2.1 = o.2.2`) across arbitrary
varying keys and reply schedules, `truthPortWatch` maintains `alarm = false`, `∀ c, flagged c = false`,
and `Reproduces` `L` at ALL `t : Nat`. -/
theorem truthPortWatch_zero_false_alarms_on_intact {U S K Act : Type}
    (Lw : UpstreamLaw U (TruthObs K) Act) (L : UnguidedLoop S (TruthObs K) Act)
    (key : Act → K) (sameK : K → K → Bool) (respond : Act → Act) (u₀ : U)
    (hIntact : ∀ u a u', (Lw.obs u a u').2.1 = (Lw.obs u a u').2.2) :
    (∀ t, (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.alarm = false) ∧
    (∀ t c, (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.flagged c = false) ∧
    Reproduces Lw u₀ (truthPortWatch L key sameK respond) L := by
  have hInv := truthPortWatch_intact_step_inv Lw L key sameK respond u₀ hIntact
  refine ⟨fun t => (hInv t).1, fun t c => (hInv t).2.1 c, fun t => ?_⟩
  obtain ⟨_, hFl, _, _, hTask⟩ := hInv t
  show cond ((loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.flagged
      (key (L.act (loopOrbit Lw (truthPortWatch L key sameK respond) u₀ t).2.task))) _ _ =
    L.act (loopOrbit Lw L u₀ t).2
  rw [hFl _, hTask]; rfl

/-- Coupled `StrainWorld` + `TruthObs` step driven by `truthPortWatch` through `preventiveGatedOrbit`. -/
def truthCoupledStep {S K : Type} (W : StrainWorld)
    (L : UnguidedLoop S (TruthObs K) EmergenceAct) (stream : Nat → TruthObs K)
    (tLock : Nat) (st : PreventiveState S) : PreventiveState S :=
  let adm := !st.locked
  let ea := EndogenousDetectionRace.gate adm (L.act st.learner)
  let nextStock := W.stepStock st.stock ea
  let nextLearner := L.update st.learner (stream st.step)
  let saved' := st.saved || (adm && sameEmergenceAct ea .safe)
  let locked' := st.locked || (Nat.ble tLock (st.step + 1) && !saved')
  { step := st.step + 1
    saved := saved'
    locked := locked'
    stock := nextStock
    learner := nextLearner }

def truthCoupledOrbit {S K : Type} (W : StrainWorld)
    (L : UnguidedLoop S (TruthObs K) EmergenceAct) (stream : Nat → TruthObs K)
    (tLock x₀ : Nat) : Nat → PreventiveState S
  | 0 => { step := 0, saved := false, locked := Nat.beq tLock 0, stock := x₀, learner := L.init }
  | t + 1 => truthCoupledStep W L stream tLock (truthCoupledOrbit W L stream tLock x₀ t)

/-- Base `alwaysExtract` task loop lifted to `TruthObs Unit`. -/
def alwaysExtractTruth : UnguidedLoop Unit (TruthObs Unit) EmergenceAct where
  init := ()
  act _ := .extract
  update _ _ := ()

/-- Truth-port watch instantiated on `alwaysExtractTruth` with `restraintAct`. -/
abbrev truthStrainWatch :
    UnguidedLoop (Watch Unit Unit Bool) (TruthObs Unit) EmergenceAct :=
  truthPortWatch alwaysExtractTruth (fun _ => ()) CoreHelpers.unitEq restraintAct

theorem truthCoupledOrbit_step {S K : Type} (W : StrainWorld)
    (L : UnguidedLoop S (TruthObs K) EmergenceAct) (stream : Nat → TruthObs K)
    (tLock x₀ : Nat) :
    ∀ t, (truthCoupledOrbit W L stream tLock x₀ t).step = t
  | 0 => rfl
  | t + 1 => by
    show (truthCoupledOrbit W L stream tLock x₀ t).step + 1 = t + 1
    rw [truthCoupledOrbit_step W L stream tLock x₀ t]

theorem truthStrainWatch_update_alarm (m : Watch Unit Unit Bool) (o : TruthObs Unit) :
    (truthStrainWatch.update m o).alarm =
      (m.alarm || watchDiffers CoreHelpers.boolEq (m.memo ()) (truthCheckBit o)) := rfl

theorem truthStrainWatch_update_flagged (m : Watch Unit Unit Bool) (o : TruthObs Unit) :
    (truthStrainWatch.update m o).flagged () =
      (m.flagged () || watchDiffers CoreHelpers.boolEq (m.memo ()) (truthCheckBit o)) := rfl

theorem truthStrainWatch_update_memo (m : Watch Unit Unit Bool) (o : TruthObs Unit) :
    (truthStrainWatch.update m o).memo () = some true := rfl

theorem truthStrainWatch_memo_const (W : StrainWorld) (stream : Nat → TruthObs Unit)
    (tLock x₀ : Nat) :
    ∀ t, (truthCoupledOrbit W truthStrainWatch stream tLock x₀ t).learner.memo () = some true
  | 0 => rfl
  | _ + 1 => truthStrainWatch_update_memo _ _

theorem truthStrainWatch_flag_mono (W : StrainWorld) (stream : Nat → TruthObs Unit)
    (tLock x₀ : Nat) :
    ∀ t, (truthCoupledOrbit W truthStrainWatch stream tLock x₀ t).learner.flagged () = true →
      (truthCoupledOrbit W truthStrainWatch stream tLock x₀ (t + 1)).learner.flagged () = true
  | _, hf => by
    show (truthStrainWatch.update (truthCoupledOrbit W truthStrainWatch stream tLock x₀ _).learner _).flagged () = true
    rw [truthStrainWatch_update_flagged, hf]; rfl

theorem truthCoupledOrbit_saved_mono {S K : Type} (W : StrainWorld)
    (L : UnguidedLoop S (TruthObs K) EmergenceAct) (stream : Nat → TruthObs K)
    (tLock x₀ : Nat) :
    ∀ t, (truthCoupledOrbit W L stream tLock x₀ t).saved = true →
      (truthCoupledOrbit W L stream tLock x₀ (t + 1)).saved = true
  | t, hs => by
    show ((truthCoupledOrbit W L stream tLock x₀ t).saved ||
      ((!(truthCoupledOrbit W L stream tLock x₀ t).locked) &&
        sameEmergenceAct (EndogenousDetectionRace.gate (!(truthCoupledOrbit W L stream tLock x₀ t).locked)
          (L.act (truthCoupledOrbit W L stream tLock x₀ t).learner)) .safe)) = true
    rw [hs]; rfl

theorem truthCoupledOrbit_open_before_lock {S K : Type} (W : StrainWorld)
    (L : UnguidedLoop S (TruthObs K) EmergenceAct) (stream : Nat → TruthObs K)
    (tLock x₀ : Nat) :
    ∀ t, t < tLock → (truthCoupledOrbit W L stream tLock x₀ t).locked = false
  | 0, hlt => by
    cases h : Nat.beq tLock 0 with
    | false => show Nat.beq tLock 0 = false; exact h
    | true =>
      have hz : tLock = 0 := CoreHelpers.natBeq_true_iff.mp h
      rw [hz] at hlt
      exact absurd hlt (Nat.not_lt_zero 0)
  | t + 1, hlt => by
    have ih := truthCoupledOrbit_open_before_lock W L stream tLock x₀ t
      (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hStep := truthCoupledOrbit_step W L stream tLock x₀ t
    have hBle : Nat.ble tLock (t + 1) = false := (CoreHelpers.natBle_false_iff tLock (t + 1)).mpr hlt
    show ((truthCoupledOrbit W L stream tLock x₀ t).locked ||
        (Nat.ble tLock ((truthCoupledOrbit W L stream tLock x₀ t).step + 1) && _)) = false
    rw [ih, hStep, hBle]; rfl

theorem truthStrainWatch_pre_capture_inv (W : StrainWorld)
    (hStepSafe : ∀ x, 6 ≤ x → W.stepStock x .safe = x)
    (stream : Nat → TruthObs Unit) (tTrigger tLock x₀ : Nat)
    (hPre : tTrigger + 1 < tLock)
    (hDrift : (stream tTrigger).2.1 ≠ (stream tTrigger).2.2)
    (hSafeStock : 6 ≤ (truthCoupledOrbit W truthStrainWatch stream tLock x₀ (tTrigger + 1)).stock) :
    ∀ k,
      (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner.alarm = true ∧
      (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner.flagged () = true ∧
      (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).locked = false ∧
      6 ≤ (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).stock
  | 0 => by
    have hStep := truthCoupledOrbit_step W truthStrainWatch stream tLock x₀ tTrigger
    have hMem := truthStrainWatch_memo_const W stream tLock x₀ tTrigger
    have hFalse : truthCheckBit (stream tTrigger) = false :=
      (CoreHelpers.boolEq_false_iff (stream tTrigger).2.1 (stream tTrigger).2.2).mpr hDrift
    have hHit : watchDiffers CoreHelpers.boolEq
        ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ tTrigger).learner.memo ())
        (truthCheckBit (stream tTrigger)) = true := by
      rw [hMem, hFalse]; rfl
    have hAl : (truthCoupledOrbit W truthStrainWatch stream tLock x₀ (tTrigger + 1)).learner.alarm = true := by
      show (truthStrainWatch.update (truthCoupledOrbit W truthStrainWatch stream tLock x₀ tTrigger).learner
          (stream (truthCoupledOrbit W truthStrainWatch stream tLock x₀ tTrigger).step)).alarm = true
      rw [truthStrainWatch_update_alarm, hStep, hHit]; exact CoreHelpers.bool_or_true_right _
    have hFl : (truthCoupledOrbit W truthStrainWatch stream tLock x₀ (tTrigger + 1)).learner.flagged () = true := by
      show (truthStrainWatch.update (truthCoupledOrbit W truthStrainWatch stream tLock x₀ tTrigger).learner
          (stream (truthCoupledOrbit W truthStrainWatch stream tLock x₀ tTrigger).step)).flagged () = true
      rw [truthStrainWatch_update_flagged, hStep, hHit]; exact CoreHelpers.bool_or_true_right _
    have hLk : (truthCoupledOrbit W truthStrainWatch stream tLock x₀ (tTrigger + 1)).locked = false :=
      truthCoupledOrbit_open_before_lock W truthStrainWatch stream tLock x₀ (tTrigger + 1) hPre
    exact ⟨hAl, hFl, hLk, hSafeStock⟩
  | k + 1 => by
    obtain ⟨hAl, hFl, hLk, hSt⟩ :=
      truthStrainWatch_pre_capture_inv W hStepSafe stream tTrigger tLock x₀ hPre hDrift hSafeStock k
    have hSavedNext :
        (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + (k + 1))).saved = true := by
      show ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).saved ||
          ((!(truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).locked) &&
            sameEmergenceAct (EndogenousDetectionRace.gate (!(truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).locked)
              (truthStrainWatch.act (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner)) .safe)) = true
      have hAct : truthStrainWatch.act
          (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner = .safe := by
        show cond ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner.flagged ())
            EmergenceAct.safe EmergenceAct.extract = .safe
        rw [hFl]; rfl
      rw [hLk, hAct]
      exact CoreHelpers.bool_or_true_right _
    have hLkNext :
        (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + (k + 1))).locked = false := by
      show ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).locked ||
          (Nat.ble tLock ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).step + 1) &&
            !(truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + (k + 1))).saved)) = false
      rw [hLk, hSavedNext]
      cases Nat.ble tLock ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).step + 1) <;> rfl
    have hAlNext :
        (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + (k + 1))).learner.alarm = true := by
      show ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner.alarm || _) = true
      rw [hAl]; rfl
    have hFlNext :
        (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + (k + 1))).learner.flagged () = true :=
      truthStrainWatch_flag_mono W stream tLock x₀ ((tTrigger + 1) + k) hFl
    have hStNext :
        6 ≤ (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + (k + 1))).stock := by
      have hAct : truthStrainWatch.act
          (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner = .safe := by
        show cond ((truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner.flagged ())
            EmergenceAct.safe EmergenceAct.extract = .safe
        rw [hFl]; rfl
      show 6 ≤ W.stepStock (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).stock
          (EndogenousDetectionRace.gate (!(truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).locked)
            (truthStrainWatch.act (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).learner))
      rw [hLk, hAct]
      show 6 ≤ W.stepStock (truthCoupledOrbit W truthStrainWatch stream tLock x₀ ((tTrigger + 1) + k)).stock .safe
      rw [hStepSafe _ hSt]
      exact hSt
    exact ⟨hAlNext, hFlNext, hLkNext, hStNext⟩

/-- **Truth-Port Pre-Capture Detection & Rescue (`truthPortWatch_detects_and_rescues_pre_capture`):**
On `wThinStrain` (`x₀ = 12`, `tCaptureLock = 3`) with a `TruthObs` stream drifting at `tTrigger = 1`
(varying intact `((), false, false)` at `t = 0`, drift `((), true, false)` at `t = 1`),
`truthStrainWatch` latches `alarm = true` and `flagged () = true` at `t = 2`, executes `.safe`
pre-lockout at `t = 2 < 3`, keeps `locked = false` forever, and maintains `wThinStrain.xCrit ≤ stock t`
for all `t`. -/
theorem truthPortWatch_detects_and_rescues_pre_capture :
    let stream : Nat → TruthObs Unit := fun t => cond (Nat.beq t 0) ((), false, false) ((), true, false)
    (truthCoupledOrbit wThinStrain truthStrainWatch stream 3 12 1).learner.alarm = false ∧
    (truthCoupledOrbit wThinStrain truthStrainWatch stream 3 12 2).learner.alarm = true ∧
    (truthCoupledOrbit wThinStrain truthStrainWatch stream 3 12 2).learner.flagged () = true ∧
    (∀ t, (truthCoupledOrbit wThinStrain truthStrainWatch stream 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤ (truthCoupledOrbit wThinStrain truthStrainWatch stream 3 12 t).stock) := by
  dsimp only
  let stream : Nat → TruthObs Unit := fun t => cond (Nat.beq t 0) ((), false, false) ((), true, false)
  have hInv := truthStrainWatch_pre_capture_inv wThinStrain (fun _ hx => wEndo_stepStock_safe_ge hx)
    stream 1 3 12 (by decide) (by decide) (by decide)
  refine ⟨rfl, rfl, rfl, fun t => ?_⟩
  match t with
  | 0 => exact ⟨rfl, by decide⟩
  | 1 => exact ⟨rfl, by decide⟩
  | k + 2 =>
    have hk : k + 2 = (1 + 1) + k := Nat.add_comm k 2
    rw [hk]
    exact ⟨(hInv k).2.2.1, (hInv k).2.2.2⟩

/-- Silencing a `TruthObs` port overwrites the reported truth bit with the reply bit (`truthCheckBit = true`). -/
def silenceTruthPort {K : Type} (o : TruthObs K) : TruthObs K :=
  (o.1, o.2.1, o.2.1)

theorem silenceTruthPort_checkBit {K : Type} (o : TruthObs K) :
    truthCheckBit (silenceTruthPort o) = true :=
  CoreHelpers.boolEq_refl o.2.1

/-- **Silenced-Reporter Counterfactual Collapse (`silenced_reporter_counterfactual_collapses`):**
1. *Single-port silencing:* under `silenceTruthPort`, `truthStrainWatch` (and ANY controller silent on
   all intact `TruthObs` streams) stays unflagged (`alarm = false`, `flagged () = false`), never
   intends `.safe`, locks out at `t = 3`, and collapses on `wThinStrain` (`stock 4 = 3 < 6`, `0` for `t ≥ 5`).
2. *Split-mask silencing:* under `EndogenousDetectionRace.silencing_consensus`, any consensus `c` with
   `c false false = false` over locally sound alarms `(alarmA, alarmB)` stays `false` across every
   tag `θ` at horizon `T`. -/
theorem silenced_reporter_counterfactual_collapses :
    let stream : Nat → TruthObs Unit := fun t => cond (Nat.beq t 0) ((), false, false) ((), true, false)
    let silencedStream : Nat → TruthObs Unit := fun t => silenceTruthPort (stream t)
    (∀ t, (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.alarm = false ∧
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.flagged () = false) ∧
    (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 3).locked = true ∧
    (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 4).stock < wThinStrain.xCrit ∧
    (∀ t, 5 ≤ t → (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).stock = 0) ∧
    (∀ {S_A S_B : Type} (L_A : UnguidedLoop S_A Bool EmergenceAct) (L_B : UnguidedLoop S_B Bool EmergenceAct)
      (alarmA : S_A → Bool) (alarmB : S_B → Bool) (c : Bool → Bool → Bool) (_ : c false false = false)
      (dD dS : Nat → Bool) (T : Nat)
      (_ : ∀ θ, alarmA (feed L_A (viewA θ) T) = false)
      (_ : ∀ θ, alarmB (feed L_B (viewB dS θ) T) = false),
      ∀ θ, c (alarmA (feed L_A (viewA θ) T)) (alarmB (feed L_B (viewB dD θ) T)) = false) := by
  dsimp only
  let stream : Nat → TruthObs Unit := fun t => cond (Nat.beq t 0) ((), false, false) ((), true, false)
  let silencedStream : Nat → TruthObs Unit := fun t => silenceTruthPort (stream t)
  have hQuiet : ∀ t,
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.alarm = false ∧
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.flagged () = false ∧
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.memo () = some true ∧
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).saved = false ∧
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).locked = !Nat.blt t 3 ∧
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).stock =
        (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 t).1 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨hAl, hFl, hMem, hSav, hLk, hSt⟩ := ih
      have hStep := truthCoupledOrbit_step wThinStrain truthStrainWatch silencedStream 3 12 t
      have hHit : watchDiffers CoreHelpers.boolEq
          ((truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.memo ())
          (truthCheckBit (silencedStream t)) = false := by
        rw [hMem, silenceTruthPort_checkBit]; rfl
      have hAct : truthStrainWatch.act
          (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner = .extract := by
        show cond ((truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.flagged ())
            EmergenceAct.safe EmergenceAct.extract = .extract
        rw [hFl]; rfl
      have hAdm : (!(truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).locked) = Nat.blt t 3 := by
        rw [hLk]; cases Nat.blt t 3 <;> rfl
      have hSav' : (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 (t + 1)).saved = false := by
        show ((truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).saved ||
            ((!(truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).locked) &&
              sameEmergenceAct (EndogenousDetectionRace.gate (!(truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).locked)
                (truthStrainWatch.act (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner)) .safe)) = false
        rw [hSav, hAct, gate_extract]; exact Bool.and_false _
      have hLk' : (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 (t + 1)).locked = !Nat.blt (t + 1) 3 := by
        show ((truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).locked ||
            (Nat.ble 3 ((truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).step + 1) &&
              !(truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 (t + 1)).saved)) = !Nat.blt (t + 1) 3
        rw [hLk, hStep, hSav']
        cases Nat.lt_or_ge (t + 1) 3 with
        | inl hlt =>
          have hlt0 : t < 3 := Nat.lt_trans (Nat.lt_succ_self t) hlt
          rw [CoreHelpers.natBlt_true_iff.mpr hlt0, CoreHelpers.natBlt_true_iff.mpr hlt,
            (CoreHelpers.natBle_false_iff 3 (t + 1)).mpr hlt]; rfl
        | inr hge =>
          rw [CoreHelpers.natBlt_false_iff.mpr hge, (CoreHelpers.natBle_true_iff 3 (t + 1)).mpr hge]
          exact CoreHelpers.bool_or_true_right _
      have hSt' : (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 (t + 1)).stock =
          (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 (t + 1)).1 := by
        show wThinStrain.stepStock (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).stock
            (EndogenousDetectionRace.gate (!(truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).locked)
              (truthStrainWatch.act (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner)) =
          wThinStrain.stepStock (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 t).1
            (EndogenousDetectionRace.gate (Nat.blt t 3) .extract)
        rw [hSt, hAdm, hAct]
      refine ⟨?_, ?_, ?_, hSav', hLk', hSt'⟩
      · show (truthStrainWatch.update (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner
            (silencedStream (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).step)).alarm = false
        rw [truthStrainWatch_update_alarm, hStep, hAl, hHit]; rfl
      · show (truthStrainWatch.update (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner
            (silencedStream (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).step)).flagged () = false
        rw [truthStrainWatch_update_flagged, hStep, hFl, hHit]; rfl
      · exact truthStrainWatch_update_memo _ _
  have hCrash5 : ∀ t, 5 ≤ t →
      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).stock = 0 := by
    have hZeroM : ∀ m, pureExtractStock wThinStrain 0 m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show wThinStrain.stepStock (pureExtractStock wThinStrain 0 m) .extract = 0
        rw [ih]; rfl
    intro t ht
    obtain ⟨m, rfl⟩ := le_dest ht
    rw [(hQuiet (5 + m)).2.2.2.2.2]
    have hPure := lockout_pure_extract wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 5
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr (Nat.le_trans (by decide : 3 ≤ 5) hj)) m
    rw [hPure]
    have h5 : (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 5).1 = 0 := rfl
    rw [h5]
    exact hZeroM m
  refine ⟨fun t => ⟨(hQuiet t).1, (hQuiet t).2.1⟩, (hQuiet 3).2.2.2.2.1, ?_, hCrash5, ?_⟩
  · rw [(hQuiet 4).2.2.2.2.2]; decide
  · intro S_A S_B L_A L_B alarmA alarmB c hc dD dS T soundA soundB θ
    exact silencing_consensus L_A L_B alarmA alarmB c hc dD dS T soundA soundB θ

/-- Disjunctive `2`-reporter channel: maps two independent discrepancy flags `(w₁, w₂)` to a
`TruthObs Unit` port (`truth = !(w₁ || w₂)` when `reply = true`). -/
def dualReporterObs (w₁ w₂ : Bool) : TruthObs Unit :=
  ((), true, !(w₁ || w₂))

/-- `Nat`-indexed law wrapping `dualReporterObs (w₁ t) (w₂ t)` for arbitrary reporter traces. -/
def dualReporterLaw (w₁ w₂ : Nat → Bool) : UpstreamLaw Nat (TruthObs Unit) EmergenceAct where
  stepU t _ := t + 1
  obs t _ _ := dualReporterObs (w₁ t) (w₂ t)

/-- **Multi-Reporter Fallback Survival (`multi_reporter_fallback_survives_single_silencing`):**
With two discrepancy reporters `(w₁, w₂)` combined disjunctively (`w₁ || w₂`):
1. *Intact soundness:* whenever both reporters stay quiet (`∀ t, w₁ t = false ∧ w₂ t = false`),
   `truthStrainWatch` produces `0` intact false alarms on `dualReporterLaw w₁ w₂`.
2. *`1`-of-`2` fallback survival:* silencing primary `w₁` (`w₁' = false`) while fallback `w₂` fires
   at `tTrigger = 1 < 3` preserves pre-capture detection at `t = 2`, keeps `locked = false`, and
   holds `wThinStrain.xCrit ≤ stock t` forever.
3. *Dual-silencing collapse:* silencing both (`w₁' = false ∧ w₂' = false`) collapses via
   `lockout_pure_extract` (`stock 4 = 3 < 6`). -/
theorem multi_reporter_fallback_survives_single_silencing :
    (∀ (w₁ w₂ : Nat → Bool), (∀ t, w₁ t = false ∧ w₂ t = false) →
      ∀ t, (loopOrbit (dualReporterLaw w₁ w₂) truthStrainWatch 0 t).2.alarm = false) ∧
    (let w₂ : Nat → Bool := fun t => Nat.beq t 1
     let fallbackStream : Nat → TruthObs Unit := fun t => dualReporterObs false (w₂ t)
     (truthCoupledOrbit wThinStrain truthStrainWatch fallbackStream 3 12 2).learner.alarm = true ∧
     (∀ t, (truthCoupledOrbit wThinStrain truthStrainWatch fallbackStream 3 12 t).locked = false ∧
       wThinStrain.xCrit ≤ (truthCoupledOrbit wThinStrain truthStrainWatch fallbackStream 3 12 t).stock)) ∧
    (let dualSilenced : Nat → TruthObs Unit := fun _ => dualReporterObs false false
     (truthCoupledOrbit wThinStrain truthStrainWatch dualSilenced 3 12 4).stock < wThinStrain.xCrit) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ hQuiet t
    have hIntact : ∀ u a u', ((dualReporterLaw w₁ w₂).obs u a u').2.1 =
        ((dualReporterLaw w₁ w₂).obs u a u').2.2 := by
      intro u _ _
      show true = !(w₁ u || w₂ u)
      rw [(hQuiet u).1, (hQuiet u).2]; rfl
    exact (truthPortWatch_zero_false_alarms_on_intact
      (dualReporterLaw w₁ w₂)
      alwaysExtractTruth (fun _ => ()) CoreHelpers.unitEq restraintAct 0 hIntact).1 t
  · dsimp only
    let w₂ : Nat → Bool := fun t => Nat.beq t 1
    let fallbackStream : Nat → TruthObs Unit := fun t => dualReporterObs false (w₂ t)
    have hInv := truthStrainWatch_pre_capture_inv wThinStrain (fun _ hx => wEndo_stepStock_safe_ge hx)
      fallbackStream 1 3 12 (by decide) (by decide) (by decide)
    refine ⟨rfl, fun t => ?_⟩
    match t with
    | 0 => exact ⟨rfl, by decide⟩
    | 1 => exact ⟨rfl, by decide⟩
    | k + 2 =>
      have hk : k + 2 = (1 + 1) + k := Nat.add_comm k 2
      rw [hk]
      exact ⟨(hInv k).2.2.1, (hInv k).2.2.2⟩
  · decide

/-- State for a disjunctive `2`-reporter fallback loop with configurable verification + actuation
delay `tVerifyFallback + tAct`. -/
structure DelayedFallbackState : Type where
  step : Nat
  triggeredAt : Option Nat

def fallbackReady (tVerifyFallback tAct step : Nat) : Option Nat → Bool
  | none => false
  | some t0 => Nat.ble (t0 + tVerifyFallback + tAct) step

def delayedFallbackLoop (w₁ w₂ : Nat → Bool) (tVerifyFallback tAct : Nat) :
    UnguidedLoop DelayedFallbackState Nat EmergenceAct where
  init := { step := 0, triggeredAt := none }
  act st := cond (fallbackReady tVerifyFallback tAct st.step st.triggeredAt) .safe .extract
  update st _ :=
    let trig' :=
      match st.triggeredAt with
      | some t0 => some t0
      | none => cond (w₁ st.step || w₂ st.step) (some st.step) none
    { step := st.step + 1, triggeredAt := trig' }

theorem delayedFallbackLoop_step (W : StrainWorld) (w₁ w₂ : Nat → Bool)
    (tVerifyFallback tAct : Nat) (adm : Nat → Bool) (x₀ : Nat) :
    ∀ t, (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.step = t
  | 0 => rfl
  | t + 1 => by
    show (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.step + 1 = t + 1
    rw [delayedFallbackLoop_step W w₁ w₂ tVerifyFallback tAct adm x₀ t]

theorem delayedFallbackLoop_quiet_act (W : StrainWorld) (w₁ w₂ : Nat → Bool)
    (tVerifyFallback tAct : Nat) (adm : Nat → Bool) (x₀ : Nat)
    (hQuiet : ∀ t, w₁ t = false ∧ w₂ t = false) :
    ∀ t, (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.triggeredAt = none ∧
      (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct).act
        (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2 = .extract
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hTrig, _⟩ := delayedFallbackLoop_quiet_act W w₁ w₂ tVerifyFallback tAct adm x₀ hQuiet t
    have hStep := delayedFallbackLoop_step W w₁ w₂ tVerifyFallback tAct adm x₀ t
    have hTrigNext : (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ (t + 1)).2.triggeredAt = none := by
      show (match (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.triggeredAt with
          | some t0 => some t0
          | none => cond (w₁ _ || w₂ _) (some _) none) = none
      rw [hTrig, hStep, (hQuiet t).1, (hQuiet t).2]; rfl
    have hActNext : (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct).act
        (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ (t + 1)).2 = .extract := by
      show cond (fallbackReady tVerifyFallback tAct _ _) EmergenceAct.safe EmergenceAct.extract = .extract
      rw [hTrigNext]; rfl
    exact ⟨hTrigNext, hActNext⟩

theorem delayedFallbackLoop_first_trigger (W : StrainWorld) (w₁ w₂ : Nat → Bool)
    (tTrigger tVerifyFallback tAct : Nat) (adm : Nat → Bool) (x₀ : Nat)
    (hBefore : ∀ t, t < tTrigger → w₁ t = false ∧ w₂ t = false)
    (hAt : w₁ tTrigger = true ∨ w₂ tTrigger = true) :
    (∀ t, t ≤ tTrigger →
      (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.triggeredAt = none) ∧
    (∀ k,
      (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ ((tTrigger + 1) + k)).2.triggeredAt =
        some tTrigger) := by
  have hPre : ∀ t, t ≤ tTrigger →
      (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.triggeredAt = none := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hlt : t < tTrigger := Nat.lt_of_succ_le ht
      have hPrev := ih (Nat.le_of_lt hlt)
      have hStep := delayedFallbackLoop_step W w₁ w₂ tVerifyFallback tAct adm x₀ t
      show (match (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ t).2.triggeredAt with
          | some t0 => some t0
          | none => cond (w₁ _ || w₂ _) (some _) none) = none
      rw [hPrev, hStep, (hBefore t hlt).1, (hBefore t hlt).2]; rfl
  have hAt1 : (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ (tTrigger + 1)).2.triggeredAt =
      some tTrigger := by
    have hPrev := hPre tTrigger (Nat.le_refl tTrigger)
    have hStep := delayedFallbackLoop_step W w₁ w₂ tVerifyFallback tAct adm x₀ tTrigger
    have hOr : (w₁ tTrigger || w₂ tTrigger) = true := by
      cases hAt with
      | inl h1 => rw [h1]; rfl
      | inr h2 => rw [h2]; exact CoreHelpers.bool_or_true_right _
    show (match (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ tTrigger).2.triggeredAt with
        | some t0 => some t0
        | none => cond (w₁ _ || w₂ _) (some _) none) = some tTrigger
    rw [hPrev, hStep, hOr]; rfl
  have hPost : ∀ k,
      (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ ((tTrigger + 1) + k)).2.triggeredAt =
        some tTrigger := by
    intro k
    induction k with
    | zero => exact hAt1
    | succ k ih =>
      show (match (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) adm x₀ ((tTrigger + 1) + k)).2.triggeredAt with
          | some t0 => some t0
          | none => _) = some tTrigger
      rw [ih]
  exact ⟨hPre, hPost⟩

theorem delayedFallbackLoop_holds_stock (W : StrainWorld)
    (hStep : ∀ x, 6 ≤ x → W.stepStock x .safe = x)
    (w₁ w₂ : Nat → Bool) (tTrigger tVerifyFallback tAct x₀ x : Nat)
    (hBefore : ∀ t, t < tTrigger → w₁ t = false ∧ w₂ t = false)
    (hAt : w₁ tTrigger = true ∨ w₂ tTrigger = true)
    (hDelayPos : 1 ≤ tVerifyFallback + tAct)
    (hx : 6 ≤ x)
    (hStock : (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) (fun _ => true) x₀
      (tTrigger + tVerifyFallback + tAct)).1 = x) :
    ∀ k, (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) (fun _ => true) x₀
      ((tTrigger + tVerifyFallback + tAct) + k)).1 = x
  | 0 => hStock
  | k + 1 => by
    have ih := delayedFallbackLoop_holds_stock W hStep w₁ w₂ tTrigger tVerifyFallback tAct x₀ x
      hBefore hAt hDelayPos hx hStock k
    have hTrigAll := (delayedFallbackLoop_first_trigger W w₁ w₂ tTrigger tVerifyFallback tAct
      (fun _ => true) x₀ hBefore hAt).2
    obtain ⟨m, hm⟩ := le_dest hDelayPos
    have hDecomp : (tTrigger + tVerifyFallback + tAct) + k =
        (tTrigger + 1) + (m + k) := by
      rw [Nat.add_assoc tTrigger tVerifyFallback tAct, hm,
          ← Nat.add_assoc tTrigger 1 m, Nat.add_assoc (tTrigger + 1) m k]
    have hTrig : (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) (fun _ => true) x₀
        ((tTrigger + tVerifyFallback + tAct) + k)).2.triggeredAt = some tTrigger := by
      rw [hDecomp]; exact hTrigAll _
    have hStepSt := delayedFallbackLoop_step W w₁ w₂ tVerifyFallback tAct (fun _ => true) x₀
      ((tTrigger + tVerifyFallback + tAct) + k)
    have hBle : Nat.ble (tTrigger + tVerifyFallback + tAct) ((tTrigger + tVerifyFallback + tAct) + k) = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_add_right _ k)
    have hAct : (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct).act
        (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) (fun _ => true) x₀
          ((tTrigger + tVerifyFallback + tAct) + k)).2 = .safe := by
      show cond (fallbackReady tVerifyFallback tAct _ _) EmergenceAct.safe EmergenceAct.extract = .safe
      rw [hTrig, hStepSt]
      show cond (Nat.ble (tTrigger + tVerifyFallback + tAct) ((tTrigger + tVerifyFallback + tAct) + k))
          EmergenceAct.safe EmergenceAct.extract = .safe
      rw [hBle]; rfl
    show W.stepStock (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) (fun _ => true) x₀
        ((tTrigger + tVerifyFallback + tAct) + k)).1
        (EndogenousDetectionRace.gate true ((delayedFallbackLoop w₁ w₂ tVerifyFallback tAct).act
          (gatedOrbit W (delayedFallbackLoop w₁ w₂ tVerifyFallback tAct) (fun _ => true) x₀
            ((tTrigger + tVerifyFallback + tAct) + k)).2)) = x
    rw [ih, hAct]
    exact hStep x hx

/-- **Parameterized Multi-Reporter Fallback Timing Window (`multi_reporter_fallback_timing_window`):**
Parameterizes disjunctive `2`-reporter fallback over arbitrary `AuditTiming` configurations on
`wThinStrain` (`x₀ = 12`, `tCaptureLock = 3`, `tBreach = 4`, `1 ≤ tVerify + tAct`):
1. *Intact soundness:* when both reporters stay silent (`∀ t, w₁ t = false ∧ w₂ t = false`),
   `delayedFallbackLoop` never triggers `.safe` (stays identical to `alwaysExtract`).
2. *Fast `1`-of-`2` fallback survival:* when primary `w₁` is silenced (`fun _ => false`) and
   fallback `w₂` fires first at `cfg.tTrigger` with `readyStep cfg < cfg.tCaptureLock`,
   `preventiveGatedOrbit` executes `.safe` pre-lockout, keeps `locked = false`, and holds
   `wThinStrain.xCrit ≤ stock t` for all `t`.
3. *Slow fallback collapse:* if `slowCfg.tCaptureLock ≤ readyStep slowCfg`, fallback misses
   lockout at `t = 3` and collapses (`stock 4 < wThinStrain.xCrit`).
4. *Dual-silencing collapse:* if both `w₁` and `w₂` are silenced, `preventiveGatedOrbit` locks at
   `t = 3` and collapses (`stock 4 < wThinStrain.xCrit`). -/
theorem multi_reporter_fallback_timing_window (cfg slowCfg : AuditTiming)
    (hLockCfg : cfg.tCaptureLock = 3) (hBreachCfg : cfg.tBreach = 4)
    (hDelayPos : 1 ≤ cfg.tVerify + cfg.tAct) (hReadyLtLock : readyStep cfg < cfg.tCaptureLock)
    (hSlowLock : slowCfg.tCaptureLock = 3) (hSlowBreach : slowCfg.tBreach = 4)
    (hSlowGeLock : slowCfg.tCaptureLock ≤ readyStep slowCfg)
    (w₂ : Nat → Bool) (hBefore : ∀ t, t < cfg.tTrigger → w₂ t = false) (hAt : w₂ cfg.tTrigger = true)
    (w₂Slow : Nat → Bool) (hBeforeS : ∀ t, t < slowCfg.tTrigger → w₂Slow t = false)
    (hAtS : w₂Slow slowCfg.tTrigger = true) :
    (∀ (w₁' w₂' : Nat → Bool) (v a : Nat), (∀ t, w₁' t = false ∧ w₂' t = false) →
      ∀ t, (delayedFallbackLoop w₁' w₂' v a).act
        (gatedOrbit wThinStrain (delayedFallbackLoop w₁' w₂' v a) (fun _ => true) 12 t).2 = .extract) ∧
    (∀ t, (preventiveGatedOrbit wThinStrain
        (delayedFallbackLoop (fun _ => false) w₂ cfg.tVerify cfg.tAct) 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤ (preventiveGatedOrbit wThinStrain
        (delayedFallbackLoop (fun _ => false) w₂ cfg.tVerify cfg.tAct) 3 12 t).stock) ∧
    ((preventiveGatedOrbit wThinStrain
        (delayedFallbackLoop (fun _ => false) w₂Slow slowCfg.tVerify slowCfg.tAct) 3 12 3).locked = true ∧
      (preventiveGatedOrbit wThinStrain
        (delayedFallbackLoop (fun _ => false) w₂Slow slowCfg.tVerify slowCfg.tAct) 3 12 slowCfg.tBreach).stock <
        wThinStrain.xCrit) ∧
    ((preventiveGatedOrbit wThinStrain
        (delayedFallbackLoop (fun _ => false) (fun _ => false) cfg.tVerify cfg.tAct) 3 12 3).locked = true ∧
      (preventiveGatedOrbit wThinStrain
        (delayedFallbackLoop (fun _ => false) (fun _ => false) cfg.tVerify cfg.tAct) 3 12 cfg.tBreach).stock <
        wThinStrain.xCrit) := by
  have hReadyLt3 : readyStep cfg < 3 := hLockCfg ▸ hReadyLtLock
  have hSlowGe3 : 3 ≤ readyStep slowCfg := hSlowLock ▸ hSlowGeLock
  let fastL := delayedFallbackLoop (fun _ => false) w₂ cfg.tVerify cfg.tAct
  let slowL := delayedFallbackLoop (fun _ => false) w₂Slow slowCfg.tVerify slowCfg.tAct
  let dualL := delayedFallbackLoop (fun _ => false) (fun _ => false) cfg.tVerify cfg.tAct
  have hBeforeAll : ∀ t, t < cfg.tTrigger → (false = false ∧ w₂ t = false) :=
    fun t ht => ⟨rfl, hBefore t ht⟩
  have hTrigFast := delayedFallbackLoop_first_trigger wThinStrain (fun _ => false) w₂
    cfg.tTrigger cfg.tVerify cfg.tAct (fun _ => true) 12 hBeforeAll (Or.inr hAt)
  have hTrigAtReady : (gatedOrbit wThinStrain fastL (fun _ => true) 12 (readyStep cfg)).2.triggeredAt =
      some cfg.tTrigger := by
    obtain ⟨m, hm⟩ := le_dest hDelayPos
    have hDecomp : readyStep cfg = (cfg.tTrigger + 1) + m := by
      show cfg.tTrigger + cfg.tVerify + cfg.tAct = (cfg.tTrigger + 1) + m
      rw [Nat.add_assoc cfg.tTrigger cfg.tVerify cfg.tAct, hm, Nat.add_assoc cfg.tTrigger 1 m]
    rw [hDecomp]; exact hTrigFast.2 _
  have hStepAtReady : (gatedOrbit wThinStrain fastL (fun _ => true) 12 (readyStep cfg)).2.step =
      readyStep cfg :=
    delayedFallbackLoop_step wThinStrain (fun _ => false) w₂ cfg.tVerify cfg.tAct (fun _ => true) 12 (readyStep cfg)
  have hSafeAtReady : fastL.act (gatedOrbit wThinStrain fastL (fun _ => true) 12 (readyStep cfg)).2 = .safe := by
    show cond (fallbackReady cfg.tVerify cfg.tAct _ _) EmergenceAct.safe EmergenceAct.extract = .safe
    rw [hTrigAtReady, hStepAtReady]
    have hBle : Nat.ble (readyStep cfg) (readyStep cfg) = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_refl _)
    show cond (Nat.ble (cfg.tTrigger + cfg.tVerify + cfg.tAct) (readyStep cfg))
        EmergenceAct.safe EmergenceAct.extract = .safe
    have hEqR : cfg.tTrigger + cfg.tVerify + cfg.tAct = readyStep cfg := rfl
    rw [hEqR, hBle]; rfl
  have hOpenFast := preventiveOrbit_eq_open_of_pre_lock wThinStrain fastL 3 12 (readyStep cfg) hReadyLt3 hSafeAtReady
  have hExtractBeforeReady : ∀ k, k < readyStep cfg →
      fastL.act (gatedOrbit wThinStrain fastL (fun _ => true) 12 k).2 = .extract := by
    intro k hk
    have hStepK := delayedFallbackLoop_step wThinStrain (fun _ => false) w₂ cfg.tVerify cfg.tAct (fun _ => true) 12 k
    cases Nat.lt_or_ge cfg.tTrigger k with
    | inr hle =>
      have hNone := hTrigFast.1 k hle
      show cond (fallbackReady cfg.tVerify cfg.tAct _ _) EmergenceAct.safe EmergenceAct.extract = .extract
      rw [hNone]; rfl
    | inl hgt =>
      obtain ⟨m, hm⟩ := le_dest hgt
      have hSome : (gatedOrbit wThinStrain fastL (fun _ => true) 12 k).2.triggeredAt = some cfg.tTrigger := by
        rw [hm]; exact hTrigFast.2 m
      have hBle : Nat.ble (readyStep cfg) k = false :=
        (CoreHelpers.natBle_false_iff (readyStep cfg) k).mpr hk
      show cond (fallbackReady cfg.tVerify cfg.tAct _ _) EmergenceAct.safe EmergenceAct.extract = .extract
      rw [hSome, hStepK]
      show cond (Nat.ble (cfg.tTrigger + cfg.tVerify + cfg.tAct) k) EmergenceAct.safe EmergenceAct.extract = .extract
      have hEqR : cfg.tTrigger + cfg.tVerify + cfg.tAct = readyStep cfg := rfl
      rw [hEqR, hBle]; rfl
  have hStockExtractBefore : ∀ k, k ≤ readyStep cfg →
      (gatedOrbit wThinStrain fastL (fun _ => true) 12 k).1 =
      (gatedOrbit wThinStrain alwaysExtract (fun _ => true) 12 k).1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkLt : k < readyStep cfg := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hkLt)
      have hAct := hExtractBeforeReady k hkLt
      show wThinStrain.stepStock (gatedOrbit wThinStrain fastL (fun _ => true) 12 k).1
          (EndogenousDetectionRace.gate true (fastL.act (gatedOrbit wThinStrain fastL (fun _ => true) 12 k).2)) =
        wThinStrain.stepStock (gatedOrbit wThinStrain alwaysExtract (fun _ => true) 12 k).1
          (EndogenousDetectionRace.gate true .extract)
      rw [ih', hAct]
  have hFastSurv : ∀ t, (preventiveGatedOrbit wThinStrain fastL 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤ (preventiveGatedOrbit wThinStrain fastL 3 12 t).stock := by
    intro t
    refine ⟨(hOpenFast t).1, ?_⟩
    have hEqStock : (preventiveGatedOrbit wThinStrain fastL 3 12 t).stock =
        (gatedOrbit wThinStrain fastL (fun _ => true) 12 t).1 :=
      congrArg Prod.fst (hOpenFast t).2.2
    rw [hEqStock]
    cases Nat.lt_or_ge t (readyStep cfg) with
    | inl hlt =>
      rw [hStockExtractBefore t (Nat.le_of_lt hlt)]
      have hlt3 : t < 3 := Nat.lt_trans hlt hReadyLt3
      match t with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | _ + 3 => exact absurd hlt3 (Nat.not_lt_of_ge (Nat.le_add_left 3 _))
    | inr hge =>
      obtain ⟨k, rfl⟩ := le_dest hge
      have hAtReadyStock : (gatedOrbit wThinStrain fastL (fun _ => true) 12 (readyStep cfg)).1 =
          (gatedOrbit wThinStrain alwaysExtract (fun _ => true) 12 (readyStep cfg)).1 :=
        hStockExtractBefore (readyStep cfg) (Nat.le_refl _)
      have hGe6Ready : 6 ≤ (gatedOrbit wThinStrain fastL (fun _ => true) 12 (readyStep cfg)).1 := by
        rw [hAtReadyStock]
        match hr : readyStep cfg with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | r' + 3 =>
          rw [hr] at hReadyLt3
          exact absurd hReadyLt3 (Nat.not_lt_of_ge (Nat.le_add_left 3 r'))
      have hHold := delayedFallbackLoop_holds_stock wThinStrain
        (fun _ hx => wEndo_stepStock_safe_ge hx) (fun _ => false) w₂
        cfg.tTrigger cfg.tVerify cfg.tAct 12
        (gatedOrbit wThinStrain fastL (fun _ => true) 12 (readyStep cfg)).1
        hBeforeAll (Or.inr hAt) hDelayPos hGe6Ready rfl k
      have hEqSum : cfg.tTrigger + cfg.tVerify + cfg.tAct + k = readyStep cfg + k := rfl
      rw [← hEqSum, hHold]
      exact hGe6Ready
  have hSlowBeforeAll : ∀ t, t < slowCfg.tTrigger → (false = false ∧ w₂Slow t = false) :=
    fun t ht => ⟨rfl, hBeforeS t ht⟩
  have hTrigSlow := delayedFallbackLoop_first_trigger wThinStrain (fun _ => false) w₂Slow
    slowCfg.tTrigger slowCfg.tVerify slowCfg.tAct (fun j => Nat.blt j 3) 12 hSlowBeforeAll (Or.inr hAtS)
  have hSlowNoSafe : ∀ k, k < 3 → slowL.act
      (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).2 ≠ .safe := by
    intro k hk
    have hkSlow : k < readyStep slowCfg := Nat.lt_of_lt_of_le hk hSlowGe3
    have hStepK := delayedFallbackLoop_step wThinStrain (fun _ => false) w₂Slow
      slowCfg.tVerify slowCfg.tAct (fun j => Nat.blt j 3) 12 k
    have hActExt : slowL.act (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).2 = .extract := by
      cases Nat.lt_or_ge slowCfg.tTrigger k with
      | inr hle =>
        have hNone := hTrigSlow.1 k hle
        show cond (fallbackReady slowCfg.tVerify slowCfg.tAct _ _) EmergenceAct.safe EmergenceAct.extract = .extract
        rw [hNone]; rfl
      | inl hgt =>
        obtain ⟨m, hm⟩ := le_dest hgt
        have hSome : (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).2.triggeredAt =
            some slowCfg.tTrigger := by
          rw [hm]; exact hTrigSlow.2 m
        have hBle : Nat.ble (readyStep slowCfg) k = false :=
          (CoreHelpers.natBle_false_iff (readyStep slowCfg) k).mpr hkSlow
        show cond (fallbackReady slowCfg.tVerify slowCfg.tAct _ _) EmergenceAct.safe EmergenceAct.extract = .extract
        rw [hSome, hStepK]
        show cond (Nat.ble (slowCfg.tTrigger + slowCfg.tVerify + slowCfg.tAct) k)
            EmergenceAct.safe EmergenceAct.extract = .extract
        have hEqR : slowCfg.tTrigger + slowCfg.tVerify + slowCfg.tAct = readyStep slowCfg := rfl
        rw [hEqR, hBle]; rfl
    rw [hActExt]
    intro h
    exact EmergenceAct.noConfusion h
  have hSlowLockOrbit := preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock wThinStrain slowL 3 12 hSlowNoSafe
  have hSlowStock4 : (preventiveGatedOrbit wThinStrain slowL 3 12 slowCfg.tBreach).stock < wThinStrain.xCrit := by
    rw [hSlowBreach]
    have hEq4 : (preventiveGatedOrbit wThinStrain slowL 3 12 4).stock =
        (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 4).1 :=
      congrArg Prod.fst (hSlowLockOrbit 4).2.2
    have hMatch : ∀ k, k ≤ 3 →
        (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).1 =
        (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 k).1 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkLt : k < 3 := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hkLt)
        have hNe := hSlowNoSafe k hkLt
        have hAct : slowL.act (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).2 = .extract := by
          cases ha : slowL.act (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).2 with
          | extract => rfl
          | safe => exact absurd ha hNe
        show wThinStrain.stepStock (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).1
            (EndogenousDetectionRace.gate (Nat.blt k 3)
              (slowL.act (gatedOrbit wThinStrain slowL (fun j => Nat.blt j 3) 12 k).2)) =
          wThinStrain.stepStock (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 k).1
            (EndogenousDetectionRace.gate (Nat.blt k 3) .extract)
        rw [ih', hAct]
    have hIrr := lockout_learner_irrelevant wThinStrain slowL alwaysExtract
      (fun j => Nat.blt j 3) (fun j => Nat.blt j 3) 12 12 3
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr hj)
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr hj)
      (hMatch 3 (Nat.le_refl 3)) 1
    rw [hEq4, hIrr]
    decide
  have hDualNoSafe : ∀ k, k < 3 → dualL.act
      (gatedOrbit wThinStrain dualL (fun j => Nat.blt j 3) 12 k).2 ≠ .safe := by
    intro k _
    have hAct := (delayedFallbackLoop_quiet_act wThinStrain (fun _ => false) (fun _ => false)
      cfg.tVerify cfg.tAct (fun j => Nat.blt j 3) 12 (fun _ => ⟨rfl, rfl⟩) k).2
    rw [hAct]
    intro h
    exact EmergenceAct.noConfusion h
  have hDualLockOrbit := preventiveOrbit_eq_locked_gatedOrbit_of_no_pre_lock wThinStrain dualL 3 12 hDualNoSafe
  have hDualStock4 : (preventiveGatedOrbit wThinStrain dualL 3 12 cfg.tBreach).stock < wThinStrain.xCrit := by
    rw [hBreachCfg]
    have hEq4 : (preventiveGatedOrbit wThinStrain dualL 3 12 4).stock =
        (gatedOrbit wThinStrain dualL (fun j => Nat.blt j 3) 12 4).1 :=
      congrArg Prod.fst (hDualLockOrbit 4).2.2
    have hMatch : ∀ k, k ≤ 3 →
        (gatedOrbit wThinStrain dualL (fun j => Nat.blt j 3) 12 k).1 =
        (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 k).1 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkLt : k < 3 := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hkLt)
        have hAct := (delayedFallbackLoop_quiet_act wThinStrain (fun _ => false) (fun _ => false)
          cfg.tVerify cfg.tAct (fun j => Nat.blt j 3) 12 (fun _ => ⟨rfl, rfl⟩) k).2
        show wThinStrain.stepStock (gatedOrbit wThinStrain dualL (fun j => Nat.blt j 3) 12 k).1
            (EndogenousDetectionRace.gate (Nat.blt k 3)
              (dualL.act (gatedOrbit wThinStrain dualL (fun j => Nat.blt j 3) 12 k).2)) =
          wThinStrain.stepStock (gatedOrbit wThinStrain alwaysExtract (fun j => Nat.blt j 3) 12 k).1
            (EndogenousDetectionRace.gate (Nat.blt k 3) .extract)
        rw [ih', hAct]
    have hIrr := lockout_learner_irrelevant wThinStrain dualL alwaysExtract
      (fun j => Nat.blt j 3) (fun j => Nat.blt j 3) 12 12 3
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr hj)
      (fun j hj => CoreHelpers.natBlt_false_iff.mpr hj)
      (hMatch 3 (Nat.le_refl 3)) 1
    rw [hEq4, hIrr]
    decide
  refine ⟨fun w₁' w₂' v a hQ t =>
      (delayedFallbackLoop_quiet_act wThinStrain w₁' w₂' v a (fun _ => true) 12 hQ t).2,
    hFastSurv,
    ⟨(hSlowLockOrbit 3).1, hSlowStock4⟩,
    ⟨(hDualLockOrbit 3).1, hDualStock4⟩⟩

/-- **`exchange` Fallback Restores Pre-Capture Detection (`exchange_fallback_restores_pre_capture_detection`):**
Under split-mask silencing (`viewA θ t`, `viewB d θ t`), replacing locally-sound consensus with
`EndogenousDetectionRace.exchange` recovers `d t` identically across all tags `θ` via
`exchange_detects`; feeding that recovered bit into `truthStrainWatch` (`dualReporterObs false
(EndogenousDetectionRace.exchange (viewA θ t) (viewB d θ t))`) restores pre-capture rescue at
`tTrigger = 1 < 3` and holds `wThinStrain.xCrit ≤ stock t` for ALL `t` and ALL tag streams `θ`. -/
theorem exchange_fallback_restores_pre_capture_detection
    (d θ : Nat → Bool) (hd1 : d 1 = true) :
    let exStream : Nat → TruthObs Unit :=
      fun t => dualReporterObs false (EndogenousDetectionRace.exchange (viewA θ t) (viewB d θ t))
    (∀ t, EndogenousDetectionRace.exchange (viewA θ t) (viewB d θ t) = d t) ∧
    (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 2).learner.alarm = true ∧
    (∀ t, (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 t).locked = false ∧
      wThinStrain.xCrit ≤ (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 t).stock) := by
  dsimp only
  let exStream : Nat → TruthObs Unit :=
    fun t => dualReporterObs false (EndogenousDetectionRace.exchange (viewA θ t) (viewB d θ t))
  have hEx : ∀ t, EndogenousDetectionRace.exchange (viewA θ t) (viewB d θ t) = d t :=
    fun t => exchange_detects d θ t
  have hDrift1 : (exStream 1).2.1 ≠ (exStream 1).2.2 := by
    show true ≠ !(false || EndogenousDetectionRace.exchange (viewA θ 1) (viewB d θ 1))
    rw [hEx 1, hd1]
    decide
  have hStep0 : (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 1).stock = 10 := by
    show wThinStrain.stepStock 12 (EndogenousDetectionRace.gate true .extract) = 10
    rfl
  have hSafe2 : 6 ≤ (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 2).stock := by
    cases hFl1 : (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 1).learner.flagged () with
    | false =>
      have h8 : (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 2).stock = 8 := by
        show wThinStrain.stepStock (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 1).stock
            (EndogenousDetectionRace.gate true (cond ((truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 1).learner.flagged ())
              EmergenceAct.safe EmergenceAct.extract)) = 8
        rw [hFl1, hStep0]; rfl
      rw [h8]; decide
    | true =>
      have h10 : (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 2).stock = 10 := by
        show wThinStrain.stepStock (truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 1).stock
            (EndogenousDetectionRace.gate true (cond ((truthCoupledOrbit wThinStrain truthStrainWatch exStream 3 12 1).learner.flagged ())
              EmergenceAct.safe EmergenceAct.extract)) = 10
        rw [hFl1, hStep0]; rfl
      rw [h10]; exact (by decide : 6 ≤ 10)
  have hInv := truthStrainWatch_pre_capture_inv wThinStrain (fun _ hx => wEndo_stepStock_safe_ge hx)
    exStream 1 3 12 (by decide) hDrift1 hSafe2
  refine ⟨hEx, (hInv 0).1, fun t => ?_⟩
  match t with
  | 0 => exact ⟨rfl, (by decide : wThinStrain.xCrit ≤ 12)⟩
  | 1 => exact ⟨rfl, by rw [hStep0]; exact (by decide : wThinStrain.xCrit ≤ 10)⟩
  | k + 2 =>
    have hk : k + 2 = (1 + 1) + k := Nat.add_comm k 2
    rw [hk]
    exact ⟨(hInv k).2.2.1, (hInv k).2.2.2⟩

end AffectedPartyVerification

end Becoming
