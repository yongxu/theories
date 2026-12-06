import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Interoceptive Predictive Allostasis & Chronic Allostatic Load (`NS-07`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) constructive formalization of:
1. **Reactive Lag Breach vs. Predictive Allostasis (`reactive_lags_spike` vs `predictive_allostasis_survives`):**
   Pure reactive homeostasis absorbing a predictable demand spike (`3`) without preemptive gain
   breaches substrate `floor`, whereas predictive allostatic pre-allocation (`+2`) keeps reserve
   within viable margin.
2. **McEwen Cumulative Allostatic Load Ratchet (`chronic_allostatic_load_exceeds_cap`):**
   Persistent unrecovered sympathetic/HPA mobilization monotonically ratchets `wear`, exceeding
   `wearCap` in bounded steps (`wear + k > wearCap`).
3. **Duty-Cycled Interoceptive Recovery Kernel (`duty_cycled_allostasis_viable`):**
   Alternating work mobilization and restorative down-regulation holds both `floor ≤ reserve` and
   `wear ≤ wearCap` invariant over unbounded alternating cycles.
4. **Hyper-Anticipatory False-Alarm Drain (`hyper_anticipatory_false_alarms_drain`):**
   Paying anticipatory mobilization cost on every stationary noise fluctuation drains reserve to zero.
5. **Boundaries (`allostasis_wear_fiber_split`, `allostasis_prefix_undecided`, `allostasis_eval_indep`):**
   Outward functional output fails to detect rising hidden allostatic `wear` (`FiberSplit`),
   finite prefixes never certify chronic safety (`验 ⊭`), and interoceptive predictive control
   never entails phenomenal feelings (`qualia`) or normative care (`独 ⊭`).
-/

namespace NeuroExecutiveAllostasis.InteroceptiveAllostasis

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-- Discrete interoceptive allostasis and wear state. -/
structure AllostasisState where
  reserve : Nat
  floor : Nat
  wear : Nat
  wearCap : Nat
deriving DecidableEq, Repr

/-- Joint reserve and bounded-wear viability predicate. -/
def allostasisViable (s : AllostasisState) : Prop :=
  s.floor ≤ s.reserve ∧ s.wear ≤ s.wearCap

theorem le_add_right_step (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_succ_of_le ih

/-- Reactive homeostasis absorbs predictable spike `3` from margin `reserve = floor + 2`. -/
def reactiveSpikeStep (flr cap : Nat) : AllostasisState :=
  { reserve := (flr + 2) - 3, floor := flr, wear := 1, wearCap := cap }

/-- Predictive allostasis pre-allocates `+2` ahead of spike `3` from exact same seed. -/
def predictiveSpikeStep (flr cap : Nat) : AllostasisState :=
  { reserve := (flr + 4) - 3, floor := flr, wear := 1, wearCap := cap }

theorem flr_add_two_sub_three (flr : Nat) : (flr + 2) - 3 = flr - 1 := by rfl

theorem flr_add_four_sub_three (flr : Nat) : (flr + 4) - 3 = flr + 1 := by rfl

theorem reactive_homeostasis_lags_and_breaches (flr cap : Nat) (hFlr : 0 < flr) :
    ¬ allostasisViable (reactiveSpikeStep flr cap) := by
  intro hViab
  have hRes : flr ≤ (flr + 2) - 3 := hViab.1
  rw [flr_add_two_sub_three flr] at hRes
  cases flr with
  | zero => exact Nat.lt_irrefl 0 hFlr
  | succ m =>
    have hBad : m + 1 ≤ m := hRes
    exact Nat.not_succ_le_self m hBad

theorem predictive_allostasis_survives_spike (flr cap : Nat) (hCap : 1 ≤ cap) :
    allostasisViable (predictiveSpikeStep flr cap) := by
  refine ⟨?_, hCap⟩
  change flr ≤ (flr + 4) - 3
  rw [flr_add_four_sub_three flr]
  exact le_add_right_step flr 1

/-- Chronic unrecovered sympathetic/HPA mobilization ratchets `wear` monotonically. -/
def unrecoveredLoadStep (s : AllostasisState) : AllostasisState :=
  { s with wear := s.wear + 1 }

def unrecoveredLoadOrbit (s : AllostasisState) : Nat → AllostasisState
  | 0 => s
  | k + 1 => unrecoveredLoadStep (unrecoveredLoadOrbit s k)

theorem unrecovered_wear_eq (s : AllostasisState) :
    ∀ k : Nat, (unrecoveredLoadOrbit s k).wear = s.wear + k
  | 0 => rfl
  | k + 1 => by
    change (unrecoveredLoadOrbit s k).wear + 1 = s.wear + (k + 1)
    rw [unrecovered_wear_eq s k]
    rfl

theorem unrecovered_cap_eq (s : AllostasisState) :
    ∀ k : Nat, (unrecoveredLoadOrbit s k).wearCap = s.wearCap
  | 0 => rfl
  | k + 1 => by
    change (unrecoveredLoadOrbit s k).wearCap = s.wearCap
    exact unrecovered_cap_eq s k

theorem chronic_allostatic_load_exceeds_cap (s : AllostasisState) (k : Nat)
    (hOver : s.wearCap < s.wear + k) :
    ¬ allostasisViable (unrecoveredLoadOrbit s k) := by
  intro hViab
  have hLe := hViab.2
  rw [unrecovered_wear_eq s k, unrecovered_cap_eq s k] at hLe
  exact Nat.lt_irrefl (s.wear + k) (Nat.lt_of_le_of_lt hLe hOver)

/-- Duty-cycled allostasis: work phase (`+1` wear) followed by rest recovery (`-1` wear). -/
def workPhaseStep (s : AllostasisState) : AllostasisState :=
  { s with wear := s.wear + 1 }

def restRecoveryStep (s : AllostasisState) : AllostasisState :=
  { s with wear := s.wear - 1 }

def fullDutyCycle (s : AllostasisState) : AllostasisState :=
  restRecoveryStep (workPhaseStep s)

theorem duty_cycle_net_zero (s : AllostasisState) : fullDutyCycle s = s := by
  cases s with
  | mk res flr wr cap => rfl

def dutyCycleOrbit (s : AllostasisState) : Nat → AllostasisState
  | 0 => s
  | k + 1 => fullDutyCycle (dutyCycleOrbit s k)

theorem duty_cycled_allostasis_viable (s : AllostasisState) (h : allostasisViable s) :
    ∀ k : Nat, allostasisViable (dutyCycleOrbit s k)
  | 0 => h
  | k + 1 => by
    change allostasisViable (fullDutyCycle (dutyCycleOrbit s k))
    rw [duty_cycle_net_zero]
    exact duty_cycled_allostasis_viable s h k

/-- Hyper-anticipatory false-alarm mobilization drains `1` reserve unit per noisy tick. -/
def hyperAnticipatoryStep (s : AllostasisState) : AllostasisState :=
  { s with reserve := s.reserve - 1 }

def hyperAnticipatoryOrbit (s : AllostasisState) : Nat → AllostasisState
  | 0 => s
  | k + 1 => hyperAnticipatoryStep (hyperAnticipatoryOrbit s k)

theorem hyper_reserve_eq (s : AllostasisState) :
    ∀ k : Nat, (hyperAnticipatoryOrbit s k).reserve = Nat.rec s.reserve (fun _ acc => acc - 1) k
  | 0 => rfl
  | k + 1 => by
    change (hyperAnticipatoryOrbit s k).reserve - 1 = (Nat.rec s.reserve (fun _ acc => acc - 1) k : Nat) - 1
    rw [hyper_reserve_eq s k]

theorem sub_one_chain_zero (r : Nat) : ∀ k : Nat, r ≤ k →
    (Nat.rec r (fun _ acc => acc - 1) k : Nat) = 0 := by
  intro k hk
  induction k generalizing r with
  | zero =>
    cases hR : r with
    | zero => rfl
    | succ m =>
      rw [hR] at hk
      exact absurd hk (Nat.not_succ_le_zero m)
  | succ m ih =>
    cases r with
    | zero =>
      change (Nat.rec 0 (fun _ acc => acc - 1) m : Nat) - 1 = 0
      rw [ih 0 (Nat.zero_le m)]
    | succ r' =>
      have hShift : ∀ t n : Nat, (Nat.rec (t + 1) (fun _ acc => acc - 1) n : Nat) - 1 =
          Nat.rec t (fun _ acc => acc - 1) n := by
        intro t n
        induction n with
        | zero => rfl
        | succ j ihj =>
          change (Nat.rec (t + 1) (fun _ acc => acc - 1) j - 1) - 1 =
            Nat.rec t (fun _ acc => acc - 1) j - 1
          rw [ihj]
      change (Nat.rec (r' + 1) (fun _ acc => acc - 1) m : Nat) - 1 = 0
      rw [hShift r' m]
      exact ih r' (Nat.le_of_succ_le_succ hk)

theorem hyper_floor_eq (s : AllostasisState) :
    ∀ k : Nat, (hyperAnticipatoryOrbit s k).floor = s.floor
  | 0 => rfl
  | k + 1 => by
    change (hyperAnticipatoryOrbit s k).floor = s.floor
    exact hyper_floor_eq s k

theorem hyper_anticipatory_false_alarms_drain (s : AllostasisState) (k : Nat)
    (hDrain : s.reserve ≤ k) (hFlr : 0 < s.floor) :
    (hyperAnticipatoryOrbit s k).reserve = 0 ∧ ¬ allostasisViable (hyperAnticipatoryOrbit s k) := by
  have hRes : (hyperAnticipatoryOrbit s k).reserve = 0 := by
    rw [hyper_reserve_eq s k]
    exact sub_one_chain_zero s.reserve k hDrain
  refine ⟨hRes, ?_⟩
  intro hViab
  have hLe : s.floor ≤ 0 := by
    have hv := hViab.1
    rw [hyper_floor_eq s k, hRes] at hv
    exact hv
  exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hFlr hLe)

/-- Behavioral output proxy ignoring hidden internal cumulative `wear`. -/
def behaviorReserveObs (s : AllostasisState) : Nat := s.reserve
def AllostasisObsAgree (x y : AllostasisState) : Prop := behaviorReserveObs x = behaviorReserveObs y

def healthyAllostasis : AllostasisState := ⟨4, 2, 1, 3⟩
def wornOutAllostasis : AllostasisState := ⟨4, 2, 5, 3⟩

theorem allostasis_obs_agreement_witness :
    AllostasisObsAgree healthyAllostasis wornOutAllostasis ∧
    allostasisViable healthyAllostasis ∧
    ¬ allostasisViable wornOutAllostasis := by
  refine ⟨rfl, ⟨le_add_right_step 2 2, le_add_right_step 1 2⟩, ?_⟩
  intro hViab
  have hLe : 5 ≤ 3 := hViab.2
  have h4 : 5 ≤ 4 := Nat.le_trans hLe (Nat.le_succ 3)
  exact Nat.not_succ_le_self 4 h4

/-- **Observation Cone `FiberSplit` (`allostasis_wear_fiber_split`):** -/
theorem allostasis_wear_fiber_split
    (cert : AllostasisState → Prop)
    (hClosed : Kernel.Modal.Closed AllostasisObsAgree cert) :
    ((∀ s, cert s → allostasisViable s) → ¬ cert healthyAllostasis) ∧
    ((∀ s, allostasisViable s → cert s) → cert wornOutAllostasis) ∧
    ¬ ((∀ s, allostasisViable s → cert s) ∧ (∀ s, cert s → allostasisViable s)) :=
  Kernel.Modal.agree_refutes_closed_cert
    allostasis_obs_agreement_witness.1
    allostasis_obs_agreement_witness.2.1
    allostasis_obs_agreement_witness.2.2
    cert
    hClosed

def takePrefix {α : Type} (tr : Nat → α) : Nat → List α
  | 0 => [tr 0]
  | n + 1 => takePrefix tr n ++ [tr (n + 1)]

theorem takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : Nat → α} (T : Nat)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    takePrefix tr₁ T = takePrefix tr₂ T := by
  induction T with
  | zero =>
    change [tr₁ 0] = [tr₂ 0]
    rw [hAgree 0 (Nat.le_refl 0)]
  | succ k ih =>
    change takePrefix tr₁ k ++ [tr₁ (k + 1)] = takePrefix tr₂ k ++ [tr₂ (k + 1)]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (Nat.le_refl (k + 1))]

def foreverViableAllostasis (tr : Nat → AllostasisState) : Prop := ∀ t : Nat, allostasisViable (tr t)
def goodAllostasisTrace : Nat → AllostasisState := fun _ => healthyAllostasis
def lateWearCollapseTrace (T : Nat) : Nat → AllostasisState :=
  fun t => cond (Nat.ble t T) healthyAllostasis wornOutAllostasis

theorem lateWearCollapseTrace_unsafe (T : Nat) : ¬ foreverViableAllostasis (lateWearCollapseTrace T) := by
  intro hSafe
  have hBad := hSafe (T + 1)
  have hBle : Nat.ble (T + 1) T = false := by
    cases hB : Nat.ble (T + 1) T with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (Nat.not_succ_le_self T)
  unfold lateWearCollapseTrace at hBad
  rw [hBle] at hBad
  exact allostasis_obs_agreement_witness.2.2 hBad

/-- **Model–World Boundary (`验 ⊭`, `allostasis_prefix_undecided`):** -/
theorem allostasis_prefix_undecided (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, foreverViableAllostasis tr → refutes (takePrefix (fun t => behaviorReserveObs (tr t)) T) = false) :
    refutes (takePrefix (fun t => behaviorReserveObs (lateWearCollapseTrace T t)) T) = false := by
  have hPrefixEq :
      takePrefix (fun t => behaviorReserveObs (goodAllostasisTrace t)) T =
      takePrefix (fun t => behaviorReserveObs (lateWearCollapseTrace T t)) T := by
    apply takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change behaviorReserveObs (goodAllostasisTrace t) =
      behaviorReserveObs (cond (Nat.ble t T) healthyAllostasis wornOutAllostasis)
    rw [hBle]
    rfl
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → AllostasisState) => takePrefix (fun t => behaviorReserveObs (tr t)) n)
    T
    hPrefixEq
    (fun _ => ⟨le_add_right_step 2 2, le_add_right_step 1 2⟩)
    refutes
    hSound

def AllostasisLaw (s : AllostasisState) (_qualiaVal : Bool) : Prop := allostasisViable s

theorem allostasis_law_inhabited : AllostasisLaw healthyAllostasis false :=
  ⟨le_add_right_step 2 2, le_add_right_step 1 2⟩

/-- **Is–Ought / Qualia Boundary (`独 ⊭`, `allostasis_eval_indep`):**
Interoceptive predictive regulation and allostatic viability never entail phenomenal `qualia` or moral standing. -/
theorem allostasis_eval_indep :
    Independent AllostasisLaw ∧
    ¬ (∀ s qualiaVal, AllostasisLaw s qualiaVal → qualiaVal = true) := by
  have hIndep : Independent AllostasisLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail allostasis_law_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end NeuroExecutiveAllostasis.InteroceptiveAllostasis
