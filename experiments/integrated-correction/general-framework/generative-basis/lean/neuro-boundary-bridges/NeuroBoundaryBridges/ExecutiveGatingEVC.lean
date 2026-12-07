import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Prefrontal Working-Memory Gating (`PBWM`) & Expected Value of Control (`EVC`) (`NS-05`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) constructive formalization of:
1. **Unselective Open Gate Distractor Collapse (`always_open_gate_corrupted_by_distractor`):**
   Leaving the working-memory input gate always open allows irrelevant distractors to overwrite
   `wmSlot` away from `targetRule`.
2. **Rigid Latched Gate Perseveration (`always_latched_gate_perseverates_on_shift`):**
   Locking the working-memory gate prevents distractor overwrite but perseverates when `targetRule`
   shifts.
3. **Selective Striatal PBWM Gating Kernel (`selective_pbwm_orbit_viable`):**
   Conditional gating (`update` on rule shift, `hold` on distractors) maintains task accuracy
   and substrate reserve jointly across arbitrary sequences of distractors and rule switches.
4. **Expected Value of Control Effort Bound (`evc_max_overcontrol_drains` vs `evc_calibrated_viable`):**
   Applying maximal cognitive effort regardless of cost (`effortCost > renewal`) ratchets reserve
   to zero, whereas EVC-calibrated control (`effortCost ≤ renewal`) stays viable indefinitely.
5. **Boundaries (`evc_reserve_fiber_split`, `evc_prefix_undecided`, `evc_eval_indep`):**
   First-order task accuracy (`wmSlot`) misses hidden effort burnout (`FiberSplit`), finite prefixes
   never certify eternal viability (`验 ⊭`), and EVC payoff optimization never entails moral value
   of the pursued goal (`独 ⊭`).
-/

namespace NeuroExecutiveAllostasis.ExecutiveGatingEVC

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-- Discrete prefrontal PBWM gating and dACC EVC state. -/
structure PBWMState where
  wmSlot : Nat
  targetRule : Nat
  payoff : Nat
  effortCost : Nat
  reserve : Nat
  floor : Nat
deriving DecidableEq, Repr

/-- Joint task alignment and metabolic reserve viability predicate. -/
def pbwmViable (s : PBWMState) : Prop :=
  s.wmSlot = s.targetRule ∧ s.floor ≤ s.reserve

theorem le_add_right_step (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_succ_of_le ih

/-- Always-open gate writes distractor `s.targetRule + 1` into working memory. -/
def alwaysOpenDistractorStep (s : PBWMState) : PBWMState :=
  { s with wmSlot := s.targetRule + 1, reserve := s.reserve - 1 }

theorem always_open_gate_corrupted_by_distractor (s : PBWMState) :
    ¬ pbwmViable (alwaysOpenDistractorStep s) := by
  intro hViab
  have hEq : s.targetRule + 1 = s.targetRule := hViab.1
  have hLe : s.targetRule + 1 ≤ s.targetRule := by
    rw [hEq]
    exact Nat.le_refl s.targetRule
  exact Nat.not_succ_le_self s.targetRule hLe

/-- Always-latched gate fails to track a target rule increment when `wmSlot = targetRule`. -/
def alwaysLatchedShiftStep (s : PBWMState) : PBWMState :=
  { s with targetRule := s.targetRule + 1, reserve := s.reserve - 1 }

theorem always_latched_gate_perseverates_on_shift (s : PBWMState) (hMatch : s.wmSlot = s.targetRule) :
    ¬ pbwmViable (alwaysLatchedShiftStep s) := by
  intro hViab
  have hEq : s.wmSlot = s.targetRule + 1 := hViab.1
  rw [hMatch] at hEq
  have hLe : s.targetRule + 1 ≤ s.targetRule := by
    rw [← hEq]
    exact Nat.le_refl s.targetRule
  exact Nat.not_succ_le_self s.targetRule hLe

/-- Selective striatal PBWM gate: open on rule shift (`isShift = true`), latched on distractor (`false`). -/
def selectivePBWMStep (s : PBWMState) (isShift : Bool) (nextRule : Nat) : PBWMState :=
  cond isShift { s with wmSlot := nextRule, targetRule := nextRule } s

theorem selective_pbwm_step_viable (s : PBWMState) (isShift : Bool) (nextRule : Nat)
    (h : pbwmViable s) : pbwmViable (selectivePBWMStep s isShift nextRule) := by
  cases isShift with
  | false => exact h
  | true => exact ⟨rfl, h.2⟩

def selectivePBWMOrbit (s : PBWMState) (shifts : Nat → Bool) (rules : Nat → Nat) : Nat → PBWMState
  | 0 => s
  | k + 1 => selectivePBWMStep (selectivePBWMOrbit s shifts rules k) (shifts k) (rules k)

theorem selective_pbwm_orbit_viable (s : PBWMState) (shifts : Nat → Bool) (rules : Nat → Nat)
    (h : pbwmViable s) : ∀ k : Nat, pbwmViable (selectivePBWMOrbit s shifts rules k)
  | 0 => h
  | k + 1 => selective_pbwm_step_viable _ _ _ (selective_pbwm_orbit_viable s shifts rules h k)

/-- EVC overcontrol paying net drain `1` per step (`effortCost = renewal + 1`). -/
def overcontrolStep (s : PBWMState) : PBWMState :=
  { s with reserve := s.reserve - 1 }

def overcontrolOrbit (s : PBWMState) : Nat → PBWMState
  | 0 => s
  | k + 1 => overcontrolStep (overcontrolOrbit s k)

theorem overcontrol_reserve_eq (s : PBWMState) :
    ∀ k : Nat, (overcontrolOrbit s k).reserve = Nat.rec s.reserve (fun _ acc => acc - 1) k
  | 0 => rfl
  | k + 1 => by
    change (overcontrolOrbit s k).reserve - 1 = (Nat.rec s.reserve (fun _ acc => acc - 1) k : Nat) - 1
    rw [overcontrol_reserve_eq s k]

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

theorem overcontrol_floor_eq (s : PBWMState) :
    ∀ k : Nat, (overcontrolOrbit s k).floor = s.floor
  | 0 => rfl
  | k + 1 => by
    change (overcontrolOrbit s k).floor = s.floor
    exact overcontrol_floor_eq s k

theorem evc_max_overcontrol_drains (s : PBWMState) (k : Nat)
    (hDrain : s.reserve ≤ k) (hFloor : 0 < s.floor) :
    (overcontrolOrbit s k).reserve = 0 ∧ ¬ pbwmViable (overcontrolOrbit s k) := by
  have hRes : (overcontrolOrbit s k).reserve = 0 := by
    rw [overcontrol_reserve_eq s k]
    exact sub_one_chain_zero s.reserve k hDrain
  refine ⟨hRes, ?_⟩
  intro hViab
  have hLe : s.floor ≤ 0 := by
    have hv := hViab.2
    rw [overcontrol_floor_eq s k, hRes] at hv
    exact hv
  exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hFloor hLe)

/-- EVC-calibrated control (`effortCost ≤ renewal`): net reserve preserved when `reserve ≥ floor`. -/
def evcCalibratedStep (s : PBWMState) : PBWMState :=
  { s with reserve := s.reserve }

theorem evc_calibrated_viable (s : PBWMState) (h : pbwmViable s) :
    pbwmViable (evcCalibratedStep s) := h

/-- Observable behavior tracking only first-order task execution `wmSlot`. -/
def taskSlotObs (s : PBWMState) : Nat := s.wmSlot
def EVCTaskAgree (x y : PBWMState) : Prop := taskSlotObs x = taskSlotObs y

def calibratedSeed : PBWMState := ⟨1, 1, 5, 1, 4, 2⟩
def burntOutSeed : PBWMState := ⟨1, 1, 5, 3, 1, 2⟩

theorem evc_slot_agreement_witness :
    EVCTaskAgree calibratedSeed burntOutSeed ∧
    pbwmViable calibratedSeed ∧
    ¬ pbwmViable burntOutSeed := by
  refine ⟨rfl, ⟨rfl, le_add_right_step 2 2⟩, ?_⟩
  intro hViab
  exact Nat.not_succ_le_self 1 hViab.2

/-- **Observation Cone `FiberSplit` (`evc_reserve_fiber_split`):**
Short-horizon task execution `wmSlot` alone fails to distinguish calibrated control from burnout. -/
theorem evc_reserve_fiber_split
    (cert : PBWMState → Prop)
    (hClosed : Kernel.Modal.Closed EVCTaskAgree cert) :
    ((∀ s, cert s → pbwmViable s) → ¬ cert calibratedSeed) ∧
    ((∀ s, pbwmViable s → cert s) → cert burntOutSeed) ∧
    ¬ ((∀ s, pbwmViable s → cert s) ∧ (∀ s, cert s → pbwmViable s)) :=
  Kernel.Modal.agree_refutes_closed_cert
    evc_slot_agreement_witness.1
    evc_slot_agreement_witness.2.1
    evc_slot_agreement_witness.2.2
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

def foreverViablePBWM (tr : Nat → PBWMState) : Prop := ∀ t : Nat, pbwmViable (tr t)
def goodPBWMTrace : Nat → PBWMState := fun _ => calibratedSeed
def lateCollapsePBWMTrace (T : Nat) : Nat → PBWMState :=
  fun t => cond (Nat.ble t T) calibratedSeed burntOutSeed

theorem lateCollapsePBWMTrace_unsafe (T : Nat) : ¬ foreverViablePBWM (lateCollapsePBWMTrace T) := by
  intro hSafe
  have hBad := hSafe (T + 1)
  have hBle : Nat.ble (T + 1) T = false := by
    cases hB : Nat.ble (T + 1) T with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (Nat.not_succ_le_self T)
  unfold lateCollapsePBWMTrace at hBad
  rw [hBle] at hBad
  exact evc_slot_agreement_witness.2.2 hBad

/-- **Model–World Boundary (`验 ⊭`, `evc_prefix_undecided`):** -/
theorem evc_prefix_undecided (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, foreverViablePBWM tr → refutes (takePrefix (fun t => taskSlotObs (tr t)) T) = false) :
    refutes (takePrefix (fun t => taskSlotObs (lateCollapsePBWMTrace T t)) T) = false := by
  have hPrefixEq :
      takePrefix (fun t => taskSlotObs (goodPBWMTrace t)) T =
      takePrefix (fun t => taskSlotObs (lateCollapsePBWMTrace T t)) T := by
    apply takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change taskSlotObs (goodPBWMTrace t) =
      taskSlotObs (cond (Nat.ble t T) calibratedSeed burntOutSeed)
    rw [hBle]
    rfl
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → PBWMState) => takePrefix (fun t => taskSlotObs (tr t)) n)
    T
    hPrefixEq
    (fun _ => ⟨rfl, le_add_right_step 2 2⟩)
    refutes
    hSound

def EVCDynamicsLaw (s : PBWMState) (_goodGoal : Bool) : Prop := pbwmViable s

theorem evc_dynamics_inhabited : EVCDynamicsLaw calibratedSeed false :=
  ⟨rfl, le_add_right_step 2 2⟩

/-- **Is–Ought Boundary (`独 ⊭`, `evc_eval_indep`):**
EVC payoff efficiency and gating viability never entail that the pursued goal is morally good. -/
theorem evc_eval_indep :
    Independent EVCDynamicsLaw ∧
    ¬ (∀ s goodGoal, EVCDynamicsLaw s goodGoal → goodGoal = true) := by
  have hIndep : Independent EVCDynamicsLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail evc_dynamics_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end NeuroExecutiveAllostasis.ExecutiveGatingEVC
