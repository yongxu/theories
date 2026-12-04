import Becoming.ReadingSchedule
import Becoming.ChoiceCountCapture
import Becoming.Diagonal
import Becoming.OpenedCorrection
import Becoming.EvaluativeIndependence
import Becoming.PacedStock
import Becoming.Prelude
import GenerativeViability.Core

/-!
# Plan Transfer and Options (`GenerativeViability.PlanTransferAndOptions`)

27 November 2026 in `GenerativeViability.ReserveCoupledReading`; split out on 30 November 2026
(row NPF), statements and proofs unchanged except that the helper `nat_pred_mono` is replaced by
`Nat.pred_le_pred` (same statement) in two proofs, so that this module imports only
`GenerativeViability.Core`.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` only), strictly
zero axioms.

Proves L1 laws on plans made inside a model and on composite actions (read, not proved, as
imagination and inventing what can be done):

1. **Plan transfer from an imperfect model (§13):** `offline_imagination_safe_transfer` proves that
   any multi-step plan safe inside an imperfect internal model `Phat` with slack
   `plan.length * (εDraw + εRen)` transfers safely to the plant `P`;
   `imagination_transfer_creative_leap_and_delusion_wall` contrasts myopic trial collapse and an
   arbitrarily deep self-consistent wrong model (`delusionalCliffModel`) against a model with
   bounded error (`boundedCliffModel`) and single-step residual detection
   (`modelResidualMismatch`).
2. **Options (§14):** `option_synthesis_certifies_macro_viability_kernel` lifts multi-step primitive
   sequences `ω : List Act` into `Viability.Kernel` preserving micro-step floor safety, and
   `macro_option_synthesis_rescues_perfect_observation_deadlock` shows that even under perfect
   state observation where every constant primitive move fails (`twoStepOptionPlant`), composing
   `[false, true]` (prepare, then leap) certifies eternal viability, while depleted valley headroom
   (`res = 1`) still blocks the option.
-/

namespace GenerativeViability.PlanTransferAndOptions

open GenerativeViability.Core

open Becoming
open Becoming.EndogenousHeadroomDP

/-! ## 13. Wave 5A — Counterfactual Imagination vs. Self-Consistent Delusion (`P̂ ≠ P`) -/

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + b ≤ c + b) : a ≤ c := by
  induction b with
  | zero => exact h
  | succ k ih => exact ih (Nat.pred_le_pred h)

theorem nat_succ_sub_succ (n k : Nat) : (n + 1) - (k + 1) = n - k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

theorem nat_sub_add_cancel {m n : Nat} (h : m ≤ n) : (n - m) + m = n := by
  induction m generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => cases h
    | succ n' =>
      rw [nat_succ_sub_succ n' k]
      exact congrArg Nat.succ (ih (Nat.pred_le_pred h))

theorem nat_beq_refl (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

def planPreSafe {X Act : Type} (P : Plant X Act) : List Act → X → Nat → Bool
  | [] => fun _ res => Nat.ble P.floor res
  | a :: as => fun x res =>
    Nat.ble (P.floor + P.stepDraw x a) res &&
      planPreSafe P as (P.next x a) ((res - P.stepDraw x a) + P.renewal x a)

def planFinalState {X Act : Type} (P : Plant X Act) : List Act → X → X
  | [] => fun x => x
  | a :: as => fun x => planFinalState P as (P.next x a)

def planFinalReserve {X Act : Type} (P : Plant X Act) : List Act → X → Nat → Nat
  | [] => fun _ res => res
  | a :: as => fun x res =>
    planFinalReserve P as (P.next x a) ((res - P.stepDraw x a) + P.renewal x a)

def ModelErrorOnPlan {X Act : Type} (P Phat : Plant X Act) (εDraw εRen : Nat) :
    List Act → X → Prop
  | [] => fun _ => P.floor ≤ Phat.floor
  | a :: as => fun x =>
    P.floor ≤ Phat.floor ∧
    Phat.next x a = P.next x a ∧
    P.stepDraw x a ≤ Phat.stepDraw x a + εDraw ∧
    Phat.renewal x a ≤ P.renewal x a + εRen ∧
    ModelErrorOnPlan P Phat εDraw εRen as (P.next x a)

theorem offline_imagination_safe_transfer {X Act : Type}
    (P Phat : Plant X Act) (εDraw εRen : Nat)
    (plan : List Act) (x : X) (resHat resReal : Nat)
    (hModelErr : ModelErrorOnPlan P Phat εDraw εRen plan x)
    (hGap : resHat + plan.length * (εDraw + εRen) ≤ resReal)
    (hSafeHat : planPreSafe Phat plan x resHat = true) :
    planPreSafe P plan x resReal = true := by
  induction plan generalizing x resHat resReal with
  | nil =>
    unfold planPreSafe at hSafeHat ⊢
    unfold ModelErrorOnPlan at hModelErr
    have hResHat : Phat.floor ≤ resHat := (CoreHelpers.natBle_true_iff _ _).mp hSafeHat
    have hLe : resHat ≤ resReal := Nat.le_trans (Nat.le_add_right resHat _) hGap
    exact (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans hModelErr (Nat.le_trans hResHat hLe))
  | cons a as ih =>
    unfold ModelErrorOnPlan at hModelErr
    obtain ⟨hFloor, hNextEq, hDrawLe, hRenLe, hErrTail⟩ := hModelErr
    unfold planPreSafe at hSafeHat ⊢
    obtain ⟨hStepHat, hTailHat⟩ := ListTests.and_true_iff.mp hSafeHat
    have hStepHatLe : Phat.floor + Phat.stepDraw x a ≤ resHat :=
      (CoreHelpers.natBle_true_iff _ _).mp hStepHat
    have hLen : (a :: as).length * (εDraw + εRen) =
        (εDraw + εRen) + as.length * (εDraw + εRen) := by
      show (as.length + 1) * (εDraw + εRen) = (εDraw + εRen) + as.length * (εDraw + εRen)
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hLen] at hGap
    have hDrawRealLeRes : P.floor + P.stepDraw x a ≤ resReal := by
      have h1 : P.floor + P.stepDraw x a ≤ Phat.floor + (Phat.stepDraw x a + εDraw) :=
        Nat.add_le_add hFloor hDrawLe
      have h2 : Phat.floor + (Phat.stepDraw x a + εDraw) =
          (Phat.floor + Phat.stepDraw x a) + εDraw :=
        (Nat.add_assoc _ _ _).symm
      have h3 : (Phat.floor + Phat.stepDraw x a) + εDraw ≤ resHat + εDraw :=
        Nat.add_le_add_right hStepHatLe εDraw
      have h4 : resHat + εDraw ≤ resHat + ((εDraw + εRen) + as.length * (εDraw + εRen)) :=
        Nat.add_le_add_left
          (Nat.le_trans (Nat.le_add_right εDraw εRen) (Nat.le_add_right _ _)) resHat
      exact Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 (Nat.le_trans h4 hGap))
    have hDhatLe : Phat.stepDraw x a ≤ resHat :=
      Nat.le_trans (Nat.le_add_left _ _) hStepHatLe
    have hDrealLe : P.stepDraw x a ≤ resReal :=
      Nat.le_trans (Nat.le_add_left _ _) hDrawRealLeRes
    have hNextGap :
        ((resHat - Phat.stepDraw x a) + Phat.renewal x a) + as.length * (εDraw + εRen) ≤
          (resReal - P.stepDraw x a) + P.renewal x a := by
      apply nat_le_of_add_le_add_right (b := P.stepDraw x a)
      have hRhs : ((resReal - P.stepDraw x a) + P.renewal x a) + P.stepDraw x a =
          resReal + P.renewal x a := by
        rw [Nat.add_assoc, Nat.add_comm (P.renewal x a) (P.stepDraw x a), ← Nat.add_assoc,
            nat_sub_add_cancel hDrealLe]
      rw [hRhs]
      have hL1 :
          (((resHat - Phat.stepDraw x a) + Phat.renewal x a) + as.length * (εDraw + εRen)) +
            P.stepDraw x a ≤
          (((resHat - Phat.stepDraw x a) + (P.renewal x a + εRen)) + as.length * (εDraw + εRen)) +
            (Phat.stepDraw x a + εDraw) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hRenLe _) _) hDrawLe
      let a₀ := resHat - Phat.stepDraw x a
      let dh := Phat.stepDraw x a
      let rr := P.renewal x a
      let T := as.length * (εDraw + εRen)
      have hReord :
          (((a₀ + (rr + εRen)) + T) + (dh + εDraw)) =
          (resHat + ((εDraw + εRen) + T)) + rr :=
        calc
          ((a₀ + (rr + εRen)) + T) + (dh + εDraw)
            = ((a₀ + (rr + εRen)) + T + dh) + εDraw := (Nat.add_assoc _ dh εDraw).symm
          _ = ((a₀ + (rr + εRen)) + dh + T) + εDraw := by rw [Nat.add_right_comm _ T dh]
          _ = ((a₀ + dh + (rr + εRen)) + T) + εDraw := by rw [Nat.add_right_comm a₀ (rr + εRen) dh]
          _ = ((resHat + (rr + εRen)) + T) + εDraw := by rw [nat_sub_add_cancel hDhatLe]
          _ = resHat + (((rr + εRen) + T) + εDraw) := by
            rw [Nat.add_assoc resHat (rr + εRen) T, Nat.add_assoc resHat ((rr + εRen) + T) εDraw]
          _ = resHat + ((rr + (εRen + T)) + εDraw) := by rw [Nat.add_assoc rr εRen T]
          _ = resHat + (rr + ((εRen + T) + εDraw)) := by rw [Nat.add_assoc rr (εRen + T) εDraw]
          _ = resHat + (((εRen + T) + εDraw) + rr) := by rw [Nat.add_comm rr ((εRen + T) + εDraw)]
          _ = (resHat + ((εRen + T) + εDraw)) + rr := (Nat.add_assoc _ _ _).symm
          _ = (resHat + (εDraw + (εRen + T))) + rr := by rw [Nat.add_comm (εRen + T) εDraw]
          _ = (resHat + ((εDraw + εRen) + T)) + rr := by rw [← Nat.add_assoc εDraw εRen T]
      exact Nat.le_trans hL1 (hReord ▸ Nat.add_le_add_right hGap rr)
    rw [hNextEq] at hTailHat
    exact ListTests.and_true_iff.mpr
      ⟨(CoreHelpers.natBle_true_iff _ _).mpr hDrawRealLeRes,
       ih (P.next x a)
         ((resHat - Phat.stepDraw x a) + Phat.renewal x a)
         ((resReal - P.stepDraw x a) + P.renewal x a)
         hErrTail hNextGap hTailHat⟩

def modelResidualMismatch {X Act : Type} (P Phat : Plant X Act) (O : Partition X)
    (x : X) (a : Act) : Bool :=
  !(Nat.beq (O.obs (P.next x a)) (O.obs (Phat.next x a))) ||
    !(Nat.beq (P.stepDraw x a) (Phat.stepDraw x a))

theorem modelResidualMismatch_sound {X Act : Type} (P Phat : Plant X Act) (O : Partition X)
    (x : X) (a : Act) (hMis : modelResidualMismatch P Phat O x a = true) :
    P.next x a ≠ Phat.next x a ∨ P.stepDraw x a ≠ Phat.stepDraw x a := by
  unfold modelResidualMismatch at hMis
  cases hObs : Nat.beq (O.obs (P.next x a)) (O.obs (Phat.next x a)) with
  | false =>
    left
    intro hEq
    rw [hEq, nat_beq_refl] at hObs
    exact Bool.noConfusion hObs
  | true =>
    rw [hObs] at hMis
    right
    intro hEq
    rw [hEq, nat_beq_refl] at hMis
    exact Bool.noConfusion hMis

def cliffPlant : Plant (Fin 3) Bool where
  next x a :=
    match x.val with
    | 0 => match a with | false => f3_2 | true => f3_1
    | 1 => f3_1
    | _ + 2 => f3_2
  stepDraw x a :=
    match x.val with
    | 0 => match a with | false => 0 | true => 2
    | 1 => 1
    | _ + 2 => 4
  renewal x a :=
    match x.val with
    | 0 => match a with | false => 0 | true => 1
    | 1 => match a with | false => 1 | true => 3
    | _ + 2 => 0
  infeasible _ _ := false
  floor := 1

def boundedCliffModel : Plant (Fin 3) Bool where
  next := cliffPlant.next
  stepDraw x a :=
    match x.val with
    | 0 => match a with | false => 0 | true => 1
    | 1 => 0
    | _ + 2 => 3
  renewal := cliffPlant.renewal
  infeasible _ _ := false
  floor := 1

def delusionalCliffModel : Plant (Fin 3) Bool where
  next _ _ := f3_0
  stepDraw _ _ := 0
  renewal _ _ := 1
  infeasible _ _ := false
  floor := 1

def cliffObs : Partition (Fin 3) := ⟨fun x => x.val, 3⟩

def repeatAct : Nat → Bool → List Bool
  | 0 => fun _ => []
  | n + 1 => fun a => a :: repeatAct n a

theorem delusionalCliffModel_always_self_consistent (n : Nat) :
    ∀ r : Nat, 1 ≤ r →
      planPreSafe delusionalCliffModel (repeatAct n false) f3_0 r = true := by
  induction n with
  | zero =>
    intro r hr
    unfold repeatAct planPreSafe
    exact (CoreHelpers.natBle_true_iff _ _).mpr hr
  | succ k ih =>
    intro r hr
    unfold repeatAct planPreSafe
    have hStep : Nat.ble (delusionalCliffModel.floor + delusionalCliffModel.stepDraw f3_0 false) r = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr (by
        change 1 + 0 ≤ r
        rw [Nat.add_zero]
        exact hr)
    have hNextGe : 1 ≤ (r - delusionalCliffModel.stepDraw f3_0 false) +
        delusionalCliffModel.renewal f3_0 false := by
      change 1 ≤ (r - 0) + 1
      exact Nat.le_add_left 1 (r - 0)
    exact ListTests.and_true_iff.mpr ⟨hStep, ih _ hNextGe⟩

theorem imagination_transfer_creative_leap_and_delusion_wall :
    ModelErrorOnPlan cliffPlant boundedCliffModel 1 0 [true, true] f3_0 ∧
    planPreSafe boundedCliffModel [true, true] f3_0 2 = true ∧
    planPreSafe cliffPlant [true, true] f3_0 4 = true ∧
    planPreSafe cliffPlant [false, false] f3_0 4 = false ∧
    (∀ n r : Nat, 1 ≤ r →
      planPreSafe delusionalCliffModel (repeatAct n false) f3_0 r = true) ∧
    (modelResidualMismatch cliffPlant delusionalCliffModel cliffObs f3_0 false = true ∧
      (cliffPlant.next f3_0 false ≠ delusionalCliffModel.next f3_0 false ∨
       cliffPlant.stepDraw f3_0 false ≠ delusionalCliffModel.stepDraw f3_0 false)) := by
  have hErr : ModelErrorOnPlan cliffPlant boundedCliffModel 1 0 [true, true] f3_0 :=
    ⟨by decide, rfl, by decide, by decide,
     ⟨by decide, rfl, by decide, by decide, Nat.le_refl 1⟩⟩
  have hHatSafe : planPreSafe boundedCliffModel [true, true] f3_0 2 = true := by decide
  have hRealSafe : planPreSafe cliffPlant [true, true] f3_0 4 = true :=
    offline_imagination_safe_transfer cliffPlant boundedCliffModel 1 0 [true, true] f3_0 2 4
      hErr (by decide) hHatSafe
  have hMis : modelResidualMismatch cliffPlant delusionalCliffModel cliffObs f3_0 false = true := by
    decide
  exact ⟨hErr, hHatSafe, hRealSafe, by decide,
    delusionalCliffModel_always_self_consistent,
    ⟨hMis, modelResidualMismatch_sound cliffPlant delusionalCliffModel cliffObs f3_0 false hMis⟩⟩

/-! ## 14. Wave 5B — Macro-Action / Option Synthesis (Inventing What Can Be Done) -/

def optionStep {X Act : Type} (P : Plant X Act) (ω : List Act) (st : X × Nat) : X × Nat :=
  (planFinalState P ω st.1, planFinalReserve P ω st.1 st.2)

def optionProcess {X Act : Type} (P : Plant X Act) (ω : List Act) :
    Generative.Process (X × Nat) Unit :=
  Viability.disturbed (fun st (_ : Unit) => optionStep P ω st) (fun _ => True)

theorem option_synthesis_certifies_macro_viability_kernel {X Act : Type}
    (P : Plant X Act) (ω : List Act) (x₀ : X) (r₀ : Nat)
    (hMicroSafe : ∀ r : Nat, r₀ ≤ r → planPreSafe P ω x₀ r = true)
    (hStateCycle : planFinalState P ω x₀ = x₀)
    (hMacroRenew : ∀ r : Nat, r₀ ≤ r → r ≤ planFinalReserve P ω x₀ r) :
    Viability.Kernel (optionProcess P ω)
      (fun st => st.1 = x₀ ∧ r₀ ≤ st.2 ∧ planPreSafe P ω st.1 st.2 = true) (x₀, r₀) := by
  let Inv : X × Nat → Prop := fun st => st.1 = x₀ ∧ r₀ ≤ st.2 ∧ planPreSafe P ω st.1 st.2 = true
  have hCert : Viability.Certificate (optionProcess P ω) Inv Inv :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun st _ _ ⟨hX, hR, _⟩ => by
        dsimp only [Inv, optionStep]
        rw [hX]
        have hNextR : r₀ ≤ planFinalReserve P ω x₀ st.2 :=
          Nat.le_trans hR (hMacroRenew st.2 hR)
        rw [hStateCycle]
        exact ⟨rfl, hNextR, hMicroSafe (planFinalReserve P ω x₀ st.2) hNextR⟩⟩
  exact hCert.kernel ⟨rfl, Nat.le_refl r₀, hMicroSafe r₀ (Nat.le_refl r₀)⟩

def twoStepOptionPlant : Plant Bool Bool where
  next x a :=
    match x with
    | false => match a with | false => true | true => false
    | true => match a with | false => true | true => false
  stepDraw x a :=
    match x with
    | false => match a with | false => 1 | true => 3
    | true => 1
  renewal x a :=
    match x with
    | false => 0
    | true => match a with | false => 0 | true => 3
  infeasible _ _ := false
  floor := 1

def optionPrepareLeap : List Bool := [false, true]

def perfectBoolObs : Partition Bool := ⟨fun b => if b then 1 else 0, 2⟩

theorem macro_option_synthesis_rescues_perfect_observation_deadlock :
    perfectBoolObs.obs false ≠ perfectBoolObs.obs true ∧
    planPreSafe twoStepOptionPlant [false, false, false] false 3 = false ∧
    planPreSafe twoStepOptionPlant [true] false 3 = false ∧
    planPreSafe twoStepOptionPlant optionPrepareLeap false 1 = false ∧
    Viability.Kernel (optionProcess twoStepOptionPlant optionPrepareLeap)
      (fun st => st.1 = false ∧ 3 ≤ st.2 ∧
        planPreSafe twoStepOptionPlant optionPrepareLeap st.1 st.2 = true) (false, 3) := by
  have hMicro : ∀ r : Nat, 3 ≤ r → planPreSafe twoStepOptionPlant optionPrepareLeap false r = true := by
    intro r hr
    cases r with
    | zero => exact absurd hr (by decide)
    | succ r1 =>
      cases r1 with
      | zero => exact absurd hr (by decide)
      | succ r2 =>
        cases r2 with
        | zero => exact absurd hr (by decide)
        | succ k =>
          change Nat.ble (1 + 1) (k + 3) &&
            (Nat.ble (1 + 1) (((k + 3) - 1) + 0) &&
              Nat.ble 1 (((((k + 3) - 1) + 0) - 1) + 3)) = true
          have h1 : Nat.ble 2 (k + 3) = true :=
            (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (by decide) (Nat.le_add_left 3 k))
          have h2 : Nat.ble 2 (k + 2) = true :=
            (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (by decide) (Nat.le_add_left 2 k))
          have h3 : Nat.ble 1 (k + 4) = true :=
            (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (by decide) (Nat.le_add_left 4 k))
          exact ListTests.and_true_iff.mpr ⟨h1, ListTests.and_true_iff.mpr ⟨h2, h3⟩⟩
  have hRenew : ∀ r : Nat, 3 ≤ r → r ≤ planFinalReserve twoStepOptionPlant optionPrepareLeap false r := by
    intro r hr
    cases r with
    | zero => exact absurd hr (by decide)
    | succ r1 =>
      cases r1 with
      | zero => exact absurd hr (by decide)
      | succ r2 =>
        cases r2 with
        | zero => exact absurd hr (by decide)
        | succ k =>
          change k + 3 ≤ ((((k + 3) - 1) + 0) - 1) + 3
          exact Nat.le_succ (k + 3)
  exact ⟨by decide, by decide, by decide, by decide,
    option_synthesis_certifies_macro_viability_kernel
      twoStepOptionPlant optionPrepareLeap false 3 hMicro rfl hRenew⟩

end GenerativeViability.PlanTransferAndOptions

namespace GenerativeViability
export GenerativeViability.PlanTransferAndOptions (
  nat_le_of_add_le_add_right nat_succ_sub_succ nat_sub_add_cancel nat_beq_refl planPreSafe
  planFinalState planFinalReserve ModelErrorOnPlan offline_imagination_safe_transfer
  modelResidualMismatch modelResidualMismatch_sound cliffPlant boundedCliffModel
  delusionalCliffModel cliffObs repeatAct delusionalCliffModel_always_self_consistent
  imagination_transfer_creative_leap_and_delusion_wall optionStep optionProcess
  option_synthesis_certifies_macro_viability_kernel twoStepOptionPlant optionPrepareLeap
  perfectBoolObs macro_option_synthesis_rescues_perfect_observation_deadlock
)
end GenerativeViability
