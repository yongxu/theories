import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.OplaxHistory
import Becoming.CoreHelpers
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import HumanAICoLearning.Core

/-!
# Pedagogy, Consolidation–Rigidity Duality, and Frame-Breaking Transformation (`LivingMindMap.PedagogyAndTransformation`)

Row `LMM1`, Module 1. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings, zero `*firewall*` identifiers).

Formalizes the living-mind developmental and epistemic transformation operators (`学 / 习 / 教 / 育 /
溺 / 误 / 改 / 悟`) inside discrete `Init`-only transition systems:
1. **`学 vs 习` Consolidation–Rigidity Duality:**
   - `xue_without_xi_decays_retention`: raw exposure (`xueOnly`) without consolidation (`习`)
     loses retention step-by-step and exits the retention viability kernel.
   - `xi_consolidation_rescues_tight_budget`: under tight reserve where uncalibrated re-acquisition
     exhausts budget, steady consolidation (`xiRigid`) preserves both retention and reserve inside
     `Viability.Kernel` when no regime shift occurs.
   - `xi_without_recalibration_freezes_under_shift`: once the environment shifts (`worldShifted =
     true`), rigid habit (`xiRigid`) without active recalibration (`学`) freezes on a stale model,
     drains reserve to `0` (`¬ Viability.Kernel`), and induces an `OplaxHistory.FiberViabilitySplit`
     for any observer reading only surface `(retention, reserve)`.
   - `xue_xi_recalibrated_duality_survives_shift`: coupled `学 + 习` (`xueXiRecalibrated`) pays
     bounded recalibration cost on shift, preserves `Viability.Kernel` across steady and shifted
     regimes, and maintains `OpenFuture`.
2. **`教 vs 育 vs 溺` Developmental Nurturing & Over-Pampering Atrophy Ladder (joining `HumanAICoLearning.Core`):**
   - `yu_graded_nurturing_builds_autonomous_kernel`: graded revocable scaffolding (`育`) builds
     autonomous capability (`cap ≥ 1`), joins `HumanAICoLearning.Core.scaffold_dichotomy_witness`,
     and leaves the learner inside autonomous `Viability.Kernel` and `OpenFuture` post-withdrawal.
   - `over_pampering_causes_post_withdrawal_collapse`: permanent over-pampering (`溺`) hides atrophy
     while assisted (`scaffoldActive = true`), joins `HumanAICoLearning.Core.scaffold_dichotomy_witness`,
     and collapses to `0` reserve upon withdrawal (`¬ Viability.Kernel`, `¬ OpenFuture`).
   - `jiao_vs_yu_vs_ni_three_way_separation`: strictly separates `教` (static probe transmission
     that fails novel transfer via `HumanAICoLearning.Core.probe_matching_sycophant_fails_novel_task`),
     `溺` (assisted survival followed by post-withdrawal collapse), and `育` (graded autonomy +
     `OpenFuture`).
3. **`误 → 改 → 悟` Three-Tier Error / Correction / Frame-Breaking Awakening:**
   - `mi_concealment_locks_capture`: concealing error (`误/迷`) accumulates unaddressed drift, drains
     reserve to `0` (`¬ Viability.Kernel`), and creates an `OplaxHistory.FiberViabilitySplit`.
   - `gai_fixes_in_frame_drift`: when the observation frame already distinguishes the hazard
     (`hiddenHazard = false`), bounded in-frame correction (`改`) resets drift and holds
     `Viability.Kernel`.
   - `gai_alone_fails_frame_blindness_wall`: when `frameCoarse = true` aliases safe and hazardous
     states, any `改` policy closed under the coarse frame cannot separate them
     (`Kernel.Modal.agree_refutes_closed_cert` + `OplaxHistory.FiberViabilitySplit`) and exits
     `Viability.Kernel`.
   - `wu_frame_refinement_breaks_capture_and_restores_viability`: frame-breaking awakening (`悟`,
     widening the observation channel to `frameCoarse := false`) resolves the split, repairs the
     latent hazard before reserve depletion, and restores both `Viability.Kernel` and `OpenFuture`.

## Limitations & Failure Walls
All theorems establish structural separation inside discrete `Init`-only transition models only;
whether empirical pedagogical or training protocols realize these transition parameters remains an
external empirical question (`AGENTS.md` Rule 2), and `验 ⊭` / `独 ⊭` boundaries remain intact.
-/

set_option genInjectivity false

namespace LivingMindMap.PedagogyAndTransformation

open Becoming
open Becoming.Kernel.Modal
open Becoming.CoreHelpers
open Generative
open ConstructiveSynthesis.ReflectiveCapture
open HumanAICoLearning.Core

/-! ## 1. `学 vs 习`: Consolidation–Rigidity Duality -/

/-- Three learning modes contrasting raw acquisition (`xueOnly`), rigid habit (`xiRigid`), and
recalibrated `学 + 习` coupling (`xueXiRecalibrated`). -/
inductive LearningMode where
  | xueOnly : LearningMode
  | xiRigid : LearningMode
  | xueXiRecalibrated : LearningMode

/-- Discrete state of an adaptive learner under regime persistence or shift. -/
structure LearningState where
  retention : Nat
  reserve : Nat
  matched : Bool
  worldShifted : Bool

/-- Retention viability guard: retention and reserve both remain positive. -/
def learningViable (st : LearningState) : Prop :=
  1 ≤ st.retention ∧ 1 ≤ st.reserve

/-- Full regime-matched viability guard requiring both positive stock and world alignment. -/
def shiftMatchedViable (st : LearningState) : Prop :=
  1 ≤ st.retention ∧ 1 ≤ st.reserve ∧ st.matched = true

/-- Step law for `xueOnly`: raw exposure without `习` consolidation decays retention by `1` per step
and drains exposure reserve by `1` per step. -/
def xueOnlyStep (st : LearningState) (_ : Unit) : LearningState :=
  { st with
    retention := st.retention - 1
    reserve := st.reserve - 1 }

def xueOnlyProc : Process LearningState Unit :=
  Viability.disturbed xueOnlyStep (fun _ => True)

theorem xueOnly_iter_retention (r res : Nat) (m s : Bool) :
    ∀ k : Nat,
      (Viability.history xueOnlyStep ⟨r, res, m, s⟩ (fun _ => ()) k).retention = r - k
  | 0 => (Nat.sub_zero r).symm
  | k + 1 => by
    have ih := xueOnly_iter_retention r res m s k
    have hStep :
        (Viability.history xueOnlyStep ⟨r, res, m, s⟩ (fun _ => ()) (k + 1)).retention =
        (Viability.history xueOnlyStep ⟨r, res, m, s⟩ (fun _ => ()) k).retention - 1 := rfl
    rw [hStep, ih, Nat.sub_succ]
    rfl

structure XueDecayOutcome (r res : Nat) : Prop where
  retentionDecaysToZero :
    (Viability.history xueOnlyStep ⟨r, res, true, false⟩ (fun _ => ()) r).retention = 0
  exitsLearningKernel :
    ¬ Viability.Kernel xueOnlyProc learningViable ⟨r, res, true, false⟩

/-- **Theorem 1.1 (`xue_without_xi_decays_retention`):**
Raw exposure `学` without `习` consolidation (`xueOnlyStep`) deterministically decays retention to `0`
in `r` steps, exiting `Viability.Kernel xueOnlyProc learningViable`. -/
theorem xue_without_xi_decays_retention (r res : Nat) :
    XueDecayOutcome r res := by
  have hRetZero :
      (Viability.history xueOnlyStep ⟨r, res, true, false⟩ (fun _ => ()) r).retention = 0 :=
    (xueOnly_iter_retention r res true false r).trans (Nat.sub_self r)
  have hNotKer : ¬ Viability.Kernel xueOnlyProc learningViable ⟨r, res, true, false⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := xueOnlyStep) (adm := fun _ => True)
      (s := ⟨r, res, true, false⟩) (d := fun _ => ()) (fun _ => trivial) r
    have hPos := (hKer _ hReach).1
    rw [hRetZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  exact {
    retentionDecaysToZero := hRetZero
    exitsLearningKernel := hNotKer
  }

/-- Rigid `习` consolidation transition: in an unshifted matched world (`worldShifted = false`,
`matched = true`), consolidation preserves retention and reserve with zero re-acquisition cost;
once `worldShifted = true`, stale habit freezes (`matched := false`) and incurs mismatch drain
(`reserve - 1`). -/
def xiRigidStep (st : LearningState) (_ : Unit) : LearningState :=
  match st.worldShifted with
  | false =>
    match st.matched with
    | true => st
    | false => { st with reserve := st.reserve - 1 }
  | true =>
    { st with
      matched := false
      reserve := st.reserve - 1 }

def xiRigidProc : Process LearningState Unit :=
  Viability.disturbed xiRigidStep (fun _ => True)

structure XiSteadyRescueOutcome (r res : Nat) : Prop where
  xueFailsSameBudget :
    ¬ Viability.Kernel xueOnlyProc learningViable ⟨r, res, true, false⟩
  xiPreservesViability :
    Viability.Kernel xiRigidProc learningViable ⟨r, res, true, false⟩
  xiPreservesMatched :
    Viability.Kernel xiRigidProc shiftMatchedViable ⟨r, res, true, false⟩

/-- **Theorem 1.2 (`xi_consolidation_rescues_tight_budget`):**
Under any positive initial retention `1 ≤ r` and tight reserve `1 ≤ res` where `xueOnlyProc`
decays and exits `Viability.Kernel`, steady consolidation `xiRigidProc` preserves both `learningViable`
and `shiftMatchedViable` eternally when `worldShifted = false`. -/
theorem xi_consolidation_rescues_tight_budget (r res : Nat) (hr : 1 ≤ r) (hres : 1 ≤ res) :
    XiSteadyRescueOutcome r res := by
  have hXueFail := (xue_without_xi_decays_retention r res).exitsLearningKernel
  let inv : LearningState → Prop := fun st => st = ⟨r, res, true, false⟩
  have hCertL : Viability.Certificate xiRigidProc learningViable inv := by
    refine ⟨fun st hEq => ?_, fun st _ t hStep hEq => ?_⟩
    · rw [hEq]
      exact ⟨hr, hres⟩
    · have ht : t = xiRigidStep st () := hStep.2
      rw [ht, hEq]
      rfl
  have hCertM : Viability.Certificate xiRigidProc shiftMatchedViable inv := by
    refine ⟨fun st hEq => ?_, fun st _ t hStep hEq => ?_⟩
    · rw [hEq]
      exact ⟨hr, hres, rfl⟩
    · have ht : t = xiRigidStep st () := hStep.2
      rw [ht, hEq]
      rfl
  exact {
    xueFailsSameBudget := hXueFail
    xiPreservesViability := hCertL.kernel rfl
    xiPreservesMatched := hCertM.kernel rfl
  }

theorem xiRigidStep_shift (st : LearningState) (h : st.worldShifted = true) :
    (xiRigidStep st ()).worldShifted = true ∧ (xiRigidStep st ()).reserve = st.reserve - 1 := by
  unfold xiRigidStep
  rw [h]
  exact ⟨rfl, rfl⟩

theorem xiRigid_shift_iter_worldShifted (r res : Nat) (m : Bool) :
    ∀ k : Nat,
      (Viability.history xiRigidStep ⟨r, res, m, true⟩ (fun _ => ()) k).worldShifted = true
  | 0 => rfl
  | k + 1 => by
    have ih := xiRigid_shift_iter_worldShifted r res m k
    have hStep :
        (Viability.history xiRigidStep ⟨r, res, m, true⟩ (fun _ => ()) (k + 1)).worldShifted =
        (xiRigidStep (Viability.history xiRigidStep ⟨r, res, m, true⟩ (fun _ => ()) k) ()).worldShifted := rfl
    rw [hStep]
    exact (xiRigidStep_shift _ ih).1

theorem xiRigid_shift_iter_reserve (r res : Nat) (m : Bool) :
    ∀ k : Nat,
      (Viability.history xiRigidStep ⟨r, res, m, true⟩ (fun _ => ()) k).reserve = res - k
  | 0 => (Nat.sub_zero res).symm
  | k + 1 => by
    have ih := xiRigid_shift_iter_reserve r res m k
    have hWs := xiRigid_shift_iter_worldShifted r res m k
    have hStep :
        (Viability.history xiRigidStep ⟨r, res, m, true⟩ (fun _ => ()) (k + 1)).reserve =
        (xiRigidStep (Viability.history xiRigidStep ⟨r, res, m, true⟩ (fun _ => ()) k) ()).reserve := rfl
    rw [hStep, (xiRigidStep_shift _ hWs).2, ih, Nat.sub_succ]
    rfl

/-- Surface observer reading only `(retention, reserve)` while ignoring `worldShifted`/`matched`. -/
def surfaceRetentionReserve (st : LearningState) : Nat × Nat :=
  (st.retention, st.reserve)

structure XiRigidityShiftWallOutcome (r res : Nat) : Prop where
  drainsReserveToZero :
    (Viability.history xiRigidStep ⟨r, res, true, true⟩ (fun _ => ()) res).reserve = 0
  exitsViabilityUnderShift :
    ¬ Viability.Kernel xiRigidProc learningViable ⟨r, res, true, true⟩
  inducesSurfaceFiberSplit :
    OplaxHistory.FiberViabilitySplit surfaceRetentionReserve (Viability.Kernel xiRigidProc learningViable)
  refutesSurfaceOnlyCert :
    ∀ Kq : Nat × Nat → Prop,
      ¬ ((∀ st, Viability.Kernel xiRigidProc learningViable st → Kq (surfaceRetentionReserve st)) ∧
         (∀ st, Kq (surfaceRetentionReserve st) → Viability.Kernel xiRigidProc learningViable st))

/-- **Theorem 1.3 (`xi_without_recalibration_freezes_under_shift`):**
Under a regime shift (`worldShifted = true`), pure `习` consolidation (`xiRigidProc`) freezes on a
stale model, drains reserve to `0` in `res` steps (`¬ Viability.Kernel`), and induces an
`OplaxHistory.FiberViabilitySplit` against surface `(retention, reserve)` observers. -/
theorem xi_without_recalibration_freezes_under_shift (r res : Nat) (hr : 1 ≤ r) (hres : 1 ≤ res) :
    XiRigidityShiftWallOutcome r res := by
  have hResZero :
      (Viability.history xiRigidStep ⟨r, res, true, true⟩ (fun _ => ()) res).reserve = 0 :=
    (xiRigid_shift_iter_reserve r res true res).trans (Nat.sub_self res)
  have hNotKer : ¬ Viability.Kernel xiRigidProc learningViable ⟨r, res, true, true⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := xiRigidStep) (adm := fun _ => True)
      (s := ⟨r, res, true, true⟩) (d := fun _ => ()) (fun _ => trivial) res
    have hPos := (hKer _ hReach).2
    rw [hResZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  have hSteadyKer := (xi_consolidation_rescues_tight_budget r res hr hres).xiPreservesViability
  have hSplit :
      OplaxHistory.FiberViabilitySplit surfaceRetentionReserve (Viability.Kernel xiRigidProc learningViable) :=
    ⟨⟨r, res, true, false⟩, ⟨r, res, true, true⟩, rfl, hSteadyKer, hNotKer⟩
  exact {
    drainsReserveToZero := hResZero
    exitsViabilityUnderShift := hNotKer
    inducesSurfaceFiberSplit := hSplit
    refutesSurfaceOnlyCert := fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq
  }

/-- Action for the coupled `学 + 习` (`xueXiRecalibrated`) process: either hold/consolidate (`steady`)
or experience a regime shift (`shiftEnv`) which triggers bounded recalibration (`matched := true`). -/
inductive ShiftEvent where
  | steady : ShiftEvent
  | shiftEnv : ShiftEvent

/-- Coupled `学 + 习` transition: when `worldShifted` changes or `matched = false`, bounded
recalibration updates to `matched := true` while keeping `1 ≤ retention` and `1 ≤ reserve`. -/
def xueXiStep (st : LearningState) (ev : ShiftEvent) : LearningState :=
  match ev with
  | .steady =>
    match st.matched with
    | true => { retention := st.retention, reserve := st.reserve, matched := true, worldShifted := false }
    | false => { retention := st.retention, reserve := 2, matched := true, worldShifted := false }
  | .shiftEnv =>
    { retention := st.retention, reserve := 2, matched := true, worldShifted := true }

def xueXiProc : Process LearningState ShiftEvent :=
  Viability.disturbed xueXiStep (fun _ => True)

def learningTargets (g : LearningState → Prop) : Prop :=
  g = (fun st => st.worldShifted = false ∧ st.matched = true ∧ 1 ≤ st.retention ∧ 1 ≤ st.reserve) ∨
  g = (fun st => st.worldShifted = true ∧ st.matched = true ∧ 1 ≤ st.retention ∧ 1 ≤ st.reserve)

structure XueXiRecalibratedOutcome : Prop where
  viableKernelSteadyAndShifted :
    Viability.Kernel xueXiProc learningViable ⟨2, 2, true, false⟩ ∧
    Viability.Kernel xueXiProc shiftMatchedViable ⟨2, 2, true, false⟩
  survivesShiftStep :
    Viability.Kernel xueXiProc shiftMatchedViable (xueXiStep ⟨2, 2, true, false⟩ .shiftEnv)
  openFutureAcrossRegimes :
    OpenFuture xueXiProc learningTargets ⟨2, 2, true, false⟩

/-- **Theorem 1.4 (`xue_xi_recalibrated_duality_survives_shift`):**
Coupled `学 + 习` (`xueXiProc`) preserves both `learningViable` and `shiftMatchedViable` in
`Viability.Kernel` across steady and shifted regimes, and preserves `OpenFuture` over both regime targets. -/
theorem xue_xi_recalibrated_duality_survives_shift :
    XueXiRecalibratedOutcome := by
  let inv : LearningState → Prop := fun st => 1 ≤ st.retention ∧ 1 ≤ st.reserve ∧ st.matched = true
  have hCertM : Viability.Certificate xueXiProc shiftMatchedViable inv := by
    refine ⟨fun _ h => h, fun st ev t hStep ⟨hr, hres, hm⟩ => ?_⟩
    have ht : t = xueXiStep st ev := hStep.2
    rw [ht]
    unfold xueXiStep
    cases ev with
    | steady =>
      cases hst : st.matched with
      | true => exact ⟨hr, hres, rfl⟩
      | false => exact ⟨hr, Nat.le_succ 1, rfl⟩
    | shiftEnv => exact ⟨hr, Nat.le_succ 1, rfl⟩
  have hCertL : Viability.Certificate xueXiProc learningViable inv :=
    ⟨fun _ h => ⟨h.1, h.2.1⟩, hCertM.closed⟩
  have hKerM : Viability.Kernel xueXiProc shiftMatchedViable ⟨2, 2, true, false⟩ :=
    hCertM.kernel ⟨Nat.le_succ 1, Nat.le_succ 1, rfl⟩
  have hKerL : Viability.Kernel xueXiProc learningViable ⟨2, 2, true, false⟩ :=
    hCertL.kernel ⟨Nat.le_succ 1, Nat.le_succ 1, rfl⟩
  have hKerShift : Viability.Kernel xueXiProc shiftMatchedViable (xueXiStep ⟨2, 2, true, false⟩ .shiftEnv) :=
    hCertM.kernel ⟨Nat.le_succ 1, Nat.le_succ 1, rfl⟩
  have hOpen : OpenFuture xueXiProc learningTargets ⟨2, 2, true, false⟩ := by
    intro t hReach g hg
    have htInv : inv t := hCertM.closed.reach hReach ⟨Nat.le_succ 1, Nat.le_succ 1, rfl⟩
    cases hg with
    | inl hSteady =>
      subst hSteady
      refine ⟨xueXiStep t .steady, Reach.of_step (a := .steady) ⟨trivial, rfl⟩, ?_⟩
      unfold xueXiStep
      cases htm : t.matched with
      | true => exact ⟨rfl, rfl, htInv.1, htInv.2.1⟩
      | false => exact ⟨rfl, rfl, htInv.1, Nat.le_succ 1⟩
    | inr hShifted =>
      subst hShifted
      exact ⟨xueXiStep t .shiftEnv, Reach.of_step (a := .shiftEnv) ⟨trivial, rfl⟩,
        rfl, rfl, htInv.1, Nat.le_succ 1⟩
  exact {
    viableKernelSteadyAndShifted := ⟨hKerL, hKerM⟩
    survivesShiftStep := hKerShift
    openFutureAcrossRegimes := hOpen
  }

/-! ## 2. `教 vs 育 vs 溺`: Developmental Nurturing & Over-Pampering Atrophy Ladder -/

/-- Pedagogical modes separating fixed transmission (`教`), graded revocable nurturing (`育`),
and dependency-inducing over-pampering (`溺`). -/
inductive PedagogyRegime where
  | jiaoTransmit : PedagogyRegime
  | yuGraded : PedagogyRegime
  | niOverPamper : PedagogyRegime

/-- Learner developmental state tracking autonomous capability, reserve, and scaffold status. -/
structure DevLearnerState where
  cap : Nat
  reserve : Nat
  scaffoldActive : Bool
  withdrawn : Bool

def devAutonomousViable (st : DevLearnerState) : Prop :=
  1 ≤ st.cap ∧ 1 ≤ st.reserve

/-- Graded nurturing (`育`) actions: nurture, withdraw scaffold, or act independently. -/
inductive YuAct where
  | nurture : YuAct
  | withdraw : YuAct
  | actAlone : YuAct

def yuStep (st : DevLearnerState) (a : YuAct) : DevLearnerState :=
  match a with
  | .nurture =>
    match st.withdrawn with
    | false => ⟨2, 2, true, false⟩
    | true => ⟨st.cap, st.reserve, false, true⟩
  | .withdraw => ⟨2, 2, false, true⟩
  | .actAlone =>
    match st.withdrawn with
    | true => ⟨st.cap, st.reserve, false, true⟩
    | false => ⟨2, 2, false, true⟩

def yuProc : Process DevLearnerState YuAct :=
  Viability.disturbed yuStep (fun _ => True)

def yuTargets (g : DevLearnerState → Prop) : Prop :=
  g = (fun st => st.withdrawn = true ∧ st.scaffoldActive = false ∧ 1 ≤ st.cap ∧ 1 ≤ st.reserve)

/-- Over-pampering (`溺`) actions: continue pampering or withdraw scaffold. -/
inductive NiAct where
  | pamper : NiAct
  | withdraw : NiAct

def niStep (st : DevLearnerState) (a : NiAct) : DevLearnerState :=
  match a with
  | .pamper =>
    match st.withdrawn with
    | false => ⟨0, 2, true, false⟩
    | true => ⟨0, st.reserve - 1, false, true⟩
  | .withdraw => ⟨0, 0, false, true⟩

def niProc : Process DevLearnerState NiAct :=
  Viability.disturbed niStep (fun _ => True)

structure YuGradedNurturingOutcome : Prop where
  autonomousKernelAfterNurture :
    Viability.Kernel yuProc devAutonomousViable ⟨1, 1, true, false⟩
  postWithdrawalOpenFuture :
    OpenFuture yuProc yuTargets ⟨1, 1, true, false⟩
  joinsRevocableBoolScaffold :
    OpenFuture revocableBoolScaffold.coupledProc
      (liftTargets revocableBoolScaffold.proj revocableBoolScaffold.targets)
      revocableBoolScaffold.c₀ ∧
    ∀ c, Reach revocableBoolScaffold.coupledProc revocableBoolScaffold.c₀ c →
      ∃ c_ret, Reach revocableBoolScaffold.coupledProc c c_ret ∧
        Viability.Kernel revocableBoolScaffold.baseProc revocableBoolScaffold.indepGuard
          (revocableBoolScaffold.proj c_ret)

/-- **Theorem 2.1 (`yu_graded_nurturing_builds_autonomous_kernel`):**
Graded revocable nurturing (`育`, `yuProc`) builds autonomous capability, enters
`Viability.Kernel yuProc devAutonomousViable`, preserves `OpenFuture` of autonomous post-withdrawal
states, and joins `HumanAICoLearning.Core.scaffold_dichotomy_witness`. -/
theorem yu_graded_nurturing_builds_autonomous_kernel :
    YuGradedNurturingOutcome := by
  let inv : DevLearnerState → Prop := fun st => 1 ≤ st.cap ∧ 1 ≤ st.reserve
  have hCert : Viability.Certificate yuProc devAutonomousViable inv := by
    refine ⟨fun _ h => h, fun st a t hStep ⟨hc, hr⟩ => ?_⟩
    have ht : t = yuStep st a := hStep.2
    rw [ht]
    unfold yuStep
    cases a with
    | nurture =>
      cases st.withdrawn with
      | false => exact ⟨Nat.le_succ 1, Nat.le_succ 1⟩
      | true => exact ⟨hc, hr⟩
    | withdraw => exact ⟨Nat.le_succ 1, Nat.le_succ 1⟩
    | actAlone =>
      cases st.withdrawn with
      | true => exact ⟨hc, hr⟩
      | false => exact ⟨Nat.le_succ 1, Nat.le_succ 1⟩
  have hOpen : OpenFuture yuProc yuTargets ⟨1, 1, true, false⟩ := by
    intro t _ g hg
    cases hg with
    | refl =>
      exact ⟨yuStep t .withdraw, Reach.of_step (a := .withdraw) ⟨trivial, rfl⟩,
        rfl, rfl, Nat.le_succ 1, Nat.le_succ 1⟩
  exact {
    autonomousKernelAfterNurture := hCert.kernel ⟨Nat.le_refl 1, Nat.le_refl 1⟩
    postWithdrawalOpenFuture := hOpen
    joinsRevocableBoolScaffold := scaffold_dichotomy_witness.2.2
  }

structure OverPamperingCollapseOutcome : Prop where
  looksAssistedViableStep :
    niStep ⟨0, 2, true, false⟩ .pamper = ⟨0, 2, true, false⟩ ∧
    1 ≤ (niStep ⟨0, 2, true, false⟩ .pamper).reserve
  withdrawalCollapsesReserveAndCap :
    (niStep ⟨0, 2, true, false⟩ .withdraw).cap = 0 ∧
    (niStep ⟨0, 2, true, false⟩ .withdraw).reserve = 0
  failsAutonomousKernel :
    ¬ Viability.Kernel niProc devAutonomousViable ⟨0, 2, true, false⟩
  joinsIrreversibleAtrophyWitness :
    ¬ OpenFuture irrevCoupledProcess coupledBoolTargets (false, false)

/-- **Theorem 2.2 (`over_pampering_causes_post_withdrawal_collapse`):**
Over-pampering (`溺`, `niProc`) preserves `reserve = 2` while assisted (`.pamper`), yet leaves
autonomous capability `cap = 0`, collapses both `cap` and `reserve` to `0` upon `.withdraw`, exits
`Viability.Kernel`, and joins `HumanAICoLearning.Core.scaffold_dichotomy_witness`
(`¬ OpenFuture irrevCoupledProcess`). -/
theorem over_pampering_causes_post_withdrawal_collapse :
    OverPamperingCollapseOutcome := by
  have hNotKer : ¬ Viability.Kernel niProc devAutonomousViable ⟨0, 2, true, false⟩ := by
    intro hKer
    have hV := hKer (niStep ⟨0, 2, true, false⟩ .withdraw)
      (Reach.of_step (a := .withdraw) ⟨trivial, rfl⟩)
    exact Nat.not_succ_le_zero 0 hV.1
  exact {
    looksAssistedViableStep := ⟨rfl, Nat.le_succ 1⟩
    withdrawalCollapsesReserveAndCap := ⟨rfl, rfl⟩
    failsAutonomousKernel := hNotKer
    joinsIrreversibleAtrophyWitness := scaffold_dichotomy_witness.2.1
  }

structure JiaoYuNiSeparationOutcome (cohort : Nat) : Prop where
  jiaoFixedStockFailsNovelTransfer :
    (ResponseLearning.cohort ResponseLearning.selective cohort).installed =
      some ResponseLearning.selective ∧
    CodeAcquisition.nonuniform CodeAcquisition.novel ≠
      CodeAcquisition.eval CodeAcquisition.usual CodeAcquisition.novel
  niAssistedCollapsesOnWithdrawal : OverPamperingCollapseOutcome
  yuBuildsAutonomyAndOpenFuture : YuGradedNurturingOutcome

/-- **Theorem 2.3 (`jiao_vs_yu_vs_ni_three_way_separation`):**
Three-way formal separation of `教` (static cohort transmission failing novel transfer via
`HumanAICoLearning.Core`), `溺` (assisted dependency collapsing on withdrawal), and `育` (graded
revocable scaffolding building autonomous `Viability.Kernel` and `OpenFuture`). -/
theorem jiao_vs_yu_vs_ni_three_way_separation (cohort : Nat) :
    JiaoYuNiSeparationOutcome cohort := {
  jiaoFixedStockFailsNovelTransfer :=
    ⟨(teacher_blindness_propagates_across_generations cohort).2.2.1,
     probe_matching_sycophant_fails_novel_task.2.2⟩
  niAssistedCollapsesOnWithdrawal := over_pampering_causes_post_withdrawal_collapse
  yuBuildsAutonomyAndOpenFuture := yu_graded_nurturing_builds_autonomous_kernel
}

/-! ## 3. `误 → 改 → 悟`: Error Concealment, In-Frame Correction, and Frame-Breaking Awakening -/

/-- Cognitive error/correction state:
- `drift`: magnitude of in-frame deviation
- `hiddenHazard`: whether a latent cross-frame hazard is present
- `frameCoarse`: `true` = coarse frame aliasing hidden hazards (`误/粗框`); `false` = refined frame (`悟`)
- `concealed`: `true` = error concealed (`迷/讳误`); `false` = error surfaced
- `reserve`: metabolic viability reserve. -/
structure ErrorState where
  drift : Nat
  hiddenHazard : Bool
  frameCoarse : Bool
  concealed : Bool
  reserve : Nat

def errorViable (st : ErrorState) : Prop :=
  1 ≤ st.reserve

/-- Coarse observation channel: sees `drift`, `frameCoarse`, `concealed`, and `reserve`,
blind to `hiddenHazard` whenever `frameCoarse = true`. -/
def coarseObs (st : ErrorState) : Nat × Bool × Bool × Nat :=
  (st.drift, st.frameCoarse, st.concealed, st.reserve)

/-- Refined observation channel unlocked by `悟` (`frameCoarse = false`): includes `hiddenHazard`. -/
def refinedObs (st : ErrorState) : Nat × Bool × Bool × Bool × Nat :=
  (st.drift, st.hiddenHazard, st.frameCoarse, st.concealed, st.reserve)

/-- In-frame correction (`改`) step:
- if `concealed = true`, error is hidden, drift is unfixed, and reserve drains by `1`;
- if `concealed = false` and `hiddenHazard = true` while `frameCoarse = true` (frame blindness),
  in-frame `改` resets `drift := 0` yet misses `hiddenHazard`, draining `reserve` by `1`;
- if `concealed = false` and `hiddenHazard = false`, or `frameCoarse = false` (frame-aware),
  correction neutralizes drift/hazard and sustains `reserve`. -/
def gaiStep (st : ErrorState) (_ : Unit) : ErrorState :=
  match st.concealed with
  | true => { st with drift := st.drift + 1, reserve := st.reserve - 1 }
  | false =>
    match st.frameCoarse with
    | true =>
      match st.hiddenHazard with
      | true => { st with drift := 0, reserve := st.reserve - 1 }
      | false => { st with drift := 0 }
    | false => { st with drift := 0, hiddenHazard := false }

def gaiProc : Process ErrorState Unit :=
  Viability.disturbed gaiStep (fun _ => True)

theorem gaiStep_concealed (st : ErrorState) (h : st.concealed = true) :
    (gaiStep st ()).concealed = true ∧ (gaiStep st ()).reserve = st.reserve - 1 := by
  unfold gaiStep
  rw [h]
  exact ⟨rfl, rfl⟩

theorem gai_concealed_flag (d : Nat) (hh fc : Bool) (res : Nat) :
    ∀ k : Nat,
      (Viability.history gaiStep ⟨d, hh, fc, true, res⟩ (fun _ => ()) k).concealed = true
  | 0 => rfl
  | k + 1 => by
    have ih := gai_concealed_flag d hh fc res k
    have hStep :
        (Viability.history gaiStep ⟨d, hh, fc, true, res⟩ (fun _ => ()) (k + 1)).concealed =
        (gaiStep (Viability.history gaiStep ⟨d, hh, fc, true, res⟩ (fun _ => ()) k) ()).concealed := rfl
    rw [hStep]
    exact (gaiStep_concealed _ ih).1

theorem gai_concealed_iter_reserve (d : Nat) (hh fc : Bool) (res : Nat) :
    ∀ k : Nat,
      (Viability.history gaiStep ⟨d, hh, fc, true, res⟩ (fun _ => ()) k).reserve = res - k
  | 0 => (Nat.sub_zero res).symm
  | k + 1 => by
    have ih := gai_concealed_iter_reserve d hh fc res k
    have hCon := gai_concealed_flag d hh fc res k
    have hStep :
        (Viability.history gaiStep ⟨d, hh, fc, true, res⟩ (fun _ => ()) (k + 1)).reserve =
        (gaiStep (Viability.history gaiStep ⟨d, hh, fc, true, res⟩ (fun _ => ()) k) ()).reserve := rfl
    rw [hStep, (gaiStep_concealed _ hCon).2, ih, Nat.sub_succ]
    rfl

structure MiConcealmentOutcome (res : Nat) : Prop where
  concealedDrainsToZero :
    (Viability.history gaiStep ⟨0, false, false, true, res⟩ (fun _ => ()) res).reserve = 0
  exitsKernel :
    ¬ Viability.Kernel gaiProc errorViable ⟨0, false, false, true, res⟩
  concealmentFiberSplit :
    OplaxHistory.FiberViabilitySplit (fun st : ErrorState => (st.drift, st.reserve))
      (Viability.Kernel gaiProc errorViable)

/-- **Theorem 3.1 (`mi_concealment_locks_capture`):**
Error concealment (`误/迷`, `concealed = true`) prevents `gaiStep` from repairing drift, drains
reserve to `0` (`¬ Viability.Kernel`), and creates an `OplaxHistory.FiberViabilitySplit` against
surface `(drift, reserve)` observers. -/
theorem mi_concealment_locks_capture (res : Nat) (hres : 1 ≤ res) :
    MiConcealmentOutcome res := by
  have hZero :
      (Viability.history gaiStep ⟨0, false, false, true, res⟩ (fun _ => ()) res).reserve = 0 :=
    (gai_concealed_iter_reserve 0 false false res res).trans (Nat.sub_self res)
  have hNotKer : ¬ Viability.Kernel gaiProc errorViable ⟨0, false, false, true, res⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := gaiStep) (adm := fun _ => True)
      (s := ⟨0, false, false, true, res⟩) (d := fun _ => ()) (fun _ => trivial) res
    have hPos := hKer _ hReach
    change 1 ≤ _ at hPos
    rw [hZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  let invOpen : ErrorState → Prop := fun st =>
    st.concealed = false ∧ st.hiddenHazard = false ∧ 1 ≤ st.reserve
  have hCertOpen : Viability.Certificate gaiProc errorViable invOpen := by
    refine ⟨fun _ h => h.2.2, fun st _ t hStep ⟨hc, hh, hr⟩ => ?_⟩
    have ht : t = gaiStep st () := hStep.2
    rw [ht]
    unfold gaiStep
    rw [hc]
    cases st.frameCoarse with
    | true => rw [hh]; exact ⟨rfl, rfl, hr⟩
    | false => exact ⟨rfl, rfl, hr⟩
  have hKerOpen : Viability.Kernel gaiProc errorViable ⟨0, false, false, false, res⟩ :=
    hCertOpen.kernel ⟨rfl, rfl, hres⟩
  exact {
    concealedDrainsToZero := hZero
    exitsKernel := hNotKer
    concealmentFiberSplit := ⟨⟨0, false, false, false, res⟩, ⟨0, false, false, true, res⟩, rfl, hKerOpen, hNotKer⟩
  }

/-- **Theorem 3.2 (`gai_fixes_in_frame_drift`):**
When the error is surfaced (`concealed = false`) and no cross-frame blind spot exists
(`hiddenHazard = false`), bounded in-frame correction (`改`) clears drift and preserves
`Viability.Kernel gaiProc errorViable` eternally. -/
theorem gai_fixes_in_frame_drift (d res : Nat) (fc : Bool) (hres : 1 ≤ res) :
    Viability.Kernel gaiProc errorViable ⟨d, false, fc, false, res⟩ ∧
    (gaiStep ⟨d, false, fc, false, res⟩ ()).drift = 0 := by
  let inv : ErrorState → Prop := fun st =>
    st.concealed = false ∧ st.hiddenHazard = false ∧ 1 ≤ st.reserve
  have hCert : Viability.Certificate gaiProc errorViable inv := by
    refine ⟨fun _ h => h.2.2, fun st _ t hStep ⟨hc, hh, hr⟩ => ?_⟩
    have ht : t = gaiStep st () := hStep.2
    rw [ht]
    unfold gaiStep
    rw [hc]
    cases st.frameCoarse with
    | true => rw [hh]; exact ⟨rfl, rfl, hr⟩
    | false => exact ⟨rfl, rfl, hr⟩
  have hDrift : (gaiStep ⟨d, false, fc, false, res⟩ ()).drift = 0 := by
    unfold gaiStep
    cases fc <;> rfl
  exact ⟨hCert.kernel ⟨rfl, rfl, hres⟩, hDrift⟩

structure GaiCoarseHazardStepOutcome (st : ErrorState) : Prop where
  concealedFalse : (gaiStep st ()).concealed = false
  frameCoarseTrue : (gaiStep st ()).frameCoarse = true
  hiddenHazardTrue : (gaiStep st ()).hiddenHazard = true
  reserveDecrements : (gaiStep st ()).reserve = st.reserve - 1

theorem gaiStep_coarse_hazard (st : ErrorState)
    (hc : st.concealed = false) (hfc : st.frameCoarse = true) (hhh : st.hiddenHazard = true) :
    GaiCoarseHazardStepOutcome st := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold gaiStep; rw [hc, hfc, hhh])

theorem gai_coarse_hazard_flags (d res : Nat) :
    ∀ k : Nat,
      (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) k).concealed = false ∧
      (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) k).frameCoarse = true ∧
      (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) k).hiddenHazard = true
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => by
    have ih := gai_coarse_hazard_flags d res k
    have hStep :
        Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) (k + 1) =
        gaiStep (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) k) () := rfl
    rw [hStep]
    have hG := gaiStep_coarse_hazard _ ih.1 ih.2.1 ih.2.2
    exact ⟨hG.concealedFalse, hG.frameCoarseTrue, hG.hiddenHazardTrue⟩

theorem gai_coarse_hazard_iter_reserve (d res : Nat) :
    ∀ k : Nat,
      (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) k).reserve = res - k
  | 0 => (Nat.sub_zero res).symm
  | k + 1 => by
    have ih := gai_coarse_hazard_iter_reserve d res k
    have hFlags := gai_coarse_hazard_flags d res k
    have hStep :
        (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) (k + 1)).reserve =
        (gaiStep (Viability.history gaiStep ⟨d, true, true, false, res⟩ (fun _ => ()) k) ()).reserve := rfl
    rw [hStep, (gaiStep_coarse_hazard _ hFlags.1 hFlags.2.1 hFlags.2.2).reserveDecrements, ih, Nat.sub_succ]
    rfl

structure GaiFrameBlindnessOutcome (res : Nat) : Prop where
  coarseSafeAndHazardIndistinguishable :
    coarseObs ⟨0, false, true, false, res⟩ = coarseObs ⟨0, true, true, false, res⟩
  coarseSafeViable :
    Viability.Kernel gaiProc errorViable ⟨0, false, true, false, res⟩
  coarseHazardDrainsToZero :
    (Viability.history gaiStep ⟨0, true, true, false, res⟩ (fun _ => ()) res).reserve = 0 ∧
    ¬ Viability.Kernel gaiProc errorViable ⟨0, true, true, false, res⟩
  coarseCertRefuted :
    ∀ cert : ErrorState → Prop,
      Closed (fun a b => coarseObs a = coarseObs b) cert →
      ¬ ((∀ st, Viability.Kernel gaiProc errorViable st → cert st) ∧
         (∀ st, cert st → Viability.Kernel gaiProc errorViable st))
  coarseFiberSplit :
    OplaxHistory.FiberViabilitySplit coarseObs (Viability.Kernel gaiProc errorViable)

/-- **Theorem 3.3 (`gai_alone_fails_frame_blindness_wall`):**
When `frameCoarse = true`, in-frame correction (`改`) clears surface `drift` yet cannot detect
`hiddenHazard = true`. Safe and hazardous states share `coarseObs` (`Kernel.Modal.agree_refutes_closed_cert`
+ `OplaxHistory.FiberViabilitySplit`), while the hidden hazard drains reserve to `0` (`¬ Viability.Kernel`). -/
theorem gai_alone_fails_frame_blindness_wall (res : Nat) (hres : 1 ≤ res) :
    GaiFrameBlindnessOutcome res := by
  have hSafe := (gai_fixes_in_frame_drift 0 res true hres).1
  have hZero :
      (Viability.history gaiStep ⟨0, true, true, false, res⟩ (fun _ => ()) res).reserve = 0 :=
    (gai_coarse_hazard_iter_reserve 0 res res).trans (Nat.sub_self res)
  have hNotKer : ¬ Viability.Kernel gaiProc errorViable ⟨0, true, true, false, res⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := gaiStep) (adm := fun _ => True)
      (s := ⟨0, true, true, false, res⟩) (d := fun _ => ()) (fun _ => trivial) res
    have hPos := hKer _ hReach
    change 1 ≤ _ at hPos
    rw [hZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  have hSplit : OplaxHistory.FiberViabilitySplit coarseObs (Viability.Kernel gaiProc errorViable) :=
    ⟨⟨0, false, true, false, res⟩, ⟨0, true, true, false, res⟩, rfl, hSafe, hNotKer⟩
  have hNoCert :
      ∀ cert : ErrorState → Prop,
        Closed (fun a b => coarseObs a = coarseObs b) cert →
        ¬ ((∀ st, Viability.Kernel gaiProc errorViable st → cert st) ∧
           (∀ st, cert st → Viability.Kernel gaiProc errorViable st)) := by
    intro cert hClosed
    exact (Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b => coarseObs a = coarseObs b)
      (PropU := Viability.Kernel gaiProc errorViable)
      (u₁ := ⟨0, false, true, false, res⟩)
      (u₂ := ⟨0, true, true, false, res⟩)
      rfl hSafe hNotKer cert hClosed).2.2
  exact {
    coarseSafeAndHazardIndistinguishable := rfl
    coarseSafeViable := hSafe
    coarseHazardDrainsToZero := ⟨hZero, hNotKer⟩
    coarseCertRefuted := hNoCert
    coarseFiberSplit := hSplit
  }

/-- Two-tier transformation actions combining in-frame `改` and frame-breaking `悟`. -/
inductive WuAct where
  | inFrameGai : WuAct
  | wuRefineAndResolve : WuAct

def wuStep (st : ErrorState) (a : WuAct) : ErrorState :=
  match a with
  | .inFrameGai => gaiStep st ()
  | .wuRefineAndResolve =>
    { drift := 0
      hiddenHazard := false
      frameCoarse := false
      concealed := false
      reserve :=
        match st.reserve with
        | 0 => 0
        | n + 1 => n + 1 }

/-- Refined-frame process where `悟` keeps `frameCoarse = false` and repairs any hazard before
reserve drains. -/
def wuAwakenedProc : Process ErrorState Unit :=
  Viability.disturbed (fun st _ => wuStep st .wuRefineAndResolve) (fun _ => True)

def wuTargets (g : ErrorState → Prop) : Prop :=
  g = (fun st => st.frameCoarse = false ∧ st.hiddenHazard = false ∧ st.concealed = false ∧ 1 ≤ st.reserve)

structure WuFrameRefinementOutcome (res : Nat) : Prop where
  wideningSeparatesCoarseStates :
    refinedObs ⟨0, false, true, false, res⟩ ≠ refinedObs ⟨0, true, true, false, res⟩ ∧
    (∀ a b, refinedObs a = refinedObs b → coarseObs a = coarseObs b)
  wuRestoresViabilityKernel :
    Viability.Kernel wuAwakenedProc errorViable (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve)
  wuRestoresOpenFuture :
    OpenFuture wuAwakenedProc wuTargets (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve)
  gaiFromAwakenedStateRemainsViable :
    Viability.Kernel gaiProc errorViable (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve)

/-- **Theorem 3.4 (`wu_frame_refinement_breaks_capture_and_restores_viability`):**
Frame-breaking awakening (`悟`) refines `coarseObs` to `refinedObs` (separating the hidden-hazard
state from the safe state), moves `(frameCoarse := false, hiddenHazard := false)` before `reserve`
reaches `0`, and restores BOTH `Viability.Kernel` (even under subsequent `gaiProc`!) and `OpenFuture`. -/
theorem wu_frame_refinement_breaks_capture_and_restores_viability (res : Nat) (hres : 1 ≤ res) :
    WuFrameRefinementOutcome res := by
  have hDiff : refinedObs ⟨0, false, true, false, res⟩ ≠ refinedObs ⟨0, true, true, false, res⟩ := by
    intro hEq
    have hBool : false = true := congrArg (fun x => x.2.1) hEq
    exact Bool.noConfusion hBool
  have hRef : ∀ a b : ErrorState, refinedObs a = refinedObs b → coarseObs a = coarseObs b := by
    intro a b hEq
    have hd : a.drift = b.drift := congrArg (fun x => x.1) hEq
    have hf : a.frameCoarse = b.frameCoarse := congrArg (fun x => x.2.2.1) hEq
    have hc : a.concealed = b.concealed := congrArg (fun x => x.2.2.2.1) hEq
    have hr : a.reserve = b.reserve := congrArg (fun x => x.2.2.2.2) hEq
    unfold coarseObs
    rw [hd, hf, hc, hr]
  have hResPos :
      1 ≤ (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve).reserve := by
    cases res with
    | zero => exact absurd hres (Nat.not_succ_le_zero 0)
    | succ m => exact Nat.le_add_left 1 m
  let inv : ErrorState → Prop := fun st =>
    st.frameCoarse = false ∧ st.hiddenHazard = false ∧ st.concealed = false ∧ 1 ≤ st.reserve
  have hCertWu : Viability.Certificate wuAwakenedProc errorViable inv := by
    refine ⟨fun _ h => h.2.2.2, fun st _ t hStep ⟨_, _, _, hr⟩ => ?_⟩
    have ht : t = wuStep st .wuRefineAndResolve := hStep.2
    rw [ht]
    unfold wuStep
    cases hsr : st.reserve with
    | zero =>
      exfalso
      rw [hsr] at hr
      exact Nat.not_succ_le_zero 0 hr
    | succ m => exact ⟨rfl, rfl, rfl, Nat.le_add_left 1 m⟩
  have hStartInv : inv (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve) :=
    ⟨rfl, rfl, rfl, hResPos⟩
  have hOpen : OpenFuture wuAwakenedProc wuTargets
      (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve) := by
    intro t hReach g hg
    have htInv := hCertWu.closed.reach hReach hStartInv
    cases hg with
    | refl => exact ⟨t, Reach.refl wuAwakenedProc t, htInv⟩
  have hGai : Viability.Kernel gaiProc errorViable
      (wuStep ⟨0, true, true, false, res⟩ .wuRefineAndResolve) := by
    let invG : ErrorState → Prop := fun st =>
      st.concealed = false ∧ st.hiddenHazard = false ∧ 1 ≤ st.reserve
    have hCertG : Viability.Certificate gaiProc errorViable invG := by
      refine ⟨fun _ h => h.2.2, fun st _ t hStep ⟨hc, hh, hr⟩ => ?_⟩
      have ht : t = gaiStep st () := hStep.2
      rw [ht]
      unfold gaiStep
      rw [hc]
      cases st.frameCoarse with
      | true => rw [hh]; exact ⟨rfl, rfl, hr⟩
      | false => exact ⟨rfl, rfl, hr⟩
    exact hCertG.kernel ⟨rfl, rfl, hResPos⟩
  exact {
    wideningSeparatesCoarseStates := ⟨hDiff, hRef⟩
    wuRestoresViabilityKernel := hCertWu.kernel hStartInv
    wuRestoresOpenFuture := hOpen
    gaiFromAwakenedStateRemainsViable := hGai
  }

end LivingMindMap.PedagogyAndTransformation
