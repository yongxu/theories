import GenerativeViability.HoldBeforeSteeringTheory
import GenerativeViability.HoldBeforeSteeringOrdered

/-!
# Inhibitory Hold Witnesses, Frontier 1 False Alarms & Skill Compilation (`GenerativeViability.HoldBeforeSteeringWitnesses`)

Split leaf for `GenerativeViability.HoldBeforeSteering`: concrete hold witnesses,
Frontier 1 precision-calibrated false-alarm bounds, and Wave 3A skill compilation.
-/

namespace GenerativeViability.HoldBeforeSteering

open Becoming
open Becoming.EndogenousHeadroomDP
open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading

theorem inhibitory_hold_buys_reading_witness :
    let xs : List Bool := [false, true]
    let acts : List Bool := [false, true]
    let P : Plant Bool Bool :=
      ⟨fun w _ => w, fun w a => match CoreHelpers.boolEq w a with | true => 0 | false => 4,
       fun _ _ => 5, fun _ _ => false, 1⟩
    let ifaceDraw : Partition Bool → Nat :=
      fun O => if Nat.ble (classCount xs O) 1 then 0 else 1
    let fp : FlowParams := ⟨1, 3, 3, 1, 1, 1, 1⟩
    let O₀ : Partition Bool := ⟨fun _ => 0, 1⟩
    let probe : Probe Bool := ⟨fun w => match w with | true => 1 | false => 0, 1⟩
    let O' := refineByProbes O₀ [probe]
    let m : HeldForReading.Model Bool := ⟨xs, fun _ => 1⟩
    let gain : Bool → Nat := fun c => P.stepDraw c true
    let loss : Bool → Nat := fun c => P.stepDraw c false
    let forgone : Nat := (fp.lag - 1) * fp.dHold + probeChainDraw [probe]
    Viability.Kernel (holdInquiryProcess P xs acts ifaceDraw false fp)
      (fun st => fp.floor ≤ st.flow.res) (initHoldInquiryState fp false O₀ [probe] 8) ∧
    (gatedSteerOrbit fp 8 fp.lag).res < fp.floor ∧
    ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp 8) ∧
    fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs false) = .fin 4 ∧
    fiberHeadroom xs acts P.stepDebit O' (O'.obs false) = .fin 0 ∧
    (∃ s : Nat → Bool,
      m.committed (HeldForReading.shifted gain loss) .go + forgone ≤
        m.after (HeldForReading.shifted gain loss) (HeldForReading.byRule fun c => s (O'.obs c)) ∧
      m.committed (HeldForReading.shifted gain loss) .off + forgone ≤
        m.after (HeldForReading.shifted gain loss) (HeldForReading.byRule fun c => s (O'.obs c))) ∧
    ¬ (HeldForReading.shortfall m gain loss
        (fun c => HeldForReading.leastThrough m gain loss O₀.obs (O₀.obs c)) + forgone ≤
          HeldForReading.goExcess m gain loss) := by
  intro xs acts P ifaceDraw fp O₀ probe O' m gain loss forgone
  have hCoup := inhibitory_hold_buys_reading_and_avoids_debit P xs acts (by decide) false
    ifaceDraw fp O₀ [probe] false (.head _) 8 m rfl false true
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun y hy => by
      rcases ListTests.mem_cons_iff.mp hy with rfl | h1
      · exact ⟨.head _, by decide⟩
      · rw [ListTests.mem_singleton_iff.mp h1]; exact ⟨.tail _ (.head _), by decide⟩)
    (by decide)
  have hCrash := hCoup.2.2.1.2.2 (by decide)
  have _hDrop := hCoup.2.2.1.2.1 false 0 (.head _)
    (fun z hz => by
      have hzObs := (mem_fiber_iff.mp hz).2
      cases z
      · exact extLe_refl (.fin 0)
      · exact absurd hzObs (by decide))
    (fun a ha => by
      rcases ListTests.mem_cons_iff.mp ha with rfl | ha1
      · exact ⟨true, mem_fiber_iff.mpr ⟨.tail _ (.head _), rfl⟩, by decide⟩
      · rw [ListTests.mem_singleton_iff.mp ha1]
        exact ⟨false, mem_fiber_iff.mpr ⟨.head _, rfl⟩, by decide⟩)
  have hGain := hCoup.2.2.2.2 forgone ⟨by decide, by decide⟩
  have hHeadO0 : fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs false) = .fin 4 := rfl
  have hHeadO' : fiberHeadroom xs acts P.stepDebit O' (O'.obs false) = .fin 0 := by
    dsimp only [xs, acts, P, O', O₀, probe, refineByProbes, splitBy]
    rfl
  exact ⟨hCoup.2.1.2.2.2.2.1, hCrash.1, hCrash.2, hHeadO0, hHeadO', hGain, by decide⟩

/-! ## The Hold Witness -/

def witnessFlowParams : FlowParams := ⟨1, 3, 3, 1, 1, 1, 1⟩

def HoldKeepsFloorSteerFalls (fp : FlowParams) (res₀ : Nat) : Prop :=
  0 < fp.floor ∧
  2 ≤ fp.lag ∧
  fp.dHold < fp.dFast ∧
  fp.dSafe ≤ fp.renewSafe ∧
  Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
    (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) ∧
  ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp res₀)

theorem holdKeepsFloorSteerFalls_witness :
    HoldKeepsFloorSteerFalls witnessFlowParams 7 := by
  have hMain := inhibitory_hold_strictly_widens_steerable_headroom
    witnessFlowParams 7 (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, by decide, by decide, hMain.2.2.1, hMain.2.2.2.2.2⟩

/-! ## 4. Frontier 1 — Precision-Calibrated Inhibitory Hold (`止`) Under Pre-Hazard False Alarms -/

theorem nat_pred_le : ∀ n : Nat, Nat.pred n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ n

theorem nat_pred_mono : ∀ {a b : Nat}, a ≤ b → Nat.pred a ≤ Nat.pred b
  | _, _, .refl => Nat.le_refl _
  | _, b + 1, .step h => Nat.le_trans (nat_pred_mono h) (nat_pred_le b)

theorem nat_sub_le (a : Nat) : ∀ b : Nat, a - b ≤ a
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (nat_pred_le (a - b)) (nat_sub_le a b)

theorem nat_sub_mono_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a - k ≤ b - k
  | 0 => h
  | k + 1 => nat_pred_mono (nat_sub_mono_left h k)

theorem add_sub_self_right (a d : Nat) : (a + d) - d = a :=
  Nat.add_comm a d ▸ Naturals.add_sub_cancel_left d a

def alarmCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + alarmCount bs

def preHoldReserve (fp : FlowParams) (res : Nat) : List Bool → Nat
  | [] => res
  | b :: bs =>
    let nextRes := if b then res - fp.dHold else (res + fp.renewSafe) - fp.dSafe
    preHoldReserve fp nextRes bs

theorem preHoldReserve_balanced_eq (fp : FlowParams) (hBal : fp.renewSafe = fp.dSafe) :
    ∀ (alarms : List Bool) (res : Nat),
      preHoldReserve fp res alarms = res - alarmCount alarms * fp.dHold
  | [], res => by
    unfold preHoldReserve alarmCount
    rw [Nat.zero_mul, Nat.sub_zero]
  | false :: bs, res => by
    show preHoldReserve fp ((res + fp.renewSafe) - fp.dSafe) bs =
      res - (0 + alarmCount bs) * fp.dHold
    rw [hBal, add_sub_self_right res fp.dSafe, Nat.zero_add]
    exact preHoldReserve_balanced_eq fp hBal bs res
  | true :: bs, res => by
    show preHoldReserve fp (res - fp.dHold) bs =
      res - (1 + alarmCount bs) * fp.dHold
    rw [preHoldReserve_balanced_eq fp hBal bs (res - fp.dHold), sub_sub_eq]
    have hMul : fp.dHold + alarmCount bs * fp.dHold = (1 + alarmCount bs) * fp.dHold := by
      rw [Nat.add_comm 1 (alarmCount bs), Nat.succ_mul, Nat.add_comm]
    rw [hMul]

theorem chronic_false_alarms_exhaust_rescue_headroom
    (fp : FlowParams) (res₀ : Nat) (alarms : List Bool)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hBal : fp.renewSafe = fp.dSafe) :
    let holdDraw := fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)
    (Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp (preHoldReserve fp res₀ alarms)) ↔
      fp.floor + (alarmCount alarms * fp.dHold + holdDraw) ≤ res₀) ∧
    (res₀ < fp.floor + (alarmCount alarms * fp.dHold + holdDraw) →
      ¬ Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp (preHoldReserve fp res₀ alarms))) ∧
    (let cf2Alarms := [true, false, true, false, true, false]
     Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
       (fun st => witnessFlowParams.floor ≤ st.res) (initFlowState witnessFlowParams 8) ∧
     ¬ Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
         (fun st => witnessFlowParams.floor ≤ st.res)
         (initFlowState witnessFlowParams (preHoldReserve witnessFlowParams 8 cf2Alarms))) := by
  intro holdDraw
  have hSafe : fp.dSafe ≤ fp.renewSafe := Nat.le_of_eq hBal.symm
  have hBase := (inhibitory_hold_strictly_widens_steerable_headroom fp
    (preHoldReserve fp res₀ alarms) hFloor hLag hHoldLt hSafe).1.1
  have hPreEq := preHoldReserve_balanced_eq fp hBal alarms res₀
  have hPos : 0 < fp.floor + holdDraw := Nat.lt_of_lt_of_le hFloor (Nat.le_add_right _ _)
  have hArith : fp.floor + holdDraw ≤ res₀ - alarmCount alarms * fp.dHold ↔
      fp.floor + (alarmCount alarms * fp.dHold + holdDraw) ≤ res₀ := by
    refine ⟨fun hLe => ?_, fun hLe => ?_⟩
    · have h1 := add_le_of_pos_le_sub hPos hLe
      rw [Nat.add_assoc fp.floor holdDraw (alarmCount alarms * fp.dHold),
          Nat.add_comm holdDraw (alarmCount alarms * fp.dHold)] at h1
      exact h1
    · have h1 : alarmCount alarms * fp.dHold + (fp.floor + holdDraw) ≤ res₀ := by
        rw [← Nat.add_assoc fp.floor (alarmCount alarms * fp.dHold) holdDraw,
            Nat.add_comm fp.floor (alarmCount alarms * fp.dHold),
            Nat.add_assoc] at hLe
        exact hLe
      exact Naturals.le_sub_of_add_le (Nat.add_comm (fp.floor + holdDraw) _ ▸ h1)
  have hMainIff : Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp (preHoldReserve fp res₀ alarms)) ↔
      fp.floor + (alarmCount alarms * fp.dHold + holdDraw) ≤ res₀ := by
    refine hBase.trans ?_
    rw [hPreEq]
    exact hArith
  refine ⟨hMainIff, fun hLt hK => Nat.not_le_of_lt hLt (hMainIff.mp hK), ?_⟩
  have hClean8 := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams 8
    (by decide) (by decide) (by decide) (by decide)).1.1).mpr (by decide)
  have hCrash8 : ¬ Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
      (fun st => witnessFlowParams.floor ≤ st.res)
      (initFlowState witnessFlowParams
        (preHoldReserve witnessFlowParams 8 [true, false, true, false, true, false])) := by
    intro hK
    have hPreW := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams
      (preHoldReserve witnessFlowParams 8 [true, false, true, false, true, false])
      (by decide) (by decide) (by decide) (by decide)).1.1).mp hK
    exact absurd hPreW (by decide)
  exact ⟨hClean8, hCrash8⟩

def cappedPreHoldReserve (fp : FlowParams) (cap res : Nat) : List Bool → Nat
  | [] => res
  | b :: bs =>
    match b with
    | false => cappedPreHoldReserve fp cap ((res + fp.renewSafe) - fp.dSafe) bs
    | true =>
      match cap with
      | 0 => cappedPreHoldReserve fp 0 ((res + fp.renewSafe) - fp.dSafe) bs
      | c + 1 => cappedPreHoldReserve fp c (res - fp.dHold) bs

theorem cappedPreHoldReserve_ge (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    ∀ (alarms : List Bool) (cap res : Nat),
      res - cap * fp.dHold ≤ cappedPreHoldReserve fp cap res alarms
  | [], cap, res => nat_sub_le res (cap * fp.dHold)
  | false :: bs, cap, res => by
    unfold cappedPreHoldReserve
    have hGrow : res ≤ (res + fp.renewSafe) - fp.dSafe :=
      Naturals.le_sub_of_add_le (Nat.add_comm res fp.dSafe ▸ Nat.add_le_add (Nat.le_refl res) hSafe)
    exact Nat.le_trans (nat_sub_mono_left hGrow (cap * fp.dHold))
      (cappedPreHoldReserve_ge fp hSafe bs cap ((res + fp.renewSafe) - fp.dSafe))
  | true :: bs, 0, res => by
    unfold cappedPreHoldReserve
    have hGrow : res ≤ (res + fp.renewSafe) - fp.dSafe :=
      Naturals.le_sub_of_add_le (Nat.add_comm res fp.dSafe ▸ Nat.add_le_add (Nat.le_refl res) hSafe)
    exact Nat.le_trans (nat_sub_mono_left hGrow (0 * fp.dHold))
      (cappedPreHoldReserve_ge fp hSafe bs 0 ((res + fp.renewSafe) - fp.dSafe))
  | true :: bs, c + 1, res => by
    unfold cappedPreHoldReserve
    have hih := cappedPreHoldReserve_ge fp hSafe bs c (res - fp.dHold)
    rw [sub_sub_eq] at hih
    have hEq : fp.dHold + c * fp.dHold = (c + 1) * fp.dHold := by
      rw [Nat.succ_mul, Nat.add_comm]
    rwa [hEq] at hih

def isolatedAlarms : Bool → List Bool → Bool
  | _, [] => true
  | prev, b :: bs => (!(prev && b)) && isolatedAlarms b bs

def confirmPreHoldReserve (fp : FlowParams) (prev : Bool) (res : Nat) : List Bool → Nat
  | [] => res
  | b :: bs =>
    let nextRes := if prev && b then res - fp.dHold else (res + fp.renewSafe) - fp.dSafe
    confirmPreHoldReserve fp b nextRes bs

theorem confirmPreHoldReserve_isolated_ge (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    ∀ (alarms : List Bool) (prev : Bool) (res : Nat),
      isolatedAlarms prev alarms = true →
      res ≤ confirmPreHoldReserve fp prev res alarms
  | [], _, res, _ => Nat.le_refl res
  | b :: bs, prev, res, hIso => by
    unfold isolatedAlarms at hIso
    obtain ⟨hNotBoth, hRest⟩ := ListTests.and_true_iff.mp hIso
    have hFalse : (prev && b) = false := ListTests.not_true_iff.mp hNotBoth
    unfold confirmPreHoldReserve
    dsimp only
    rw [hFalse, if_neg (fun ht => Bool.noConfusion ht)]
    have hGrow : res ≤ (res + fp.renewSafe) - fp.dSafe :=
      Naturals.le_sub_of_add_le (Nat.add_comm res fp.dSafe ▸ Nat.add_le_add (Nat.le_refl res) hSafe)
    exact Nat.le_trans hGrow
      (confirmPreHoldReserve_isolated_ge fp hSafe bs b ((res + fp.renewSafe) - fp.dSafe) hRest)

theorem calibrated_hold_cap_and_two_tick_confirm_rescue
    (fp : FlowParams) (cap res₀ : Nat)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe)
    (hCapHead : fp.floor + (cap * fp.dHold + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))) ≤ res₀) :
    (∀ alarms : List Bool,
      Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res)
        (initFlowState fp (cappedPreHoldReserve fp cap res₀ alarms))) ∧
    (∀ (alarms : List Bool) (prev : Bool) (r₀ : Nat),
      isolatedAlarms prev alarms = true →
      fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀ →
      Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res)
        (initFlowState fp (confirmPreHoldReserve fp prev r₀ alarms))) ∧
    (let cf2Alarms := [true, false, true, false, true, false]
     Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
       (fun st => witnessFlowParams.floor ≤ st.res)
       (initFlowState witnessFlowParams (cappedPreHoldReserve witnessFlowParams 1 8 cf2Alarms)) ∧
     Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
       (fun st => witnessFlowParams.floor ≤ st.res)
       (initFlowState witnessFlowParams (confirmPreHoldReserve witnessFlowParams false 7 cf2Alarms))) := by
  let holdDraw := fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)
  have hSubHead : fp.floor + holdDraw ≤ res₀ - cap * fp.dHold := by
    have h1 : cap * fp.dHold + (fp.floor + holdDraw) ≤ res₀ := by
      change fp.floor + (cap * fp.dHold + holdDraw) ≤ res₀ at hCapHead
      rw [← Nat.add_assoc fp.floor (cap * fp.dHold) holdDraw,
          Nat.add_comm fp.floor (cap * fp.dHold), Nat.add_assoc] at hCapHead
      exact hCapHead
    exact Naturals.le_sub_of_add_le (Nat.add_comm (fp.floor + holdDraw) _ ▸ h1)
  refine ⟨fun alarms => ?_, fun alarms prev r₀ hIso hHead => ?_, ?_⟩
  · have hGe := Nat.le_trans hSubHead (cappedPreHoldReserve_ge fp hSafe alarms cap res₀)
    exact ((inhibitory_hold_strictly_widens_steerable_headroom fp
      (cappedPreHoldReserve fp cap res₀ alarms) hFloor hLag hHoldLt hSafe).1.1).mpr hGe
  · have hGe := Nat.le_trans hHead (confirmPreHoldReserve_isolated_ge fp hSafe alarms prev r₀ hIso)
    exact ((inhibitory_hold_strictly_widens_steerable_headroom fp
      (confirmPreHoldReserve fp prev r₀ alarms) hFloor hLag hHoldLt hSafe).1.1).mpr hGe
  · have hCap8 := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams
      (cappedPreHoldReserve witnessFlowParams 1 8 [true, false, true, false, true, false])
      (by decide) (by decide) (by decide) (by decide)).1.1).mpr (by decide)
    have hConf7 := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams
      (confirmPreHoldReserve witnessFlowParams false 7 [true, false, true, false, true, false])
      (by decide) (by decide) (by decide) (by decide)).1.1).mpr (by decide)
    exact ⟨hCap8, hConf7⟩


/-! ## 9. Wave 3A — Downward Skill Compilation (`観 → 習`) vs. Ossification -/

theorem skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification
    (fpShift : FlowParams) (res₀ renewal delibUpkeep compiledUpkeep tripwireUpkeep
      compileOutlay mismatchDraw : Nat)
    (hFloor : 0 < fpShift.floor)
    (hLag : 2 ≤ fpShift.lag)
    (hHoldLt : fpShift.dHold < fpShift.dFast)
    (hSafe : fpShift.dSafe ≤ fpShift.renewSafe)
    (hDelibDrain : renewal < delibUpkeep)
    (hTripwireBal : compiledUpkeep + tripwireUpkeep ≤ renewal)
    (hShiftCrash : renewal < compiledUpkeep + mismatchDraw)
    (hCompileHead :
      fpShift.floor + (compileOutlay + (fpShift.dFast + ((fpShift.lag - 1) * fpShift.dHold + fpShift.dGate))) ≤ res₀) :
    (∃ t : Nat,
      t ≤ (res₀ - fpShift.floor) / (delibUpkeep - renewal) + 1 ∧
      innerMetabolicOrbit res₀ renewal delibUpkeep t < fpShift.floor) ∧
    (∀ T : Nat,
      res₀ - compileOutlay ≤
        innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T ∧
      fpShift.floor ≤
        innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T) ∧
    (∃ t : Nat,
      t ≤ ((res₀ - compileOutlay) - fpShift.floor) / ((compiledUpkeep + mismatchDraw) - renewal) + 1 ∧
      innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + mismatchDraw) t < fpShift.floor) ∧
    (∀ T : Nat,
      let rAtShift :=
        innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T
      Viability.Kernel (flowProcess (inhibitoryHoldStep fpShift))
        (fun st => fpShift.floor ≤ st.res) (initFlowState fpShift rAtShift)) := by
  let holdDraw := fpShift.dFast + ((fpShift.lag - 1) * fpShift.dHold + fpShift.dGate)
  have hPostCompileHead : fpShift.floor + holdDraw ≤ res₀ - compileOutlay := by
    have h1 : compileOutlay + (fpShift.floor + holdDraw) ≤ res₀ := by
      change fpShift.floor + (compileOutlay + holdDraw) ≤ res₀ at hCompileHead
      rw [← Nat.add_assoc fpShift.floor compileOutlay holdDraw,
          Nat.add_comm fpShift.floor compileOutlay, Nat.add_assoc] at hCompileHead
      exact hCompileHead
    exact Naturals.le_sub_of_add_le (Nat.add_comm (fpShift.floor + holdDraw) _ ▸ h1)
  have hFloorPost : fpShift.floor ≤ res₀ - compileOutlay :=
    Nat.le_trans (Nat.le_add_right fpShift.floor holdDraw) hPostCompileHead
  have hStationary := innerMetabolic_viable_of_within_renewal fpShift.floor (res₀ - compileOutlay)
    renewal (compiledUpkeep + tripwireUpkeep) hFloorPost hTripwireBal
  obtain ⟨tDelib, htDelibLe, htDelibLt⟩ :=
    sharedPool_uncond_breaches ⟨fpShift.floor, res₀, renewal, delibUpkeep, 0, 0⟩ hFloor hDelibDrain
  rw [← innerMetabolicOrbit_eq_sharedOrbitUncond fpShift.floor res₀ renewal delibUpkeep tDelib] at htDelibLt
  obtain ⟨tOss, htOssLe, htOssLt⟩ :=
    sharedPool_uncond_breaches
      ⟨fpShift.floor, res₀ - compileOutlay, renewal, compiledUpkeep + mismatchDraw, 0, 0⟩
      hFloor hShiftCrash
  rw [← innerMetabolicOrbit_eq_sharedOrbitUncond fpShift.floor (res₀ - compileOutlay)
      renewal (compiledUpkeep + mismatchDraw) tOss] at htOssLt
  refine ⟨⟨tDelib, htDelibLe, htDelibLt⟩, hStationary.2, ⟨tOss, htOssLe, htOssLt⟩, fun T => ?_⟩
  have hGe := Nat.le_trans hPostCompileHead (hStationary.2 T).1
  exact ((inhibitory_hold_strictly_widens_steerable_headroom fpShift
    (innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T)
    hFloor hLag hHoldLt hSafe).1.1).mpr hGe


end GenerativeViability.HoldBeforeSteering
