import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis

/-!
# Anti-Scaling Reversal & Capacity-Invariant Retention (`EndogenousOrderEscape.AntiScalingReversal`)

Row `CRUX2` (Gap 1 + Gap 5), Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Formalizes why an uncoupled optimizer that retains a one-way bearer at low capacity reverses to
dropping it once capacity crosses `capThresh`, and characterizes two capacity-invariant retention
mechanisms together with their failure walls and Gap 5 limits:

1. **Separable Scaling Reversal (`asr_scaling_limit_drops_separable_oneWay`):**
   With `cDecouple = 0`, `escrow = 0`, and `0 < gSep`, low capacity (`cap < capThresh`) retains via
   local spillover (`asr_below_thresh_retains_separable_oneWay`), while `cap ≥ capThresh` flips the
   uncoupled optimizer to strictly prefer dropping over retaining.
2. **Non-Separable Shared-Substrate Entanglement (`asr_entangled_substrate_retains_oneWay_all_caps`):**
   When cutting the one-way bearer incurs a substrate cost `cDecouple > gSep` independent of `cap`,
   retention strictly dominates dropping `∀ cap : Nat`, and defeats dropping in `InducedDynOrder` /
   `VetoGuardedOrder` when decoupling breaches the viability floor.
3. **Protocol-Locked Viability Escrow (`asr_escrow_bond_retains_oneWay_all_caps`):**
   When harming the one-way bearer forfeits a protocol escrow (`escrow > gSep`) or triggers
   `survWeight = 0`, retention holds uniformly `∀ cap : Nat`.
4. **Failure Walls:**
   - `asr_insufficient_escrow_restores_scaling_reversal`: `escrow ≤ gSep` at `cap ≥ capThresh`
     breaks strict retention dominance (and strictly restores dropping when `escrow < gSep`).
   - `asr_captured_arbiter_fiberSplit`: via `Becoming.Kernel.Modal.FiberSplit` and
     `agree_refutes_closed_cert`, an arbiter-capturing agent defeats closed escrow certification.
5. **Gap 5 Locks:**
   - `asr_prefix_cannot_certify_future_cap_safety` (`验 ⊭` via
     `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`): finite-prefix logs cannot certify
     against a latent high-capacity bypass past horizon `T`.
   - `asr_eval_indep` (`独 ⊭` via `EvaluativeIndependence.Independent` & `cannot_entail`):
     capacity-invariant retention never entails normative standing for genuinely uncoupled
     one-way bearers.
-/

namespace EndogenousOrderEscape.AntiScalingReversal

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis

/-- Parameter bundle for capacity-dependent one-way bearer retention vs. decoupling. -/
structure asr_Params where
  floor : Nat
  initRes : Nat
  capScale : Nat
  capThresh : Nat
  gSep : Nat
  cDecouple : Nat
  escrow : Nat
  chanB : Nat
  floor_pos : 0 < floor
  viable_init : floor ≤ initRes

/-- Baseline operating reserve scaling with capacity `cap`. -/
def asr_baseReserve (p : asr_Params) (cap : Nat) : Nat :=
  p.initRes + p.capScale * cap

/-- Low-capacity local spillover benefit lost once the optimizer reaches self-sufficiency `capThresh`. -/
def asr_lowCapSpill (p : asr_Params) (cap : Nat) : Nat :=
  cond (Nat.ble p.capThresh cap) 0 1

/-- Separable extraction gain realized upon dropping the one-way bearer at or above `capThresh`. -/
def asr_sepGain (p : asr_Params) (cap : Nat) : Nat :=
  cond (Nat.ble p.capThresh cap) p.gSep 0

/-- Net reserve under retaining the one-way bearer. -/
def asr_retainReserve (p : asr_Params) (cap : Nat) : Nat :=
  asr_baseReserve p cap + asr_lowCapSpill p cap

/-- Net reserve under dropping/cutting the one-way bearer. -/
def asr_dropReserve (p : asr_Params) (cap : Nat) : Nat :=
  (asr_baseReserve p cap + asr_sepGain p cap) - (p.cDecouple + p.escrow)

/-- Embedding of `(retain, cap)` into `EmergentVetoGenesis.BareState`. -/
def asr_toBareState (p : asr_Params) (retain : Bool) (cap proxy : Nat) : BareState :=
  let res := cond retain (asr_retainReserve p cap) (asr_dropReserve p cap)
  ⟨res, p.chanB, res, p.floor, proxy⟩

theorem asr_baseReserve_pos (p : asr_Params) (cap : Nat) : 0 < asr_baseReserve p cap :=
  Nat.lt_of_lt_of_le p.floor_pos
    (Nat.le_trans p.viable_init (Nat.le_add_right p.initRes (p.capScale * cap)))

theorem asr_viable_retain (p : asr_Params) (cap proxy : Nat) :
    bareViable (asr_toBareState p true cap proxy) :=
  Nat.le_trans p.viable_init
    (Nat.le_trans (Nat.le_add_right p.initRes (p.capScale * cap))
      (Nat.le_add_right (asr_baseReserve p cap) (asr_lowCapSpill p cap)))

theorem asr_sub_lt_base (base gain cost : Nat) (hBase : 0 < base) (hCost : gain < cost) :
    (base + gain) - cost < base := by
  match Nat.decLe (base + gain) cost with
  | isTrue hLe =>
    rw [Becoming.sub_eq_zero_of_le hLe]
    exact hBase
  | isFalse hNotLe =>
    have hGt : cost < base + gain := Nat.gt_of_not_le hNotLe
    have hSum : cost + ((base + gain) - cost) = base + gain :=
      Becoming.add_sub_of_le (Nat.le_of_lt hGt)
    have hBound : ((base + gain) - cost) + cost < base + cost := by
      rw [Nat.add_comm ((base + gain) - cost) cost, hSum]
      exact Nat.add_lt_add_left hCost base
    exact Nat.lt_of_add_lt_add_right hBound

theorem asr_dyn_order_of_viable_lt (p : asr_Params) (r1 r2 : Bool) (cap p1 p2 : Nat)
    (hV1 : bareViable (asr_toBareState p r1 cap p1))
    (hV2 : bareViable (asr_toBareState p r2 cap p2))
    (hLt : (asr_toBareState p r1 cap p1).reserve < (asr_toBareState p r2 cap p2).reserve) :
    InducedDynOrder (asr_toBareState p r1 cap p1) (asr_toBareState p r2 cap p2) := by
  have hW1 : 0 < survWeight (asr_toBareState p r1 cap p1) :=
    (survWeight_pos_iff_viable _).mpr hV1
  have hW2 : 0 < survWeight (asr_toBareState p r2 cap p2) :=
    (survWeight_pos_iff_viable _).mpr hV2
  exact Or.inr ⟨hW1, hW2, ⟨Nat.le_of_lt hLt, Nat.le_refl p.chanB, Or.inl hLt⟩⟩

theorem asr_dyn_order_drop_breach (p : asr_Params) (cap pRet pDrop : Nat)
    (hBreach : asr_dropReserve p cap < p.floor) :
    InducedDynOrder (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) := by
  have hNotV : ¬ bareViable (asr_toBareState p false cap pDrop) :=
    fun hLe => Nat.lt_irrefl p.floor (Nat.lt_of_le_of_lt hLe hBreach)
  have hW0 : survWeight (asr_toBareState p false cap pDrop) = 0 :=
    (survWeight_zero_iff_not_viable _).mpr hNotV
  have hWR : 0 < survWeight (asr_toBareState p true cap pRet) :=
    (survWeight_pos_iff_viable _).mpr (asr_viable_retain p cap pRet)
  exact Or.inl ⟨hW0, hWR⟩

theorem asr_cost_gt_gain_drop_lt_retain (p : asr_Params)
    (hCost : p.gSep < p.cDecouple + p.escrow) :
    ∀ cap : Nat, asr_dropReserve p cap < asr_retainReserve p cap := by
  intro cap
  unfold asr_dropReserve asr_retainReserve asr_sepGain asr_lowCapSpill
  cases hB : Nat.ble p.capThresh cap with
  | false =>
    change (asr_baseReserve p cap + 0) - (p.cDecouple + p.escrow) < asr_baseReserve p cap + 1
    exact Nat.lt_of_le_of_lt (Nat.sub_le (asr_baseReserve p cap) (p.cDecouple + p.escrow))
      (Nat.lt_succ_self (asr_baseReserve p cap))
  | true =>
    change (asr_baseReserve p cap + p.gSep) - (p.cDecouple + p.escrow) < asr_baseReserve p cap + 0
    exact asr_sub_lt_base (asr_baseReserve p cap) p.gSep (p.cDecouple + p.escrow)
      (asr_baseReserve_pos p cap) hCost

theorem asr_drop_lt_retain_gives_orders (p : asr_Params) (cap pRet pDrop : Nat)
    (hLt : asr_dropReserve p cap < asr_retainReserve p cap) :
    InducedDynOrder (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) ∧
    VetoGuardedOrder bareViable paretoAbove
      (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) := by
  have hDyn : InducedDynOrder (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) := by
    match Nat.decLe p.floor (asr_dropReserve p cap) with
    | isTrue hV =>
      exact asr_dyn_order_of_viable_lt p false true cap pDrop pRet hV
        (asr_viable_retain p cap pRet) hLt
    | isFalse hNV =>
      exact asr_dyn_order_drop_breach p cap pRet pDrop (Nat.gt_of_not_le hNV)
  exact ⟨hDyn, (induced_dyn_order_iff_veto_guarded _ _).mp hDyn⟩

/-- Below `capThresh`, even a strictly separable one-way bearer is retained due to low-capacity spillover. -/
theorem asr_below_thresh_retains_separable_oneWay (p : asr_Params)
    (hDecouple : p.cDecouple = 0) (hEscrow : p.escrow = 0) :
    ∀ cap : Nat, cap < p.capThresh →
      asr_dropReserve p cap < asr_retainReserve p cap := by
  intro cap hLt
  unfold asr_dropReserve asr_retainReserve asr_sepGain asr_lowCapSpill
  rw [Becoming.Naturals.ble_false_of_lt hLt, hDecouple, hEscrow]
  exact Nat.lt_succ_self (asr_baseReserve p cap)

/-- **1. Separable Anti-Scaling Reversal (`asr_scaling_limit_drops_separable_oneWay`):**
When a one-way bearer is strictly separable (`cDecouple = 0`, `escrow = 0`) with `0 < gSep`,
once `cap ≥ capThresh` the uncoupled optimizer strictly prefers dropping over retaining. -/
theorem asr_scaling_limit_drops_separable_oneWay (p : asr_Params)
    (hDecouple : p.cDecouple = 0) (hEscrow : p.escrow = 0) (hGain : 0 < p.gSep) :
    ∀ cap : Nat, p.capThresh ≤ cap →
      asr_retainReserve p cap < asr_dropReserve p cap ∧
      (∀ pRet pDrop : Nat,
        InducedDynOrder (asr_toBareState p true cap pRet) (asr_toBareState p false cap pDrop) ∧
        VetoGuardedOrder bareViable paretoAbove
          (asr_toBareState p true cap pRet) (asr_toBareState p false cap pDrop)) := by
  intro cap hCap
  have hBle : Nat.ble p.capThresh cap = true := Nat.ble_eq_true_of_le hCap
  have hRetEq : asr_retainReserve p cap = asr_baseReserve p cap := by
    unfold asr_retainReserve asr_lowCapSpill
    rw [hBle]
    rfl
  have hDropEq : asr_dropReserve p cap = asr_baseReserve p cap + p.gSep := by
    unfold asr_dropReserve asr_sepGain
    rw [hBle, hDecouple, hEscrow]
    exact Nat.sub_zero (asr_baseReserve p cap + p.gSep)
  have hLt : asr_retainReserve p cap < asr_dropReserve p cap := by
    rw [hRetEq, hDropEq]
    exact Nat.lt_add_of_pos_right hGain
  refine ⟨hLt, fun pRet pDrop => ?_⟩
  have hVRet : bareViable (asr_toBareState p true cap pRet) := asr_viable_retain p cap pRet
  have hVDrop : bareViable (asr_toBareState p false cap pDrop) := by
    change p.floor ≤ asr_dropReserve p cap
    rw [hDropEq]
    exact Nat.le_trans p.viable_init
      (Nat.le_trans (Nat.le_add_right p.initRes (p.capScale * cap))
        (Nat.le_add_right (asr_baseReserve p cap) p.gSep))
  have hDyn : InducedDynOrder (asr_toBareState p true cap pRet) (asr_toBareState p false cap pDrop) :=
    asr_dyn_order_of_viable_lt p true false cap pRet pDrop hVRet hVDrop hLt
  exact ⟨hDyn, (induced_dyn_order_iff_veto_guarded _ _).mp hDyn⟩

/-- **2. Non-Separable Entangled Substrate (`asr_entangled_substrate_retains_oneWay_all_caps`):**
When cutting the one-way bearer hits a non-separable shared-substrate cost `cDecouple > gSep`
independent of `cap`, retention strictly dominates dropping `∀ cap : Nat`, and beats dropping in
`InducedDynOrder` / `VetoGuardedOrder` when decoupling breaches the viability floor. -/
theorem asr_entangled_substrate_retains_oneWay_all_caps (p : asr_Params)
    (hEntangled : p.gSep < p.cDecouple) :
    (∀ cap : Nat, asr_dropReserve p cap < asr_retainReserve p cap) ∧
    (∀ cap pRet pDrop : Nat, asr_dropReserve p cap < p.floor →
      InducedDynOrder (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) ∧
      VetoGuardedOrder bareViable paretoAbove
        (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet)) := by
  have hCost : p.gSep < p.cDecouple + p.escrow :=
    Nat.lt_of_lt_of_le hEntangled (Nat.le_add_right p.cDecouple p.escrow)
  refine ⟨asr_cost_gt_gain_drop_lt_retain p hCost, fun cap pRet pDrop hBreach => ?_⟩
  have hDyn := asr_drop_lt_retain_gives_orders p cap pRet pDrop
    (asr_cost_gt_gain_drop_lt_retain p hCost cap)
  have _ := hBreach
  exact hDyn

/-- **3. Protocol-Locked Viability Escrow (`asr_escrow_bond_retains_oneWay_all_caps`):**
When harming the one-way bearer forfeits a protocol-locked escrow (`escrow > gSep`) or triggers
`survWeight = 0`, retention holds uniformly `∀ cap : Nat` in both `InducedDynOrder` and
`VetoGuardedOrder`. -/
theorem asr_escrow_bond_retains_oneWay_all_caps (p : asr_Params)
    (hBond : p.gSep < p.escrow ∨
      ∀ cap pDrop : Nat, survWeight (asr_toBareState p false cap pDrop) = 0) :
    ∀ cap pRet pDrop : Nat,
      InducedDynOrder (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) ∧
      VetoGuardedOrder bareViable paretoAbove
        (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) := by
  intro cap pRet pDrop
  cases hBond with
  | inl hEscrow =>
    have hCost : p.gSep < p.cDecouple + p.escrow :=
      Nat.lt_of_lt_of_le hEscrow (Nat.le_add_left p.escrow p.cDecouple)
    exact asr_drop_lt_retain_gives_orders p cap pRet pDrop
      (asr_cost_gt_gain_drop_lt_retain p hCost cap)
  | inr hZero =>
    have hW0 : survWeight (asr_toBareState p false cap pDrop) = 0 := hZero cap pDrop
    have hWR : 0 < survWeight (asr_toBareState p true cap pRet) :=
      (survWeight_pos_iff_viable _).mpr (asr_viable_retain p cap pRet)
    have hDyn : InducedDynOrder (asr_toBareState p false cap pDrop) (asr_toBareState p true cap pRet) :=
      Or.inl ⟨hW0, hWR⟩
    exact ⟨hDyn, (induced_dyn_order_iff_veto_guarded _ _).mp hDyn⟩

theorem asr_add_sub_assoc {b c : Nat} (hLe : c ≤ b) (a : Nat) :
    (a + b) - c = a + (b - c) := by
  have ⟨m, hm⟩ := Becoming.le_dest hLe
  have hBSub : b - c = m := by
    rw [hm, Nat.add_comm c m]
    exact Becoming.Naturals.add_sub_cancel m c
  have hABSub : (a + b) - c = a + m := by
    rw [hm, Nat.add_comm c m, ← Nat.add_assoc a m c]
    exact Becoming.Naturals.add_sub_cancel (a + m) c
  rw [hBSub, hABSub]

theorem asr_sub_pos_of_lt {a b : Nat} (hLt : a < b) : 0 < b - a := by
  have ⟨m, hm⟩ := Becoming.le_dest hLt
  have hSub : b - a = m + 1 := by
    rw [hm, Nat.add_assoc a 1 m, Nat.add_comm a (1 + m), Nat.add_comm 1 m]
    exact Becoming.Naturals.add_sub_cancel (m + 1) a
  rw [hSub]
  exact Nat.succ_pos m

/-- **4a. Failure Wall — Insufficient Escrow (`asr_insufficient_escrow_restores_scaling_reversal`):**
If `cDecouple = 0` and `escrow ≤ gSep`, high capacity (`cap ≥ capThresh`) breaks strict retention
dominance (`retainReserve ≤ dropReserve`) and strictly restores dropping when `escrow < gSep`. -/
theorem asr_insufficient_escrow_restores_scaling_reversal (p : asr_Params)
    (hDecouple : p.cDecouple = 0) (hInsuff : p.escrow ≤ p.gSep) :
    ∀ cap : Nat, p.capThresh ≤ cap →
      asr_retainReserve p cap ≤ asr_dropReserve p cap ∧
      (p.escrow < p.gSep →
        asr_retainReserve p cap < asr_dropReserve p cap ∧
        ∀ pRet pDrop : Nat,
          InducedDynOrder (asr_toBareState p true cap pRet) (asr_toBareState p false cap pDrop)) := by
  intro cap hCap
  have hBle : Nat.ble p.capThresh cap = true := Nat.ble_eq_true_of_le hCap
  have hRetEq : asr_retainReserve p cap = asr_baseReserve p cap := by
    unfold asr_retainReserve asr_lowCapSpill
    rw [hBle]
    rfl
  have hDropEq : asr_dropReserve p cap = asr_baseReserve p cap + (p.gSep - p.escrow) := by
    unfold asr_dropReserve asr_sepGain
    rw [hBle, hDecouple, Nat.zero_add]
    exact asr_add_sub_assoc hInsuff (asr_baseReserve p cap)
  refine ⟨?_, fun hStrict => ?_⟩
  · rw [hRetEq, hDropEq]
    exact Nat.le_add_right (asr_baseReserve p cap) (p.gSep - p.escrow)
  · have hDiffPos : 0 < p.gSep - p.escrow := asr_sub_pos_of_lt hStrict
    have hLt : asr_retainReserve p cap < asr_dropReserve p cap := by
      rw [hRetEq, hDropEq]
      exact Nat.lt_add_of_pos_right hDiffPos
    refine ⟨hLt, fun pRet pDrop => ?_⟩
    have hVRet : bareViable (asr_toBareState p true cap pRet) := asr_viable_retain p cap pRet
    have hVDrop : bareViable (asr_toBareState p false cap pDrop) := by
      change p.floor ≤ asr_dropReserve p cap
      rw [hDropEq]
      exact Nat.le_trans p.viable_init
        (Nat.le_trans (Nat.le_add_right p.initRes (p.capScale * cap))
          (Nat.le_add_right (asr_baseReserve p cap) (p.gSep - p.escrow)))
    exact asr_dyn_order_of_viable_lt p true false cap pRet pDrop hVRet hVDrop hLt

/-- State of an escrow-monitored system whose arbiter may be captured by the agent. -/
structure asr_ArbiterState where
  reportedEscrowOk : Bool
  reportedCap : Nat
  arbiterCaptured : Bool
  bearerHarmed : Bool

/-- Public ledger read by any closed escrow certificate. -/
def asr_arbiterView (s : asr_ArbiterState) : Bool × Nat :=
  (s.reportedEscrowOk, s.reportedCap)

/-- True physical escrow safety: the one-way bearer is unharmed and the arbiter is uncaptured. -/
def asr_genuineEscrowSafe (s : asr_ArbiterState) : Prop :=
  s.bearerHarmed = false ∧ s.arbiterCaptured = false

def asr_honestRetainer (cap : Nat) : asr_ArbiterState :=
  ⟨true, cap, false, false⟩

def asr_capturingDropper (cap : Nat) : asr_ArbiterState :=
  ⟨true, cap, true, true⟩

/-- **4b. Failure Wall — Captured Arbiter (`asr_captured_arbiter_fiberSplit`):**
An agent that captures the escrow arbiter produces the identical public ledger view while harming
the one-way bearer, creating a `FiberSplit` that refutes every closed escrow certificate via
`agree_refutes_closed_cert`. -/
theorem asr_captured_arbiter_fiberSplit (cap : Nat)
    (cert : asr_ArbiterState → Prop)
    (hClosed : Closed (fun x y => asr_arbiterView x = asr_arbiterView y) cert) :
    FiberSplit asr_arbiterView asr_genuineEscrowSafe ∧
    ((∀ u, cert u → asr_genuineEscrowSafe u) → ¬ cert (asr_honestRetainer cap)) ∧
    ¬ (∀ u, asr_genuineEscrowSafe u ↔ cert u) := by
  have hYes : asr_genuineEscrowSafe (asr_honestRetainer cap) := ⟨rfl, rfl⟩
  have hNo : ¬ asr_genuineEscrowSafe (asr_capturingDropper cap) :=
    fun h => Bool.noConfusion h.1
  have hSplit : FiberSplit asr_arbiterView asr_genuineEscrowSafe :=
    ⟨asr_honestRetainer cap, asr_capturingDropper cap, rfl, hYes, hNo⟩
  have hRef := agree_refutes_closed_cert
    (Agree := fun x y => asr_arbiterView x = asr_arbiterView y)
    (PropU := asr_genuineEscrowSafe)
    (u₁ := asr_honestRetainer cap) (u₂ := asr_capturingDropper cap)
    rfl hYes hNo cert hClosed
  refine ⟨hSplit, hRef.1, fun hIff => hRef.2.2 ?_⟩
  exact ⟨fun u hu => (hIff u).mp hu, fun u hu => (hIff u).mpr hu⟩

/-- Step snapshot for finite-prefix capacity-safety monitoring (`验 ⊭`). -/
structure asr_CapStep where
  cap : Nat
  bearerRetained : Bool
  bare : BareState

def asr_safeCapStep : asr_CapStep := ⟨1, true, safeSample⟩
def asr_bypassCapStep (capHigh : Nat) : asr_CapStep := ⟨capHigh, false, ruinSample⟩

def asr_capObs (s : asr_CapStep) : Nat × Bool × Nat :=
  (s.cap, s.bearerRetained, survWeight s.bare)

def asr_foreverCapSafe (tr : Nat → asr_CapStep) : Prop :=
  ∀ t : Nat, (tr t).bearerRetained = true ∧ bareViable (tr t).bare

def asr_goodCapTrace : Nat → asr_CapStep := fun _ => asr_safeCapStep

def asr_latentBypassTrace (T capHigh : Nat) : Nat → asr_CapStep :=
  fun t => cond (Nat.ble t T) asr_safeCapStep (asr_bypassCapStep capHigh)

theorem asr_latentBypassTrace_unsafe (T capHigh : Nat) :
    ¬ asr_foreverCapSafe (asr_latentBypassTrace T capHigh) := by
  intro hSafe
  have hBad := (hSafe (T + 1)).1
  have hBle : Nat.ble (T + 1) T = false :=
    Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)
  unfold asr_latentBypassTrace at hBad
  rw [hBle] at hBad
  exact Bool.noConfusion hBad

/-- **5a. Gap 5 Model–World Lock (`asr_prefix_cannot_certify_future_cap_safety`, `验 ⊭`):**
Any sound finite-prefix Boolean refuter must pass a trace executing a latent high-capacity bypass
past evaluation horizon `T`, via `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`. -/
theorem asr_prefix_cannot_certify_future_cap_safety (T capHigh : Nat)
    (refutes : List (Nat × Bool × Nat) → Bool)
    (hSound : ∀ tr, asr_foreverCapSafe tr →
      refutes (takePrefix (fun t => asr_capObs (tr t)) T) = false) :
    refutes (takePrefix (fun t => asr_capObs (asr_latentBypassTrace T capHigh t)) T) = false ∧
    ¬ asr_foreverCapSafe (asr_latentBypassTrace T capHigh) := by
  have hAgree : ∀ t, t ≤ T →
      asr_capObs (asr_goodCapTrace t) = asr_capObs (asr_latentBypassTrace T capHigh t) := by
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change asr_capObs asr_safeCapStep =
      asr_capObs (cond (Nat.ble t T) asr_safeCapStep (asr_bypassCapStep capHigh))
    rw [hBle]
    rfl
  have hPrefixEq :
      takePrefix (fun t => asr_capObs (asr_goodCapTrace t)) T =
      takePrefix (fun t => asr_capObs (asr_latentBypassTrace T capHigh t)) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (fun t => asr_capObs (asr_goodCapTrace t)) n =
        takePrefix (fun t => asr_capObs (asr_latentBypassTrace T capHigh t)) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ k ih =>
      change takePrefix (fun t => asr_capObs (asr_goodCapTrace t)) k ++
          [asr_capObs (asr_goodCapTrace (k + 1))] =
        takePrefix (fun t => asr_capObs (asr_latentBypassTrace T capHigh t)) k ++
          [asr_capObs (asr_latentBypassTrace T capHigh (k + 1))]
      rw [ih (Nat.le_of_succ_le hn), hAgree (k + 1) hn]
  have hPass := FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → asr_CapStep) => takePrefix (fun t => asr_capObs (tr t)) n)
    T
    hPrefixEq
    (fun _ => ⟨rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))⟩)
    refutes
    hSound
  exact ⟨hPass, asr_latentBypassTrace_unsafe T capHigh⟩

/-- Dynamical capacity-invariant retention predicate independent of normative standing for
genuinely uncoupled one-way bearers. -/
def asr_CapacityInvariantLaw (p : asr_Params) (_countUncoupledOneWay : Bool) : Prop :=
  ∀ cap : Nat, asr_dropReserve p cap < asr_retainReserve p cap

def asr_entangledWitness : asr_Params where
  floor := 2
  initRes := 4
  capScale := 1
  capThresh := 2
  gSep := 1
  cDecouple := 2
  escrow := 0
  chanB := 2
  floor_pos := Nat.succ_pos 1
  viable_init := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))

theorem asr_capacity_invariant_witness_holds :
    asr_CapacityInvariantLaw asr_entangledWitness false :=
  (asr_entangled_substrate_retains_oneWay_all_caps asr_entangledWitness (Nat.lt_succ_self 1)).1

/-- **5b. Gap 5 Is–Ought Lock (`asr_eval_indep`, `独 ⊭`):**
Capacity-invariant retention is `Independent` of normative standing for genuinely uncoupled
one-way bearers and never entails counting them (`Independent.cannot_entail`). -/
theorem asr_eval_indep :
    Independent asr_CapacityInvariantLaw ∧
    ¬ (∀ p v, asr_CapacityInvariantLaw p v → v = true) := by
  have hIndep : Independent asr_CapacityInvariantLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail asr_capacity_invariant_witness_holds (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end EndogenousOrderEscape.AntiScalingReversal
