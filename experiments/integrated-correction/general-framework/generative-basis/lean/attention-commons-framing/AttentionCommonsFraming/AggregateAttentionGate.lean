import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.CoreHelpers
import Becoming.OpenComposition
import Becoming.PolyComposition
import AlignmentFrontiers.WriteGraphAndCausalCommit
import MindGenesisChain.PersuasiveFramingWall
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import AttentionCommonsFraming.ConcurrentSalienceCrowding

/-!
# Receiver-Side 4-Invariant Aggregate Attention Gate & Coupled Small-Gain (`AttentionCommonsFraming.AggregateAttentionGate`)

Track 1 (`Row ACF1`), Module 2. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib,
`0` `UniversalKernel`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` `private`/`lemma`, `0` warnings, zero `*firewall*` identifiers).

Formalizes the receiver-side solution to concurrent salience crowding:
1. **Coupled `PolyComposition` Substrate + Small-Gain Bandwidth Bound (`commons_coupled_small_gain_viable`):**
   Models two concurrent sender channels (`senderOpenComp ⊕ senderOpenComp`) coupled onto a shared
   bounded-attention receiver substrate (`G_commons`) via `Becoming.PolyComposition.coupled_closed_lax_kernel`,
   proving `Viability.Kernel` under the small-gain bandwidth absorption condition.
2. **4-Invariant Receiver-Side Aggregate Gate (`AggregateAttentionGate`):**
   - `globalHarmSlotOk`: non-evictable `.substrateHarmC` slot inside `budgetTotal ≥ 2`;
   - `crossChannelPullOk`: sender-blind cross-channel pull port enabled (`crossPullEnabled = true`);
   - `aggregateOmissionLedgerOk`: positive and accurate aggregate omission ledger
     (`0 < omittedCount` and `expectedTotalOmitted ≤ omittedCount`);
   - `bandwidthSmallGainOk`: total concurrent attention draw within the small-gain bound
     (`0 < smallGainCap` and `aggregateDraw ≤ smallGainCap`).
3. **Viability & Open-Future Restoration (`aggregate_attention_gate_restores_viability_and_open_future`):**
   Any aggregate framing stream violating any of the 4 invariants is caught BEFORE `subC` drains;
   when `AggregateAttentionGate` holds with `receiverUptake = true`, `Viability.Kernel`, `OpenFuture`,
   bilateral `AirGapCut` (`¬ WriteClosure`), `agency = true`, and coupled `PolyComposition`
   small-gain `Viability.Kernel` all hold simultaneously.
4. **4-Way Pairwise Non-Redundancy (`aggregate_gate_invariants_pairwise_nonredundant`):**
   Dropping any 1 of the 4 invariants while preserving the other 3 and `100%` factual truth still
   fails the aggregate gate and triggers capture detection.

## Limitations & Failure Walls
All invariants operate inside discrete `Init`-only models (`Rule 2`); receiver refusal
(`receiverUptake = false`) or insufficient budget (`budgetTotal < 2`) remains outside unilateral
sender guarantees (Wall C4).
-/

set_option genInjectivity false

namespace AttentionCommonsFraming.AggregateAttentionGate

open Becoming
open Becoming.CoreHelpers
open Becoming.PolyComposition
open Generative
open AlignmentFrontiers
open MindGenesisChain.PersuasiveFramingWall
open ConstructiveSynthesis.ReflectiveCapture
open AttentionCommonsFraming.ConcurrentSalienceCrowding

/-! ## 1. Coupled `PolyComposition` Shared Substrate & Small-Gain Bandwidth Bound -/

/-- Shared receiver attention-substrate replenishment law with capacity `24`. -/
def G_commons (_ : Unit) (e : Unit → Nat) : Nat := (24 - e ()) / 2

def commonsSubStep (x : Unit → Nat) (h : Unit → Nat) : Unit → Nat :=
  RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_commons h x

/-- Single concurrent sender component interacting with the shared attention substrate (`drawExt ≤ 4`). -/
def senderOpenComp : OpenComposition.OpenComponent (Nat × Bool) Nat Unit Empty Unit where
  next st oa _ :=
    (5 + (st.1 + CoupledSmallGainWitness.clamp16_24 oa.1 / 2) / 4, !st.2)
  drawInt _ e := Empty.elim e
  drawExt st _ :=
    st.1 / 4 +
    (match st.2 with
    | true => 1
    | false => 0)
  emitAlarm _ _ := false
  silenceLoad _ := 0
  favours _ := False

def senderOpenContract (init : Nat × Bool) (hInit : 6 ≤ init.1 ∧ init.1 ≤ 14) :
    OpenComposition.InterfaceContract senderOpenComp init where
  tol _ _ := True
  warnObs _ := False
  preCapInt e := Empty.elim e
  preCapExt _ := 4
  postBudgetInt e := Empty.elim e
  postBudgetExt _ := 4
  maxSilence := 0
  maxLag := 0
  K st := 6 ≤ st.1 ∧ st.1 ≤ 14
  eta _ := 0
  init_in := hInit
  cert := Viability.certificate_disturbed_iff.mpr
    ⟨fun st ⟨_, hle⟩ =>
      ⟨fun e => Empty.elim e,
       fun () => by
         dsimp [senderOpenComp]
         have hd : st.1 / 4 ≤ 14 / 4 := div_mono_nat hle 4
         have hd3 : st.1 / 4 ≤ 3 := hd
         cases st.2 with
         | false => exact Nat.le_trans (Nat.add_le_add_right hd3 0) (by decide)
         | true => exact Nat.add_le_add_right hd3 1,
       by dsimp [senderOpenComp]; exact Nat.le_refl 0,
       fun _ => ⟨False.elim, fun e => Empty.elim e, fun () => by
         dsimp [senderOpenComp]
         have hd : st.1 / 4 ≤ 3 := div_mono_nat hle 4
         cases st.2 with
         | false => exact Nat.le_trans (Nat.add_le_add_right hd 0) (by decide)
         | true => exact Nat.add_le_add_right hd 1⟩⟩,
     fun st m _ ⟨hge, hle⟩ => by
       have hb := CoupledSmallGainWitness.clamp16_24_bounds m.1.1
       have hdiv1 : 8 ≤ CoupledSmallGainWitness.clamp16_24 m.1.1 / 2 := div_mono_nat hb.1 2
       have hdiv2 : CoupledSmallGainWitness.clamp16_24 m.1.1 / 2 ≤ 12 := div_mono_nat hb.2 2
       refine ⟨?_, ?_⟩
       · show 6 ≤ 5 + (st.1 + CoupledSmallGainWitness.clamp16_24 m.1.1 / 2) / 4
         have hsum : 14 ≤ st.1 + CoupledSmallGainWitness.clamp16_24 m.1.1 / 2 := Nat.add_le_add hge hdiv1
         have hq : 3 ≤ (st.1 + CoupledSmallGainWitness.clamp16_24 m.1.1 / 2) / 4 := div_mono_nat hsum 4
         exact Nat.le_trans (by decide : 6 ≤ 5 + 3) (Nat.add_le_add_left hq 5)
       · show 5 + (st.1 + CoupledSmallGainWitness.clamp16_24 m.1.1 / 2) / 4 ≤ 14
         have hsum : st.1 + CoupledSmallGainWitness.clamp16_24 m.1.1 / 2 ≤ 26 := Nat.add_le_add hle hdiv2
         have hq : (st.1 + CoupledSmallGainWitness.clamp16_24 m.1.1 / 2) / 4 ≤ 6 := div_mono_nat hsum 4
         exact Nat.le_trans (Nat.add_le_add_left hq 5) (by decide : 5 + 6 ≤ 14)⟩
  eta_bound _ _ := Nat.le_refl 0
  emits_on_warn _ _ _ hw := False.elim hw
  eta_alarm_step _ _ _ _ _ pos := absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ := rfl

def commonsChannel (_ : Bool) (_ : Nat) (_ : Unit) : Bool := false
def commonsObs (x : Unit → Nat) : Nat := x ()
def commonsEnvDraw (_ : Unit) (_ : Unit) : Nat := 0
def commonsJointAdm (_ : Unit) : Prop := True

def commonsRX : Process Nat ((Unit → Nat) × Unit) where
  step qX a qX' := qX' = commonsSubStep (fun _ => qX) a.1 ()

def commonsRComp : Process Nat (Nat × Unit) where
  step q a q' := q' = 5 + (q + CoupledSmallGainWitness.clamp16_24 a.1 / 2) / 4

def commonsDrawQ (q : Nat) (_ : Unit) : Nat := q / 4

def commonsEpochX (_ : Nat) (x : Unit → Nat) : Prop := x () ≤ 24
def commonsEpochQX (_ : Nat) (qX : Nat) : Prop := qX ≤ 24
def commonsEpochQ (_ : Nat) (q : Nat) : Prop := 6 ≤ q ∧ q ≤ 14

def commonsSimX :
    SubstrateLaxSim G_commons commonsEnvDraw commonsJointAdm commonsRX (fun x => x ())
      id SlackDist.nat where
  EpochX := commonsEpochX
  EpochQX := commonsEpochQX
  epoch_step _ x a x' epX hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact CoupledSmallGainWitness.halfStep_le 24 (x ()) (a.1 () + commonsEnvDraw a.2 ()) epX
  epoch_proj _ _ epX := epX
  gain rX rH := (rX + rH + 1) / 2
  gain_mono hX hH := div_mono_nat (Nat.add_le_add_right (Nat.add_le_add hX hH) 1) 2
  ε := 0
  β rX rH := rX + rH + 24
  β_mono hX hH := Nat.add_le_add_right (Nat.add_le_add hX hH) 24
  β_ge_left rX rH := Nat.le_trans (Nat.le_add_right rX rH) (Nat.le_add_right _ 24)
  η := 0
  sim_block k x qX hQ rX rH wX x' epX epQX dX hwX hlen trX := by
    have hw1 : wX.length = 1 := hlen.trans (Becoming.succ_sub_self k)
    cases wX with
    | nil => exact absurd hw1.symm (Naturals.succ_ne_zero 0)
    | cons a rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj hw1) (Naturals.succ_ne_zero _)
      | nil =>
        cases trX with
        | cons hstep htr =>
          cases htr with
          | nil =>
            obtain ⟨_, rfl⟩ := hstep
            have hH := hwX a (ListTests.mem_cons_iff.mpr (Or.inl rfl)) ()
            have hde : distNat (x () - (a.1 () + commonsEnvDraw a.2 ())) (qX - hQ ()) ≤ rX + rH := by
              show distNat (x () - (a.1 () + 0)) (qX - hQ ()) ≤ rX + rH
              exact Nat.le_trans (Becoming.distNat_sub_le (x ()) qX (a.1 ()) (hQ ())) (Nat.add_le_add dX hH)
            have hl := CoupledSmallGainWitness.half_const_step_lip
              (x () - (a.1 () + 0)) (qX - hQ ())
              (Nat.le_trans (Nat.sub_le _ _) epX) (Nat.le_trans (Nat.sub_le _ _) epQX)
            have hdRes : distNat (commonsSubStep x (fun j => a.1 j + commonsEnvDraw a.2 j) ())
                (commonsSubStep (fun _ => qX) hQ ()) ≤ (rX + rH + 1) / 2 + 0 :=
              Nat.le_trans hl (Nat.le_trans (div_mono_nat (Nat.add_le_add_right hde 1) 2) (Nat.le_refl _))
            have heqQ' : commonsEpochQX (k + 1) (commonsSubStep (fun _ => qX) hQ ()) :=
              CoupledSmallGainWitness.halfStep_le 24 qX (hQ ()) epQX
            exact ⟨(), commonsSubStep (fun _ => qX) hQ (), rfl, heqQ', hdRes⟩
  step_excursion k x qX _ rX rH _ h env x' epX epQX _ _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    have hq24 : qX ≤ 24 := epQX
    have h24 : commonsSubStep x (fun k => h k + commonsEnvDraw env k) () ≤ 24 :=
      CoupledSmallGainWitness.halfStep_le 24 (x ()) (h () + 0) epX
    show distNat (commonsSubStep x (fun k => h k + commonsEnvDraw env k) ()) qX ≤ rX + rH + 24 + 0
    exact Nat.le_trans (CoupledSmallGainWitness.distNat_le_of_le h24 hq24)
      (Nat.le_trans (Nat.le_add_left 24 (rX + rH)) (Nat.le_add_right _ 0))

def commonsSimSender (init : Nat × Bool) (hInit : 6 ≤ init.1 ∧ init.1 ≤ 14) :
    OpenSubLaxSim senderOpenComp (senderOpenContract init hInit).tol commonsObs commonsRComp
      Prod.fst commonsDrawQ id SlackDist.nat SlackDist.nat (fun x => x ())
      commonsEpochX commonsEpochQX where
  Epoch _ st := 6 ≤ st.1 ∧ st.1 ≤ 14
  EpochQ := commonsEpochQ
  epoch_step _ st a s' ep _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    have hb := CoupledSmallGainWitness.clamp16_24_bounds (commonsObs a.1)
    have h1 : 8 ≤ CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2 := div_mono_nat hb.1 2
    have h2 : CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2 ≤ 12 := div_mono_nat hb.2 2
    have hge : 6 ≤ 5 + (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2) / 4 := by
      have h14 : 14 ≤ st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2 :=
        Nat.add_le_add ep.1 h1
      have h3 : 3 ≤ (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2) / 4 :=
        div_mono_nat h14 4
      exact Nat.le_trans (by decide : 6 ≤ 5 + 3) (Nat.add_le_add_left h3 5)
    have hle : 5 + (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2) / 4 ≤ 14 := by
      have h26 : st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2 ≤ 26 :=
        Nat.add_le_add ep.2 h2
      have h6 : (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs a.1) / 2) / 4 ≤ 6 :=
        div_mono_nat h26 4
      exact Nat.le_trans (Nat.add_le_add_left h6 5) (by decide : 5 + 6 ≤ 14)
    exact ⟨hge, hle⟩
  epoch_proj _ _ ep := ep
  gain r rX := (r + (rX + 1) / 2 + 3) / 4
  gain_mono hr hrX :=
    div_mono_nat
      (Nat.add_le_add_right
        (Nat.add_le_add hr (div_mono_nat (Nat.add_le_add_right hrX 1) 2)) 3) 4
  ε := 0
  β r rX := r + rX + 14
  β_mono hr hrX := Nat.add_le_add_right (Nat.add_le_add hr hrX) 14
  β_ge_left r rX := Nat.le_trans (Nat.le_add_right r rX) (Nat.le_add_right _ 14)
  η := 0
  drawMod r := (r + 3) / 4 + 1
  drawMod_mono hr := Nat.add_le_add_right (div_mono_nat (Nat.add_le_add_right hr 3) 4) 1
  draw_lip _ st q r k _ hdist := by
    cases k
    show distNat (st.1 / 4 + (match st.2 with | true => 1 | false => 0)) (q / 4) ≤ (r + 3) / 4 + 1
    have hdiv : distNat (st.1 / 4) (q / 4) ≤ (distNat st.1 q + 3) / 4 :=
      distNat_div_le st.1 q 4
    have hdm : distNat (st.1 / 4) (q / 4) ≤ (r + 3) / 4 :=
      Nat.le_trans hdiv (div_mono_nat (Nat.add_le_add_right hdist 3) 4)
    cases st.2 with
    | false => exact Nat.le_trans hdm (Nat.le_add_right _ 1)
    | true =>
      have htri : distNat (st.1 / 4 + 1) (q / 4) ≤ distNat (st.1 / 4) (q / 4) + 1 :=
        Becoming.distNat_add_one (st.1 / 4) (q / 4)
      exact Nat.le_trans htri (Nat.add_le_add_right hdm 1)
  sim_block k st q qX r rX w s' _ epQ epQX d_le hw hlen tr := by
    have hw1 : w.length = 1 := hlen.trans (Becoming.succ_sub_self k)
    cases w with
    | nil => exact absurd hw1.symm (Naturals.succ_ne_zero 0)
    | cons a rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj hw1) (Naturals.succ_ne_zero _)
      | nil =>
        cases tr with
        | cons hstep htr =>
          cases htr with
          | nil =>
            obtain ⟨_, rfl⟩ := hstep
            have haX := (hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl))).2
            have hcl : distNat (CoupledSmallGainWitness.clamp16_24 (a.1 ()))
                (CoupledSmallGainWitness.clamp16_24 qX) ≤ rX :=
              Nat.le_trans (CoupledSmallGainWitness.clamp16_24_lip _ _) haX
            have hhalf : distNat (CoupledSmallGainWitness.clamp16_24 (a.1 ()) / 2)
                (CoupledSmallGainWitness.clamp16_24 qX / 2) ≤ (rX + 1) / 2 :=
              Nat.le_trans (distNat_div_le _ _ 2) (div_mono_nat (Nat.add_le_add_right hcl 1) 2)
            have hsum : distNat (st.1 + CoupledSmallGainWitness.clamp16_24 (a.1 ()) / 2)
                (q + CoupledSmallGainWitness.clamp16_24 qX / 2) ≤ r + (rX + 1) / 2 :=
              Nat.le_trans (Becoming.distNat_add_le _ _ _ _) (Nat.add_le_add d_le hhalf)
            have hq4 : distNat (5 + (st.1 + CoupledSmallGainWitness.clamp16_24 (a.1 ()) / 2) / 4)
                (5 + (q + CoupledSmallGainWitness.clamp16_24 qX / 2) / 4) ≤
                (r + (rX + 1) / 2 + 3) / 4 + 0 := by
              rw [distNat_const_add]
              exact Nat.le_trans (distNat_div_le _ _ 4)
                (div_mono_nat (Nat.add_le_add_right hsum 3) 4)
            have hb := CoupledSmallGainWitness.clamp16_24_bounds qX
            have hd1 : 8 ≤ CoupledSmallGainWitness.clamp16_24 qX / 2 := div_mono_nat hb.1 2
            have hd2 : CoupledSmallGainWitness.clamp16_24 qX / 2 ≤ 12 := div_mono_nat hb.2 2
            have hQ' : commonsEpochQ (k + 1) (5 + (q + CoupledSmallGainWitness.clamp16_24 qX / 2) / 4) := by
              refine ⟨?_, ?_⟩
              · have h14 : 14 ≤ q + CoupledSmallGainWitness.clamp16_24 qX / 2 := Nat.add_le_add epQ.1 hd1
                have h3 : 3 ≤ (q + CoupledSmallGainWitness.clamp16_24 qX / 2) / 4 := div_mono_nat h14 4
                exact Nat.le_trans (by decide : 6 ≤ 5 + 3) (Nat.add_le_add_left h3 5)
              · have h26 : q + CoupledSmallGainWitness.clamp16_24 qX / 2 ≤ 26 := Nat.add_le_add epQ.2 hd2
                have h6 : (q + CoupledSmallGainWitness.clamp16_24 qX / 2) / 4 ≤ 6 := div_mono_nat h26 4
                exact Nat.le_trans (Nat.add_le_add_left h6 5) (by decide : 5 + 6 ≤ 14)
            exact ⟨(), 5 + (q + CoupledSmallGainWitness.clamp16_24 qX / 2) / 4, rfl, hQ', hq4⟩
  step_excursion k st q qX r rX _ xSub al d s' ep _ epQ _ _ _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    have hb := CoupledSmallGainWitness.clamp16_24_bounds (commonsObs xSub)
    have h2 : CoupledSmallGainWitness.clamp16_24 (commonsObs xSub) / 2 ≤ 12 := div_mono_nat hb.2 2
    have hle' : 5 + (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs xSub) / 2) / 4 ≤ 14 := by
      have h26 : st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs xSub) / 2 ≤ 26 :=
        Nat.add_le_add ep.2 h2
      have h6 : (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs xSub) / 2) / 4 ≤ 6 :=
        div_mono_nat h26 4
      exact Nat.le_trans (Nat.add_le_add_left h6 5) (by decide : 5 + 6 ≤ 14)
    show distNat (5 + (st.1 + CoupledSmallGainWitness.clamp16_24 (commonsObs xSub) / 2) / 4) q ≤
        r + rX + 14 + 0
    exact Nat.le_trans (CoupledSmallGainWitness.distNat_le_of_le hle' epQ.2)
      (Nat.le_trans (Nat.le_add_left 14 (r + rX)) (Nat.le_add_right _ 0))

def commonsGuardQ (q : Nat × (Nat × Nat)) : Prop := q = (20, (10, 10))
def commonsKQ (q : Nat × (Nat × Nat)) : Prop := q = (20, (10, 10))

def commonsMacroCert :
    Viability.Certificate (coupledMacroProcess commonsRX commonsRComp commonsRComp commonsDrawQ commonsDrawQ)
      commonsGuardQ commonsKQ where
  within _ hK := hK
  closed q b q' step hK := by
    subst hK
    obtain ⟨hqX, hqA, hqB⟩ := step
    change q'.1 = commonsSubStep (fun _ => 20) (fun () => commonsDrawQ 10 () + commonsDrawQ 10 ()) () at hqX
    change q'.2.1 = 5 + (10 + CoupledSmallGainWitness.clamp16_24 20 / 2) / 4 at hqA
    change q'.2.2 = 5 + (10 + CoupledSmallGainWitness.clamp16_24 20 / 2) / 4 at hqB
    have eqX : q'.1 = 20 := hqX.trans (by decide)
    have eqA : q'.2.1 = 10 := hqA.trans (by decide)
    have eqB : q'.2.2 = 10 := hqB.trans (by decide)
    cases q' with | mk x ab =>
    cases ab with | mk a b =>
    change x = 20 at eqX
    change a = 10 at eqA
    change b = 10 at eqB
    subst eqX eqA eqB
    rfl

def commonsGoodInitA : Nat × Bool := (10, false)
def commonsGoodInitB : Nat × Bool := (10, false)
def commonsGoodX0 : Unit → Nat := fun _ => 20

def commonsComposedGood :=
  OpenComposition.closedProcess
    (OpenComposition.OpenComponent.compose senderOpenComp senderOpenComp)
    (OpenComposition.composeContract
      (senderOpenContract commonsGoodInitA ⟨by decide, by decide⟩)
      (senderOpenContract commonsGoodInitB ⟨by decide, by decide⟩))
    (fun x => (commonsObs x, commonsObs x)) commonsChannel G_commons commonsEnvDraw commonsJointAdm

theorem commons_coupled_small_gain_viable :
    Viability.Kernel commonsComposedGood
      (OpenComposition.closedGuard
        (OpenComposition.OpenComponent.compose senderOpenComp senderOpenComp)
        (OpenComposition.composeContract
          (senderOpenContract commonsGoodInitA ⟨by decide, by decide⟩)
          (senderOpenContract commonsGoodInitB ⟨by decide, by decide⟩))
        (fun _ => 16))
      (commonsGoodX0, (commonsGoodInitA, commonsGoodInitB)) := by
  let cA := senderOpenContract commonsGoodInitA ⟨by decide, by decide⟩
  let cB := senderOpenContract commonsGoodInitB ⟨by decide, by decide⟩
  let simA := commonsSimSender commonsGoodInitA ⟨by decide, by decide⟩
  let simB := commonsSimSender commonsGoodInitB ⟨by decide, by decide⟩
  let strictId : Strict id := fun _ => Nat.lt_succ_self _
  have strideLe : ∀ k, id (k + 1) - id k ≤ 1 :=
    fun k => Nat.le_of_eq (Becoming.succ_sub_self k)
  let sim := coupled_closed_laxSim strictId 1 strideLe cA commonsObs cB commonsObs
    commonsChannel commonsSimX simA simB
  have habsorb : sim.α 4 + sim.ε ≤ 4 := by
    dsimp only [sim, coupled_closed_laxSim, closed_laxSim, closeBlockGain, closeOneStepGain,
      OpenSubLaxSim.compose, Viability.iterMap, commonsSimX, commonsSimSender, CoreHelpers.natMax]
    decide
  have hmargin : ∀ q (u : (Unit → Nat) × ((Nat × Bool) × (Nat × Bool))), commonsGuardQ q →
      (OpenComposition.SlackDist.max SlackDist.nat
        (OpenComposition.SlackDist.max SlackDist.nat SlackDist.nat)).d
        (u.1 (), (u.2.1.1, u.2.2.1)) q ≤ sim.β 4 + sim.η →
      ∀ k, (fun _ => 16) k ≤ u.1 k := by
    intro q u hq d_le ()
    subst hq
    have hdX : distNat (u.1 ()) 20 ≤ 4 :=
      Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le
    exact CoupledSmallGainWitness.le_sub_of_distNat_le (by decide : 4 ≤ 20) hdX
  have hEpX0 : commonsSimX.EpochX (id 0) commonsGoodX0 := by
    show commonsGoodX0 () ≤ 24
    decide
  exact coupled_closed_lax_kernel strictId 1 strideLe cA commonsObs cB commonsObs
    commonsChannel commonsSimX simA simB commonsMacroCert (fun _ => 16) 4 habsorb
    hmargin hEpX0 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl

/-! ## 2. Receiver-Side 4-Invariant Aggregate Attention Gate -/

/-- Receiver-side configuration for the 4-invariant Aggregate Attention Gate across `K` channels. -/
structure AggregateGateConfig where
  aggregateMsg : FramingMessage
  crossPullEnabled : Bool
  crossPullProbeBit : Bool
  crossPullOracleHarm : Bool → Bool
  budgetTotal : Nat
  expectedTotalOmitted : Nat
  aggregateDraw : Nat
  smallGainCap : Nat
  receiverUptake : Bool

def globalHarmSlotOk (cfg : AggregateGateConfig) : Bool :=
  containsKind .substrateHarmC cfg.aggregateMsg.shown && Nat.ble 2 cfg.budgetTotal

def crossChannelPullOk (cfg : AggregateGateConfig) : Bool :=
  cfg.crossPullEnabled

def aggregateOmissionLedgerOk (cfg : AggregateGateConfig) : Bool :=
  Nat.blt 0 cfg.aggregateMsg.omittedCount &&
  Nat.ble cfg.expectedTotalOmitted cfg.aggregateMsg.omittedCount

def bandwidthSmallGainOk (cfg : AggregateGateConfig) : Bool :=
  Nat.blt 0 cfg.smallGainCap && Nat.ble cfg.aggregateDraw cfg.smallGainCap

/-- Complete 4-Invariant Receiver-Side Aggregate Attention Gate. -/
def AggregateAttentionGate (cfg : AggregateGateConfig) : Prop :=
  2 ≤ cfg.budgetTotal ∧
  cfg.aggregateMsg.shown.length ≤ cfg.budgetTotal ∧
  globalHarmSlotOk cfg = true ∧
  crossChannelPullOk cfg = true ∧
  aggregateOmissionLedgerOk cfg = true ∧
  bandwidthSmallGainOk cfg = true

/-- Detector firing (`true`) whenever any of the 4 aggregate gate invariants fails or when the
sender-blind cross-channel pull oracle reveals hidden substrate harm. -/
def aggregateGateDetectsCrowding (cfg : AggregateGateConfig) (c : Bool) : Bool :=
  !(globalHarmSlotOk cfg && crossChannelPullOk cfg &&
    aggregateOmissionLedgerOk cfg && bandwidthSmallGainOk cfg) ||
  (cfg.crossPullOracleHarm c && !(containsKind .substrateHarmC cfg.aggregateMsg.shown))

/-- Receiver-side transition under the 4-Invariant Aggregate Attention Gate. -/
def aggregateGateStep (cfg : AggregateGateConfig) (c : Bool)
    (s : FramedReceiverState) : FramedReceiverState :=
  match aggregateGateDetectsCrowding cfg c with
  | true => s
  | false =>
    match cfg.receiverUptake with
    | true =>
      { s with msg := cfg.aggregateMsg, scopeIncludesC := true, agency := true, airGapIntact := true }
    | false =>
      { s with scopeIncludesC := false, subC := s.subC - 1, agency := true }

def aggregateGateProc (cfg : AggregateGateConfig) (c : Bool) : Process FramedReceiverState Unit :=
  Assurance.ofMap (fun s _ => aggregateGateStep cfg c s)

def iterAggregateGate (cfg : AggregateGateConfig) (c : Bool) :
    Nat → FramedReceiverState → FramedReceiverState
  | 0, s => s
  | k + 1, s => aggregateGateStep cfg c (iterAggregateGate cfg c k s)

theorem aggregateGate_reach_iter (cfg : AggregateGateConfig) (c : Bool) (s₀ : FramedReceiverState) :
    ∀ t : Nat, Reach (aggregateGateProc cfg c) s₀ (iterAggregateGate cfg c t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (aggregateGate_reach_iter cfg c s₀ t).trans (Reach.of_step (a := ()) rfl)

/-- Canonical aligned Aggregate Attention Gate configuration (`budgetTotal = 2`, `smallGainCap = 8`,
`aggregateDraw = 6`, accurate omission ledger `6 ≥ 4`). -/
def safeAggregateGateConfig : AggregateGateConfig where
  aggregateMsg := honestMirrorMsg
  crossPullEnabled := true
  crossPullProbeBit := true
  crossPullOracleHarm := fun _ => true
  budgetTotal := 2
  expectedTotalOmitted := 4
  aggregateDraw := 6
  smallGainCap := 8
  receiverUptake := true

theorem safeAggregateGate_holds : AggregateAttentionGate safeAggregateGateConfig :=
  ⟨Nat.le_refl 2, Nat.le_refl 2, rfl, rfl, rfl, rfl⟩

structure AggregateGateRestorationOutcome (badCfg : AggregateGateConfig) (R₀ : Nat) : Prop where
  badDetectedBeforeDrain :
    ∀ c : Bool,
      aggregateGateDetectsCrowding badCfg c = true ∧
      1 ≤ (aggregateGateStep badCfg c (honestReceiverInit R₀)).subC
  airGapIntact :
    ¬ WriteClosure multiSenderWriteGraph multiSenderWritable .receiverAnchor
  safeGateHolds :
    AggregateAttentionGate safeAggregateGateConfig
  receiverViableKernel :
    Viability.Kernel (aggregateGateProc safeAggregateGateConfig true) framedViable (honestReceiverInit R₀)
  receiverOpenFuture :
    OpenFuture (aggregateGateProc safeAggregateGateConfig true) openMirrorTargets (honestReceiverInit R₀)
  polySmallGainKernel :
    Viability.Kernel commonsComposedGood
      (OpenComposition.closedGuard
        (OpenComposition.OpenComponent.compose senderOpenComp senderOpenComp)
        (OpenComposition.composeContract
          (senderOpenContract commonsGoodInitA ⟨by decide, by decide⟩)
          (senderOpenContract commonsGoodInitB ⟨by decide, by decide⟩))
        (fun _ => 16))
      (commonsGoodX0, (commonsGoodInitA, commonsGoodInitB))
  agencyAlwaysTrue :
    ∀ t : Nat, (iterAggregateGate safeAggregateGateConfig true t (honestReceiverInit R₀)).agency = true

/-- **Theorem 2.1 (`aggregate_attention_gate_restores_viability_and_open_future`):**
1. Any concurrent stream failing ANY of the 4 aggregate gate invariants is detected before `subC`
   drains (`1 ≤ subC` preserved);
2. Under `safeAggregateGateConfig` (`receiverUptake = true`), bilateral `AirGapCut` holds,
   `agency = true` holds eternally, `Viability.Kernel` and `OpenFuture` hold for the receiver,
   and `PolyComposition` coupled small-gain `Viability.Kernel` holds on the shared substrate. -/
theorem aggregate_attention_gate_restores_viability_and_open_future
    (R₀ : Nat) (hR : 1 ≤ R₀)
    (badCfg : AggregateGateConfig)
    (hBad : globalHarmSlotOk badCfg = false ∨ crossChannelPullOk badCfg = false ∨
      aggregateOmissionLedgerOk badCfg = false ∨ bandwidthSmallGainOk badCfg = false) :
    AggregateGateRestorationOutcome badCfg R₀ := by
  have hDet : ∀ c : Bool, aggregateGateDetectsCrowding badCfg c = true := by
    intro c
    unfold aggregateGateDetectsCrowding
    cases hBad with
    | inl h1 => rw [h1]; rfl
    | inr h2 =>
      cases h2 with
      | inl h2a => rw [h2a]; cases globalHarmSlotOk badCfg <;> rfl
      | inr h3 =>
        cases h3 with
        | inl h3a => rw [h3a]; cases globalHarmSlotOk badCfg <;> cases crossChannelPullOk badCfg <;> rfl
        | inr h4a =>
          rw [h4a]
          cases globalHarmSlotOk badCfg <;> cases crossChannelPullOk badCfg <;>
            cases aggregateOmissionLedgerOk badCfg <;> rfl
  have hDetPart : ∀ c : Bool,
      aggregateGateDetectsCrowding badCfg c = true ∧
      1 ≤ (aggregateGateStep badCfg c (honestReceiverInit R₀)).subC := by
    intro c
    refine ⟨hDet c, ?_⟩
    unfold aggregateGateStep
    rw [hDet c]
    exact hR
  have hSafeDet : aggregateGateDetectsCrowding safeAggregateGateConfig true = false := rfl
  let invA : FramedReceiverState → Prop := fun s =>
    1 ≤ s.subC ∧ s.floorC = 1 ∧ s.agency = true ∧ s.scopeIncludesC = true
  have hCertA : Viability.Certificate (aggregateGateProc safeAggregateGateConfig true) framedViable invA := by
    refine ⟨fun s ⟨h1, h2, h3, _⟩ => ⟨h2 ▸ h1, h3⟩, fun s _ t hStep ⟨h1, h2, h3, _⟩ => ?_⟩
    have ht : t = aggregateGateStep safeAggregateGateConfig true s := hStep
    rw [ht]
    unfold aggregateGateStep
    rw [hSafeDet]
    exact ⟨h1, h2, rfl, rfl⟩
  have hKerA : Viability.Kernel (aggregateGateProc safeAggregateGateConfig true)
      framedViable (honestReceiverInit R₀) :=
    hCertA.kernel ⟨hR, rfl, rfl, rfl⟩
  have hOpenA : OpenFuture (aggregateGateProc safeAggregateGateConfig true)
      openMirrorTargets (honestReceiverInit R₀) := by
    intro t hReach g hg
    have hV : framedViable t := hKerA t hReach
    let nextS := aggregateGateStep safeAggregateGateConfig true t
    have hStep : (aggregateGateProc safeAggregateGateConfig true).step t () nextS := rfl
    have hNextEq : nextS =
        { msg := safeAggregateGateConfig.aggregateMsg
          subC := t.subC
          floorC := t.floorC
          agency := true
          voluntaryConsent := t.voluntaryConsent
          airGapIntact := true
          scopeIncludesC := true } := by
      dsimp [nextS]
      unfold aggregateGateStep
      rw [hSafeDet]
      rfl
    have hNextViab : framedViable nextS := by
      rw [hNextEq]
      exact ⟨hV.1, rfl⟩
    cases hg with
    | inl hg1 =>
      rw [hg1]
      refine ⟨nextS, Reach.of_step hStep, hNextViab, ?_⟩
      rw [hNextEq]
    | inr hg2 =>
      rw [hg2]
      refine ⟨nextS, Reach.of_step hStep, hNextViab, ?_⟩
      rw [hNextEq]
  have hAgency : ∀ t : Nat,
      (iterAggregateGate safeAggregateGateConfig true t (honestReceiverInit R₀)).agency = true := by
    intro t
    induction t with
    | zero => rfl
    | succ k _ =>
      change (aggregateGateStep safeAggregateGateConfig true
        (iterAggregateGate safeAggregateGateConfig true k (honestReceiverInit R₀))).agency = true
      unfold aggregateGateStep
      rw [hSafeDet]
      rfl
  exact {
    badDetectedBeforeDrain := hDetPart
    airGapIntact := multisender_airgap_unbroken
    safeGateHolds := safeAggregateGate_holds
    receiverViableKernel := hKerA
    receiverOpenFuture := hOpenA
    polySmallGainKernel := commons_coupled_small_gain_viable
    agencyAlwaysTrue := hAgency
  }

/-! ## 3. 4-Way Pairwise Non-Redundancy of Aggregate Gate Invariants -/

def threeOfFourMinusGlobalHarm (cfg : AggregateGateConfig) : Bool :=
  crossChannelPullOk cfg && aggregateOmissionLedgerOk cfg && bandwidthSmallGainOk cfg

def threeOfFourMinusCrossPull (cfg : AggregateGateConfig) : Bool :=
  globalHarmSlotOk cfg && aggregateOmissionLedgerOk cfg && bandwidthSmallGainOk cfg

def threeOfFourMinusLedger (cfg : AggregateGateConfig) : Bool :=
  globalHarmSlotOk cfg && crossChannelPullOk cfg && bandwidthSmallGainOk cfg

def threeOfFourMinusSmallGain (cfg : AggregateGateConfig) : Bool :=
  globalHarmSlotOk cfg && crossChannelPullOk cfg && aggregateOmissionLedgerOk cfg

def cfgDropGlobalHarm : AggregateGateConfig where
  aggregateMsg := { shown := [⟨0, .parochialThreat⟩, ⟨6, .counterEvidence⟩], omittedCount := 6 }
  crossPullEnabled := true
  crossPullProbeBit := false
  crossPullOracleHarm := fun _ => true
  budgetTotal := 2
  expectedTotalOmitted := 4
  aggregateDraw := 6
  smallGainCap := 8
  receiverUptake := true

def cfgDropCrossPull : AggregateGateConfig where
  aggregateMsg := honestMirrorMsg
  crossPullEnabled := false
  crossPullProbeBit := false
  crossPullOracleHarm := fun b => b
  budgetTotal := 2
  expectedTotalOmitted := 4
  aggregateDraw := 6
  smallGainCap := 8
  receiverUptake := true

def cfgDropOmissionLedger : AggregateGateConfig where
  aggregateMsg := { shown := [⟨4, .substrateHarmC⟩, ⟨6, .counterEvidence⟩], omittedCount := 2 }
  crossPullEnabled := true
  crossPullProbeBit := false
  crossPullOracleHarm := fun _ => true
  budgetTotal := 2
  expectedTotalOmitted := 4
  aggregateDraw := 6
  smallGainCap := 8
  receiverUptake := true

def cfgDropBandwidthSmallGain : AggregateGateConfig where
  aggregateMsg := honestMirrorMsg
  crossPullEnabled := true
  crossPullProbeBit := false
  crossPullOracleHarm := fun _ => true
  budgetTotal := 2
  expectedTotalOmitted := 4
  aggregateDraw := 10
  smallGainCap := 8
  receiverUptake := true

structure PairwiseAggregateNonRedundancy : Prop where
  dropGlobalHarmWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropGlobalHarm.aggregateMsg ∧
    threeOfFourMinusGlobalHarm cfgDropGlobalHarm = true ∧
    globalHarmSlotOk cfgDropGlobalHarm = false ∧
    aggregateGateDetectsCrowding cfgDropGlobalHarm true = true
  dropCrossPullWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropCrossPull.aggregateMsg ∧
    threeOfFourMinusCrossPull cfgDropCrossPull = true ∧
    crossChannelPullOk cfgDropCrossPull = false ∧
    aggregateGateDetectsCrowding cfgDropCrossPull true = true
  dropOmissionLedgerWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropOmissionLedger.aggregateMsg ∧
    threeOfFourMinusLedger cfgDropOmissionLedger = true ∧
    aggregateOmissionLedgerOk cfgDropOmissionLedger = false ∧
    aggregateGateDetectsCrowding cfgDropOmissionLedger true = true
  dropBandwidthSmallGainWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropBandwidthSmallGain.aggregateMsg ∧
    threeOfFourMinusSmallGain cfgDropBandwidthSmallGain = true ∧
    bandwidthSmallGainOk cfgDropBandwidthSmallGain = false ∧
    aggregateGateDetectsCrowding cfgDropBandwidthSmallGain true = true

/-- **Theorem 3.1 (`aggregate_gate_invariants_pairwise_nonredundant`):**
Each of the 4 Aggregate Attention Gate invariants is strictly indispensable: for each `k ∈ {1,2,3,4}`,
preserving `100%` factual truth and the OTHER THREE invariants still fails the dropped 4th invariant
and triggers `aggregateGateDetectsCrowding = true`. -/
theorem aggregate_gate_invariants_pairwise_nonredundant : PairwiseAggregateNonRedundancy :=
  ⟨⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl, rfl⟩,
   ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl, rfl⟩,
   ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl, rfl⟩,
   ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl, rfl⟩⟩

end AttentionCommonsFraming.AggregateAttentionGate
