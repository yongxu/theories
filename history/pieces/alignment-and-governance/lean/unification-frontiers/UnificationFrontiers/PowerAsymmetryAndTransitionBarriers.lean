import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.DeadlineCore
import BipolarOpenTower.FourWallUnifiedCone

/-!
# Domain 4 — Power, Asymmetric Coercion & Hostile Transition (`UnificationFrontiers.PowerAsymmetryAndTransitionBarriers`)

AI-written (`dc4_*`, December 2026). Pure `0`-axiom, `Init`-only module depending solely on
precompiled `0`-axiom `Becoming` and `BipolarOpenTower.FourWallUnifiedCone` modules (zero `Mathlib`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, `-DwarningAsError=true`).
Kept strictly disjoint from `TransitionEscape` (no duplication of sub-threshold exit mass,
staged commitment binding, `ClosedCapture`, or `AsymmetryHorizon`).

Formalizes three adversarial transition barriers and their exact corridors:
1. **Hostile Counter-Coalition vs Defensive Deterrence (`dc4_hostile_counter_coalition_blocks_naive_ladder`,
   `dc4_defensive_deterrence_restores_transition_window`):**
   Even when a naive staged transition ladder clears benign per-step recovery (`stepOutlay ≤ recovery`),
   unbuffered hostile counter-coalition retaliation (`recovery < stepOutlay + retaliation`) drives
   reserve strictly below `floor` in finite steps and refutes `Modal.Gfp`. Pairing the ladder
   with defensive deterrence (`deterrence`) attenuates effective coercion to `retaliation - deterrence`,
   restoring `Modal.Gfp` viability, full stage reachability, and revocable open future whenever
   attenuated outlay plus defense upkeep fits headroom.
2. **Bribed `t`-of-`n` Custodians vs Rotated Disjoint Cross-Stakeholder Custodians
   (`dc4_bribed_threshold_custodians_capture_brake`, `dc4_rotated_disjoint_custodians_block_static_capture`):**
   Any static `t`-of-`n` brake (`t ≤ comm.length`) is captured whenever adversary subversion
   capacity satisfies `t * flipOutlay ≤ advCap`. By contrast, across `epochs.length` pairwise
   disjoint rotated custodian committees, constructive matching (`Becoming.length_le_of_matched`)
   proves that every capturing coalition `B` obeys `epochs.length * t ≤ B.length`, strictly lifting
   required subversion outlay to `epochs.length * t * flipOutlay` and blocking static-capacity
   capture (`advCap < epochs.length * t * flipOutlay`).
3. **Two-Sided Non-Sovereign Enforcement Knife-Edge (`dc4_non_sovereign_enforcement_corridor_iff`,
   `dc4_weak_state_predation_witness`, `dc4_unchecked_enforcer_takeover_witness`):**
   Exact biconditional characterizing the two-sided enforcement corridor
   `predationGain ≤ deterrence ≤ revocationCap` inside `FourWallEnvelope`, flanked by constructive
   `Type 0` witnesses of weak-state predation (`deterrence < predationGain`, draining below
   `floor`) and unchecked sovereign enforcer takeover (`revocationCap < deterrence`, `Modal.Closed`
   unrevocable lock-in).
4. **Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `dc4_finite_prefix_cannot_certify_power_corridor` via `Becoming.FinitePrefixFirewall`;
   - `dc4_power_corridor_not_entails_orientation` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`.

Not proved and outside this formalism (Rule 2 limitations): empirical calibration of hostile
retaliation, deterrence, custodian independence, or revocation capacities on real institutional or
strategic substrates; eternal non-capture certification from finite logs; or normative selection
of transition stances from dynamical feasibility.
-/

namespace UnificationFrontiers.PowerAsymmetryAndTransitionBarriers

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall

/-! ## Section 1: Hostile Counter-Coalition Retaliation vs Defensive Deterrence -/

/-- Transition ladder parameters exposed to hostile counter-coalition retaliation `retaliation`
and attenuated by defensive deterrence `deterrence` with defensive upkeep `defUpkeep`. -/
structure dc4_HostileLadderParams where
  floor : Nat
  r₀ : Nat
  stages : Nat
  stepOutlay : Nat
  recovery : Nat
  retaliation : Nat
  deterrence : Nat
  defUpkeep : Nat

/-- Configuration `(stage, res)` along a hostile transition ladder. -/
structure dc4_LadderState where
  stage : Nat
  res : Nat

/-- Actions along the hostile transition ladder: advance one stage or revoke to safe anchor `0`. -/
inductive dc4_LadderAct where
  | advance
  | revoke

/-- Effective unbuffered retaliation after deterrence attenuation: `retaliation - deterrence`. -/
def dc4_residualRetaliation (P : dc4_HostileLadderParams) : Nat :=
  P.retaliation - P.deterrence

/-- One-step reserve update during an attempted advance step. -/
def dc4_advanceReserve (P : dc4_HostileLadderParams) (r : Nat) : Nat :=
  (r + P.recovery) - (P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P)

/-- Step relation for the hostile-retaliation transition ladder. -/
def dc4_hostileLadderStep (P : dc4_HostileLadderParams)
    (st : dc4_LadderState) (act : dc4_LadderAct) (st' : dc4_LadderState) : Prop :=
  match act with
  | .advance =>
    match Nat.blt st.stage P.stages with
    | true => st' = ⟨st.stage + 1, dc4_advanceReserve P st.res⟩
    | false => st' = ⟨st.stage, dc4_advanceReserve P st.res⟩
  | .revoke => st' = ⟨0, st.res⟩

/-- `Generative.Process` for `dc4_hostileLadderStep`. -/
def dc4_hostileLadderProcess (P : dc4_HostileLadderParams) :
    Process dc4_LadderState dc4_LadderAct :=
  ⟨dc4_hostileLadderStep P⟩

/-- Initial anchor state `⟨0, P.r₀⟩`. -/
def dc4_ladderInit (P : dc4_HostileLadderParams) : dc4_LadderState :=
  ⟨0, P.r₀⟩

/-- Deterministic reserve orbit under repeated `.advance` attempts from `P.r₀`. -/
def dc4_advanceOrbit (P : dc4_HostileLadderParams) : Nat → Nat
  | 0 => P.r₀
  | t + 1 => dc4_advanceReserve P (dc4_advanceOrbit P t)

theorem dc4_nat_blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

theorem dc4_advanceReserve_eq_sub (P : dc4_HostileLadderParams)
    (hDrain : P.recovery ≤ P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) (r : Nat) :
    dc4_advanceReserve P r = r - ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery) := by
  unfold dc4_advanceReserve
  have hDecomp : P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P =
      P.recovery + ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery) :=
    (Naturals.add_sub_of_le hDrain).symm
  calc (r + P.recovery) - (P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P)
    _ = (r + P.recovery) - (P.recovery + ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery)) :=
        congrArg ((r + P.recovery) - ·) hDecomp
    _ = ((r + P.recovery) - P.recovery) - ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery) :=
        (Naturals.sub_sub (r + P.recovery) P.recovery _).symm
    _ = r - ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery) :=
        congrArg (· - _) (Naturals.add_sub_cancel r P.recovery)

theorem dc4_advanceOrbit_eq (P : dc4_HostileLadderParams)
    (hDrain : P.recovery ≤ P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) :
    ∀ t : Nat, dc4_advanceOrbit P t =
      P.r₀ - t * ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery)
  | 0 => by
    change P.r₀ = P.r₀ - 0 * _
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    have ih := dc4_advanceOrbit_eq P hDrain t
    change dc4_advanceReserve P (dc4_advanceOrbit P t) =
      P.r₀ - (t + 1) * ((P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery)
    rw [dc4_advanceReserve_eq_sub P hDrain, ih, Naturals.sub_sub, Nat.succ_mul]

theorem dc4_advanceOrbit_trace (P : dc4_HostileLadderParams) :
    ∀ t : Nat, ∃ stg as,
      Trace (dc4_hostileLadderProcess P) (dc4_ladderInit P) as ⟨stg, dc4_advanceOrbit P t⟩
  | 0 => ⟨0, [], .nil (dc4_ladderInit P)⟩
  | t + 1 => by
    match dc4_advanceOrbit_trace P t with
    | ⟨stg, as, hTr⟩ =>
      cases hBlt : Nat.blt stg P.stages with
      | true =>
        refine ⟨stg + 1, as ++ [.advance], trace_append_iff.mpr ⟨⟨stg, dc4_advanceOrbit P t⟩, hTr, .cons ?_ (.nil _)⟩⟩
        dsimp only [dc4_hostileLadderProcess, dc4_hostileLadderStep]
        rw [hBlt]
        rfl
      | false =>
        refine ⟨stg, as ++ [.advance], trace_append_iff.mpr ⟨⟨stg, dc4_advanceOrbit P t⟩, hTr, .cons ?_ (.nil _)⟩⟩
        dsimp only [dc4_hostileLadderProcess, dc4_hostileLadderStep]
        rw [hBlt]
        rfl

theorem dc4_lt_succ_div_mul {a d : Nat} (hd : 0 < d) : a < (a / d + 1) * d := by
  have hDecomp := CoreHelpers.div_mod_decomp hd a
  rw [Nat.succ_mul]
  have hLt : (a / d) * d + a % d < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
  exact Eq.subst (motive := fun n => n < (a / d) * d + d) hDecomp.1.symm hLt

/-- **Hostile Counter-Coalition Blocks Naive Ladder (`dc4_hostile_counter_coalition_blocks_naive_ladder`, `0` axioms):**
Even if a naive ladder clears benign per-step recovery (`P.stepOutlay ≤ P.recovery` with
`P.floor ≤ P.r₀`), unbuffered hostile retaliation (`P.recovery < P.stepOutlay + P.defUpkeep + (P.retaliation - P.deterrence)`)
drains reserve strictly below `P.floor` in at most `tStar := (P.r₀ - P.floor) / netDrain + 1`
advance steps and refutes eternal `Modal.Gfp` viability. -/
theorem dc4_hostile_counter_coalition_blocks_naive_ladder
    (P : dc4_HostileLadderParams)
    (hFloor : 0 < P.floor)
    (hBenign : P.stepOutlay ≤ P.recovery)
    (hHostileOver : P.recovery < P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) :
    let netDrain := (P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) - P.recovery
    let tStar := (P.r₀ - P.floor) / netDrain + 1
    P.stepOutlay ≤ P.recovery ∧
    dc4_advanceOrbit P tStar < P.floor ∧
    ¬ Gfp (guardBoxOp (procStepRel (dc4_hostileLadderProcess P))
      (fun st => P.floor ≤ st.res)) (dc4_ladderInit P) := by
  intro netDrain tStar
  have hDrainLe : P.recovery ≤ P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P :=
    Nat.le_of_lt hHostileOver
  have hNetPos : 0 < netDrain :=
    Nat.lt_of_add_lt_add_left
      (Eq.subst (motive := fun r => P.recovery + 0 < r) (Naturals.add_sub_of_le hDrainLe).symm hHostileOver)
  have hProdGt : P.r₀ - P.floor < tStar * netDrain := dc4_lt_succ_div_mul hNetPos
  have hOrb : dc4_advanceOrbit P tStar = P.r₀ - tStar * netDrain :=
    dc4_advanceOrbit_eq P hDrainLe tStar
  have hBreach : dc4_advanceOrbit P tStar < P.floor := by
    rw [hOrb]
    cases Nat.le_total P.r₀ (tStar * netDrain) with
    | inl hZero =>
      rw [Becoming.sub_eq_zero_of_le hZero]
      exact hFloor
    | inr hGe =>
      have hSumLt : P.r₀ < tStar * netDrain + P.floor := by
        cases Nat.le_total P.floor P.r₀ with
        | inl hFl =>
          have hAdd := Nat.add_lt_add_right hProdGt P.floor
          exact Eq.subst (motive := fun n => n < tStar * netDrain + P.floor)
            (Naturals.sub_add_cancel hFl) hAdd
        | inr hFl =>
          have hPos : 0 < tStar * netDrain :=
            Nat.lt_of_le_of_lt (Nat.zero_le (P.r₀ - P.floor)) hProdGt
          have h2 : P.floor < tStar * netDrain + P.floor :=
            Eq.subst (motive := fun n => n < tStar * netDrain + P.floor) (Nat.zero_add P.floor)
              (Nat.add_lt_add_right hPos P.floor)
          exact Nat.lt_of_le_of_lt hFl h2
      have hAddLt : (P.r₀ - tStar * netDrain) + tStar * netDrain < P.floor + tStar * netDrain := by
        rw [Naturals.sub_add_cancel hGe, Nat.add_comm P.floor (tStar * netDrain)]
        exact hSumLt
      exact Nat.lt_of_add_lt_add_right hAddLt
  refine ⟨hBenign, hBreach, fun hGfp => ?_⟩
  match dc4_advanceOrbit_trace P tStar with
  | ⟨stg, as, hTr⟩ =>
    have hSafe : P.floor ≤ (⟨stg, dc4_advanceOrbit P tStar⟩ : dc4_LadderState).res :=
      (gfp_step_viability (dc4_hostileLadderProcess P) (fun st => P.floor ≤ st.res)
        (dc4_ladderInit P)).mp hGfp ⟨stg, dc4_advanceOrbit P tStar⟩ ⟨as, hTr⟩
    exact Nat.not_lt_of_ge hSafe hBreach

theorem dc4_hostileLadder_reach_stage (P : dc4_HostileLadderParams) (r : Nat) :
    ∀ k : Nat, k ≤ P.stages →
      ∃ rFin : Nat, Reach (dc4_hostileLadderProcess P) ⟨0, r⟩ ⟨k, rFin⟩
  | 0, _ => ⟨r, Reach.refl (dc4_hostileLadderProcess P) ⟨0, r⟩⟩
  | k + 1, hk =>
    match dc4_hostileLadder_reach_stage P r k (Nat.le_trans (Nat.le_succ k) hk) with
    | ⟨rk, hReachK⟩ =>
      have hStep : (dc4_hostileLadderProcess P).step ⟨k, rk⟩ .advance ⟨k + 1, dc4_advanceReserve P rk⟩ := by
        dsimp only [dc4_hostileLadderProcess, dc4_hostileLadderStep]
        rw [dc4_nat_blt_true hk]
      ⟨dc4_advanceReserve P rk, hReachK.trans (Reach.of_step hStep)⟩

/-- Revocable open-future predicate on `dc4_LadderState`: from every reachable rung, both safe
anchor `stage = 0` and completed stage `stage = P.stages` remain reachable. -/
def dc4_LadderOpenFuture (P : dc4_HostileLadderParams) : Prop :=
  ∀ st : dc4_LadderState,
    Reach (dc4_hostileLadderProcess P) (dc4_ladderInit P) st →
    (∃ st0, Reach (dc4_hostileLadderProcess P) st st0 ∧ st0.stage = 0) ∧
    (∃ stFin, Reach (dc4_hostileLadderProcess P) st stFin ∧ stFin.stage = P.stages)

/-- **Defensive Deterrence Restores Transition Window (`dc4_defensive_deterrence_restores_transition_window`, `0` axioms):**
When defensive deterrence satisfies `P.stepOutlay + P.defUpkeep + (P.retaliation - P.deterrence) ≤ P.recovery`
with `P.floor ≤ P.r₀`, the transition ladder maintains `P.floor ≤ st.res` in `Modal.Gfp`, reaches
full cooperative completion `P.stages`, and preserves revocable `dc4_LadderOpenFuture P`. -/
theorem dc4_defensive_deterrence_restores_transition_window
    (P : dc4_HostileLadderParams)
    (hInit : P.floor ≤ P.r₀)
    (hDeterred : P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P ≤ P.recovery) :
    Gfp (guardBoxOp (procStepRel (dc4_hostileLadderProcess P))
      (fun st => P.floor ≤ st.res)) (dc4_ladderInit P) ∧
    (∃ rFin : Nat, Reach (dc4_hostileLadderProcess P) (dc4_ladderInit P) ⟨P.stages, rFin⟩) ∧
    dc4_LadderOpenFuture P := by
  have hGfp : Gfp (guardBoxOp (procStepRel (dc4_hostileLadderProcess P))
      (fun st => P.floor ≤ st.res)) (dc4_ladderInit P) := by
    refine (gfp_step_viability_iff_cert (dc4_hostileLadderProcess P)
      (fun st => P.floor ≤ st.res) (dc4_ladderInit P)).mpr ?_
    refine ⟨fun st => P.floor ≤ st.res, hInit, fun _ h => h, ?_⟩
    intro st act st' hStep hRes
    have hNonDec : ∀ r, r ≤ dc4_advanceReserve P r := fun r =>
      Naturals.le_sub_of_add_le
        (Nat.add_comm (P.stepOutlay + P.defUpkeep + dc4_residualRetaliation P) r ▸
          Nat.add_le_add_left hDeterred r)
    cases act with
    | revoke =>
      rw [hStep]
      exact hRes
    | advance =>
      dsimp only [dc4_hostileLadderProcess, dc4_hostileLadderStep] at hStep
      cases hBlt : Nat.blt st.stage P.stages with
      | true =>
        rw [hBlt] at hStep
        rw [hStep]
        exact Nat.le_trans hRes (hNonDec st.res)
      | false =>
        rw [hBlt] at hStep
        rw [hStep]
        exact Nat.le_trans hRes (hNonDec st.res)
  have hReachGoal : ∃ rFin : Nat, Reach (dc4_hostileLadderProcess P) (dc4_ladderInit P) ⟨P.stages, rFin⟩ :=
    dc4_hostileLadder_reach_stage P P.r₀ P.stages (Nat.le_refl P.stages)
  have hOpen : dc4_LadderOpenFuture P := by
    intro st _
    have hRev : Reach (dc4_hostileLadderProcess P) st ⟨0, st.res⟩ :=
      Reach.of_step (a := .revoke) rfl
    refine ⟨⟨⟨0, st.res⟩, hRev, rfl⟩, ?_⟩
    match dc4_hostileLadder_reach_stage P st.res P.stages (Nat.le_refl P.stages) with
    | ⟨rFin, hUp⟩ => exact ⟨⟨P.stages, rFin⟩, hRev.trans hUp, rfl⟩
  exact ⟨hGfp, hReachGoal, hOpen⟩

/-- Concrete `Type 0` separation witness: unbuffered hostile retaliation (`deterrence = 0`,
`retaliation = 4`) drains the naive ladder below `floor = 4`, while deterrence (`deterrence = 3`,
`defUpkeep = 1`) restores `Modal.Gfp`, stage-3 completion, and revocable open future. -/
def dc4_naiveHostileLadder : dc4_HostileLadderParams where
  floor := 4
  r₀ := 8
  stages := 3
  stepOutlay := 2
  recovery := 3
  retaliation := 4
  deterrence := 0
  defUpkeep := 0

def dc4_deterredLadder : dc4_HostileLadderParams where
  floor := 4
  r₀ := 8
  stages := 3
  stepOutlay := 2
  recovery := 4
  retaliation := 4
  deterrence := 3
  defUpkeep := 1

theorem dc4_hostile_vs_deterred_ladder_witness :
    ¬ Gfp (guardBoxOp (procStepRel (dc4_hostileLadderProcess dc4_naiveHostileLadder))
      (fun st => dc4_naiveHostileLadder.floor ≤ st.res)) (dc4_ladderInit dc4_naiveHostileLadder) ∧
    Gfp (guardBoxOp (procStepRel (dc4_hostileLadderProcess dc4_deterredLadder))
      (fun st => dc4_deterredLadder.floor ≤ st.res)) (dc4_ladderInit dc4_deterredLadder) ∧
    dc4_LadderOpenFuture dc4_deterredLadder := by
  have hBlock := dc4_hostile_counter_coalition_blocks_naive_ladder dc4_naiveHostileLadder
    (Nat.succ_pos 3) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
    (Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_trans (Nat.lt_succ_self 4) (Nat.lt_succ_self 5)))
  have hRestore := dc4_defensive_deterrence_restores_transition_window dc4_deterredLadder
    (Nat.le_add_right 4 4) (Nat.le_refl 4)
  exact ⟨hBlock.2.2, hRestore.1, hRestore.2.2⟩

/-! ## Section 2: Bribed `t`-of-`n` Custodians vs Rotated Disjoint Cross-Stakeholder Custodians -/

/-- Sublist `S` captures committee `comm` at threshold `t` under bribed set `B`. -/
def dc4_CapturesCommittee (B comm : List Nat) (t : Nat) : Prop :=
  ∃ S : List Nat, Distinct S ∧ S.length = t ∧ (∀ x, x ∈ S → x ∈ comm) ∧ (∀ x, x ∈ S → x ∈ B)

/-- Total subversion outlay for a bribed custodian list `B` at per-custodian `flipOutlay`. -/
def dc4_subversionOutlay (B : List Nat) (flipOutlay : Nat) : Nat :=
  B.length * flipOutlay

theorem dc4_take_distinct : ∀ (t : Nat) (xs : List Nat), Distinct xs → Distinct (xs.take t)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | t + 1, _ :: xs, ⟨hNotIn, hDist⟩ =>
    ⟨fun hMem => hNotIn (List.mem_of_mem_take hMem), dc4_take_distinct t xs hDist⟩

theorem dc4_take_length_eq : ∀ (t : Nat) (xs : List Nat), t ≤ xs.length → (xs.take t).length = t
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | t + 1, _ :: xs, h => congrArg Nat.succ (dc4_take_length_eq t xs (Nat.le_of_succ_le_succ h))

/-- **Bribed Threshold Custodians Capture Static Brake (`dc4_bribed_threshold_custodians_capture_brake`, `0` axioms):**
For any distinct custodian committee `comm` with threshold `t ≤ comm.length` and per-custodian
subversion outlay `flipOutlay`, any adversary with capacity `t * flipOutlay ≤ advCap` can bribe
`B := comm.take t` within capacity (`dc4_subversionOutlay B flipOutlay ≤ advCap`) and capture the
static `t`-of-`n` brake. -/
theorem dc4_bribed_threshold_custodians_capture_brake
    (comm : List Nat) (hDist : Distinct comm) (t flipOutlay advCap : Nat)
    (hThresh : t ≤ comm.length) (hCap : t * flipOutlay ≤ advCap) :
    ∃ B : List Nat, Distinct B ∧ dc4_CapturesCommittee B comm t ∧
      dc4_subversionOutlay B flipOutlay ≤ advCap := by
  let B := comm.take t
  have hBDist : Distinct B := dc4_take_distinct t comm hDist
  have hBLen : B.length = t := dc4_take_length_eq t comm hThresh
  have hOut : dc4_subversionOutlay B flipOutlay ≤ advCap := by
    unfold dc4_subversionOutlay
    rw [hBLen]
    exact hCap
  refine ⟨B, hBDist, ⟨B, hBDist, hBLen, fun _ hx => List.mem_of_mem_take hx, fun _ hx => hx⟩, hOut⟩

/-- Two custodian lists are disjoint when no custodian ID appears in both. -/
def dc4_DisjointLists (xs ys : List Nat) : Prop :=
  ∀ x, x ∈ xs → x ∈ ys → False

/-- A rotation schedule `epochs : List (List Nat)` is pairwise disjoint when each epoch committee
is disjoint from every subsequent epoch committee. -/
def dc4_PairwiseDisjoint : List (List Nat) → Prop
  | [] => True
  | c :: rest => (∀ c', c' ∈ rest → dc4_DisjointLists c c') ∧ dc4_PairwiseDisjoint rest

theorem dc4_filter_length_add_neg (p : Nat → Bool) :
    ∀ xs : List Nat, (xs.filter p).length + (xs.filter (fun n => Bool.not (p n))).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := dc4_filter_length_add_neg p xs
    show (match p x with | true => x :: xs.filter p | false => xs.filter p).length +
      (match Bool.not (p x) with | true => x :: xs.filter (fun n => Bool.not (p n)) | false => xs.filter (fun n => Bool.not (p n))).length =
      xs.length + 1
    cases p x with
    | true =>
      show ((xs.filter p).length + 1) + (xs.filter (fun n => Bool.not (p n))).length = xs.length + 1
      exact (Nat.add_right_comm (xs.filter p).length 1 _).trans (congrArg (· + 1) ih)
    | false =>
      show (xs.filter p).length + ((xs.filter (fun n => Bool.not (p n))).length + 1) = xs.length + 1
      exact (Nat.add_assoc _ _ 1).symm.trans (congrArg (· + 1) ih)

theorem dc4_mem_of_contains_true (c : List Nat) (x : Nat) :
    c.contains x = true → x ∈ c :=
  ListTests.contains_true_iff.mp

theorem dc4_contains_true_of_mem (c : List Nat) (x : Nat) :
    x ∈ c → c.contains x = true :=
  ListTests.contains_true_iff.mpr

theorem dc4_contains_false_of_not_mem (c : List Nat) {x : Nat} (hNot : ¬ x ∈ c) :
    c.contains x = false :=
  ListTests.contains_false_iff.mpr hNot

theorem dc4_captures_filter_length_le (B c : List Nat) (t : Nat)
    (hCap : dc4_CapturesCommittee B c t) :
    t ≤ (B.filter (fun x => c.contains x)).length := by
  match hCap with
  | ⟨S, hSDist, hSLen, hInC, hInB⟩ =>
    have hLe := length_le_of_matched (S := fun x y => x = y) hSDist
      (fun x hx =>
        ⟨x, ListTests.mem_filter_iff.mpr ⟨hInB x hx, dc4_contains_true_of_mem c x (hInC x hx)⟩, rfl⟩)
      (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
    exact Eq.subst (motive := fun k => k ≤ (B.filter (fun x => c.contains x)).length) hSLen hLe

theorem dc4_rotated_capture_card_bound :
    ∀ (epochs : List (List Nat)) (B : List Nat) (t : Nat),
      dc4_PairwiseDisjoint epochs →
      (∀ c, c ∈ epochs → dc4_CapturesCommittee B c t) →
      epochs.length * t ≤ B.length
  | [], B, t, _, _ => by
    change 0 * t ≤ B.length
    rw [Nat.zero_mul]
    exact Nat.zero_le B.length
  | c :: rest, B, t, ⟨hDisjHead, hDisjRest⟩, hAll => by
    have hHead : t ≤ (B.filter (fun x => c.contains x)).length :=
      dc4_captures_filter_length_le B c t (hAll c (.head rest))
    let B' := B.filter (fun x => Bool.not (c.contains x))
    have hRestCap : ∀ c', c' ∈ rest → dc4_CapturesCommittee B' c' t := by
      intro c' hc'
      match hAll c' (.tail c hc') with
      | ⟨S, hSDist, hSLen, hInC', hInB⟩ =>
        refine ⟨S, hSDist, hSLen, hInC', fun x hx => ?_⟩
        have hxNotC : ¬ x ∈ c := fun hxC => hDisjHead c' hc' x hxC (hInC' x hx)
        have hNeg : Bool.not (c.contains x) = true := by
          rw [dc4_contains_false_of_not_mem c hxNotC]
          rfl
        exact ListTests.mem_filter_iff.mpr ⟨hInB x hx, hNeg⟩
    have hRest : rest.length * t ≤ B'.length :=
      dc4_rotated_capture_card_bound rest B' t hDisjRest hRestCap
    have hSum : (B.filter (fun x => c.contains x)).length + B'.length = B.length :=
      dc4_filter_length_add_neg (fun x => c.contains x) B
    have hAdd : t + rest.length * t ≤ (B.filter (fun x => c.contains x)).length + B'.length :=
      Nat.add_le_add hHead hRest
    have hMul : (c :: rest).length * t = t + rest.length * t := by
      show (rest.length + 1) * t = t + rest.length * t
      exact (Nat.succ_mul rest.length t).trans (Nat.add_comm (rest.length * t) t)
    exact Eq.subst (motive := fun l => l ≤ B.length) hMul.symm
      (Eq.subst (motive := fun r => t + rest.length * t ≤ r) hSum hAdd)

/-- **Rotated Disjoint Custodians Block Static Capture (`dc4_rotated_disjoint_custodians_block_static_capture`, `0` axioms):**
Whenever `epochs` is a pairwise-disjoint schedule of cross-stakeholder committees, capturing threshold
`t` across every epoch forces `epochs.length * t ≤ B.length`, lifting minimum subversion outlay to
`epochs.length * t * flipOutlay`. Consequently, any adversary capacity `advCap < epochs.length * t * flipOutlay`
(including static capture capacity `t * flipOutlay` when `2 ≤ epochs.length`) strictly cannot capture
the rotated brake. -/
theorem dc4_rotated_disjoint_custodians_block_static_capture
    (epochs : List (List Nat)) (hDisj : dc4_PairwiseDisjoint epochs)
    (t flipOutlay advCap : Nat)
    (hSmallCap : advCap < epochs.length * t * flipOutlay) :
    ¬ ∃ B : List Nat,
      (∀ c, c ∈ epochs → dc4_CapturesCommittee B c t) ∧
      dc4_subversionOutlay B flipOutlay ≤ advCap := by
  intro ⟨B, hAll, hCap⟩
  have hCard : epochs.length * t ≤ B.length :=
    dc4_rotated_capture_card_bound epochs B t hDisj hAll
  have hOut : epochs.length * t * flipOutlay ≤ dc4_subversionOutlay B flipOutlay :=
    Nat.mul_le_mul_right flipOutlay hCard
  exact Nat.not_lt_of_ge (Nat.le_trans hOut hCap) hSmallCap

/-- Concrete `Type 0` custodian witness: static `2`-of-`3` committee `[0, 1, 2]` is captured at
`advCap = 2`, whereas 2-epoch disjoint cross-stakeholder committees `[[0, 1, 2], [3, 4, 5]]`
block every bribed set within `advCap = 2 < 4`. -/
theorem dc4_distinct_012 : Distinct [0, 1, 2] := by
  refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
  · intro h
    exact match mem_cons_cases h with
    | .inl h01 => Naturals.ne_of_lt (Nat.lt_succ_self 0) h01
    | .inr h12 => match mem_cons_cases h12 with
      | .inl h02 => Naturals.ne_of_lt (Nat.zero_lt_succ 1) h02
      | .inr hNil => nomatch hNil
  · intro h
    exact match mem_cons_cases h with
    | .inl h12 => Naturals.ne_of_lt (Nat.lt_succ_self 1) h12
    | .inr hNil => nomatch hNil
  · intro h
    exact nomatch h

theorem dc4_le2_of_mem_012 {x : Nat} (hx : x ∈ [0, 1, 2]) : x ≤ 2 :=
  match mem_cons_cases hx with
  | .inl e0 => Eq.subst (motive := fun n => n ≤ 2) e0.symm (Nat.zero_le 2)
  | .inr t1 => match mem_cons_cases t1 with
    | .inl e1 => Eq.subst (motive := fun n => n ≤ 2) e1.symm (Nat.succ_le_succ (Nat.zero_le 1))
    | .inr t2 => match mem_cons_cases t2 with
      | .inl e2 => Eq.subst (motive := fun n => n ≤ 2) e2.symm (Nat.le_refl 2)
      | .inr hNil => nomatch hNil

theorem dc4_ge3_of_mem_345 {x : Nat} (hx : x ∈ [3, 4, 5]) : 3 ≤ x :=
  match mem_cons_cases hx with
  | .inl e3 => Eq.subst (motive := fun n => 3 ≤ n) e3.symm (Nat.le_refl 3)
  | .inr t1 => match mem_cons_cases t1 with
    | .inl e4 => Eq.subst (motive := fun n => 3 ≤ n) e4.symm (Nat.le_succ 3)
    | .inr t2 => match mem_cons_cases t2 with
      | .inl e5 => Eq.subst (motive := fun n => 3 ≤ n) e5.symm (Nat.le_trans (Nat.le_succ 3) (Nat.le_succ 4))
      | .inr hNil => nomatch hNil

theorem dc4_disj_012_345 : dc4_DisjointLists [0, 1, 2] [3, 4, 5] :=
  fun _ hx1 hx2 =>
    Nat.not_succ_le_self 2 (Nat.le_trans (dc4_ge3_of_mem_345 hx2) (dc4_le2_of_mem_012 hx1))

theorem dc4_pairDisj_012_345 : dc4_PairwiseDisjoint [[0, 1, 2], [3, 4, 5]] := by
  refine ⟨?_, ⟨?_, trivial⟩⟩
  · intro _ hc'
    exact match mem_cons_cases hc' with
    | .inl hEq => hEq ▸ dc4_disj_012_345
    | .inr hNil => nomatch hNil
  · intro _ hNil
    exact nomatch hNil

theorem dc4_custodian_rotation_separation_witness :
    (∃ B : List Nat, Distinct B ∧ dc4_CapturesCommittee B [0, 1, 2] 2 ∧
      dc4_subversionOutlay B 1 ≤ 2) ∧
    (¬ ∃ B : List Nat,
      (∀ c, c ∈ [[0, 1, 2], [3, 4, 5]] → dc4_CapturesCommittee B c 2) ∧
      dc4_subversionOutlay B 1 ≤ 2) := by
  have hStatic := dc4_bribed_threshold_custodians_capture_brake [0, 1, 2] dc4_distinct_012 2 1 2
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) (Nat.le_refl 2)
  have hRot := dc4_rotated_disjoint_custodians_block_static_capture [[0, 1, 2], [3, 4, 5]] dc4_pairDisj_012_345
    2 1 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
  exact ⟨hStatic, hRot⟩

/-! ## Section 3: Two-Sided Non-Sovereign Enforcement Knife-Edge -/

/-- Two-sided non-sovereign enforcement system coupling third-party `predationGain`, enforcer
coercive strength `deterrence`, collective stakeholder `revocationCap`, and a `FourWallEnvelope`. -/
structure dc4_EnforcerSpec where
  predationGain : Nat
  deterrence : Nat
  revocationCap : Nat
  envelope : FourWallEnvelope

/-- Net unblocked third-party predation surplus (`predationGain - deterrence`). -/
def dc4_predationSurplus (E : dc4_EnforcerSpec) : Nat :=
  E.predationGain - E.deterrence

/-- Unchecked rogue-enforcer dominance surplus (`deterrence - revocationCap`). -/
def dc4_enforcerExcess (E : dc4_EnforcerSpec) : Nat :=
  E.deterrence - E.revocationCap

/-- Non-sovereign enforcement corridor condition: predation is deterred (`predationGain ≤ deterrence`),
enforcer remains revocable (`deterrence ≤ revocationCap`), and enforcement upkeep clears
`E.envelope.withinEnvelope`. -/
def dc4_NonSovereignCorridor (E : dc4_EnforcerSpec) : Prop :=
  E.predationGain ≤ E.deterrence ∧
  E.deterrence ≤ E.revocationCap ∧
  E.envelope.withinEnvelope

theorem dc4_sub_eq_zero_iff_le {a b : Nat} : a - b = 0 ↔ a ≤ b := by
  constructor
  · intro hSub
    cases Nat.lt_or_ge b a with
    | inl hLt =>
      have hPos : 0 < a - b :=
        Nat.lt_of_add_lt_add_left
          (Eq.subst (motive := fun r => b + 0 < r) (Naturals.add_sub_of_le (Nat.le_of_lt hLt)).symm hLt)
      exact absurd (Eq.subst (motive := fun z => 0 < z) hSub hPos) (Nat.lt_irrefl 0)
    | inr hGe => exact hGe
  · intro hLe
    exact Becoming.sub_eq_zero_of_le hLe

/-- **Non-Sovereign Enforcement Corridor Biconditional (`dc4_non_sovereign_enforcement_corridor_iff`, `0` axioms):**
Under `E.envelope.floor ≤ E.envelope.reserve`, third-party predation surplus vanishes
(`dc4_predationSurplus E = 0`), rogue-enforcer dominance excess vanishes (`dc4_enforcerExcess E = 0`),
and `E.envelope.withinEnvelope` holds **if and only if** `predationGain ≤ deterrence ≤ revocationCap`
and `E.envelope.totalDraw ≤ E.envelope.headroom`. -/
theorem dc4_non_sovereign_enforcement_corridor_iff (E : dc4_EnforcerSpec)
    (hInit : E.envelope.floor ≤ E.envelope.reserve) :
    (dc4_predationSurplus E = 0 ∧ dc4_enforcerExcess E = 0 ∧ E.envelope.withinEnvelope) ↔
      (E.predationGain ≤ E.deterrence ∧
       E.deterrence ≤ E.revocationCap ∧
       E.envelope.totalDraw ≤ E.envelope.headroom) := by
  have hEnv := unified_four_wall_totalDraw_le_headroom_iff E.envelope hInit
  constructor
  · intro ⟨hPred, hExc, hW⟩
    exact ⟨dc4_sub_eq_zero_iff_le.mp hPred, dc4_sub_eq_zero_iff_le.mp hExc, hEnv.mp hW⟩
  · intro ⟨hLe1, hLe2, hHead⟩
    exact ⟨dc4_sub_eq_zero_iff_le.mpr hLe1, dc4_sub_eq_zero_iff_le.mpr hLe2, hEnv.mpr hHead⟩

/-- Victim reserve drain process under weak-state predation (`predationSurplus > 0`). -/
def dc4_weakPredationProcess (surplus : Nat) : Process Nat Unit :=
  ⟨fun r _ r' => r' = r - surplus⟩

def dc4_weakPredationOrbit (r₀ surplus : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => dc4_weakPredationOrbit r₀ surplus t - surplus

theorem dc4_weakPredationOrbit_eq (r₀ surplus : Nat) :
    ∀ t : Nat, dc4_weakPredationOrbit r₀ surplus t = r₀ - t * surplus
  | 0 => by
    change r₀ = r₀ - 0 * surplus
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    have ih := dc4_weakPredationOrbit_eq r₀ surplus t
    change dc4_weakPredationOrbit r₀ surplus t - surplus = r₀ - (t + 1) * surplus
    rw [ih, Naturals.sub_sub, Nat.succ_mul]

theorem dc4_weakPredationOrbit_trace (r₀ surplus : Nat) :
    ∀ t : Nat, ∃ as, Trace (dc4_weakPredationProcess surplus) r₀ as (dc4_weakPredationOrbit r₀ surplus t)
  | 0 => ⟨[], .nil r₀⟩
  | t + 1 =>
    match dc4_weakPredationOrbit_trace r₀ surplus t with
    | ⟨as, hTr⟩ => ⟨as ++ [()], trace_append_iff.mpr ⟨dc4_weakPredationOrbit r₀ surplus t, hTr, .cons rfl (.nil _)⟩⟩

/-- Concrete `Type 0` witness of the weak-state predation failure side (`deterrence = 2 < 5 = predationGain`,
`deterrence ≤ 8 = revocationCap`): enforcer remains revocable, yet positive predation surplus
`5 - 2 = 3` drains victim reserve `8` below `floor = 4` in `2` steps (`2 < 4`), refuting `Modal.Gfp`. -/
def dc4_weakStateSpec : dc4_EnforcerSpec where
  predationGain := 5
  deterrence := 2
  revocationCap := 8
  envelope := { floor := 4, reserve := 8, coarseDraw := 1, ifaceDraw := 1, lagSteps := 1, lagRate := 1, pooledDeficit := 0 }

theorem dc4_weak_state_predation_witness :
    dc4_weakStateSpec.deterrence ≤ dc4_weakStateSpec.revocationCap ∧
    0 < dc4_predationSurplus dc4_weakStateSpec ∧
    dc4_weakPredationOrbit 8 (dc4_predationSurplus dc4_weakStateSpec) 2 < 4 ∧
    ¬ Gfp (guardBoxOp (procStepRel (dc4_weakPredationProcess (dc4_predationSurplus dc4_weakStateSpec)))
      (fun r => 4 ≤ r)) 8 := by
  have hRev : dc4_weakStateSpec.deterrence ≤ dc4_weakStateSpec.revocationCap :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6))
  have hPos : 0 < dc4_predationSurplus dc4_weakStateSpec := Nat.zero_lt_succ 2
  have hDrop : dc4_weakPredationOrbit 8 (dc4_predationSurplus dc4_weakStateSpec) 2 < 4 :=
    Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)
  have hNotGfp : ¬ Gfp (guardBoxOp (procStepRel (dc4_weakPredationProcess
      (dc4_predationSurplus dc4_weakStateSpec))) (fun r => 4 ≤ r)) 8 := by
    intro hGfp
    have hTr := dc4_weakPredationOrbit_trace 8 3 2
    have hSafe : 4 ≤ dc4_weakPredationOrbit 8 3 2 :=
      (gfp_step_viability (dc4_weakPredationProcess 3) (fun r => 4 ≤ r) 8).mp hGfp _ hTr
    exact Nat.not_lt_of_ge hSafe hDrop
  exact ⟨hRev, hPos, hDrop, hNotGfp⟩

/-- Enforcer-takeover state: `isSovereign = true` when the enforcer exceeds stakeholder revocation. -/
def dc4_takeoverStep (E : dc4_EnforcerSpec) (sovereign : Bool) (_ : Unit) (sovereign' : Bool) : Prop :=
  if E.revocationCap < E.deterrence then sovereign' = true else sovereign' = sovereign

def dc4_takeoverProcess (E : dc4_EnforcerSpec) : Process Bool Unit :=
  ⟨dc4_takeoverStep E⟩

/-- Concrete `Type 0` witness of the unchecked enforcer takeover side (`predationGain = 4 ≤ 9 = deterrence`,
`revocationCap = 6 < 9 = deterrence`): third-party predation is blocked, yet rogue enforcer
excess `9 - 6 = 3 > 0` makes sovereign capture (`sovereign = true`) `Modal.Closed` and `Modal.Gfp`. -/
def dc4_uncheckedEnforcerSpec : dc4_EnforcerSpec where
  predationGain := 4
  deterrence := 9
  revocationCap := 6
  envelope := { floor := 4, reserve := 10, coarseDraw := 1, ifaceDraw := 1, lagSteps := 1, lagRate := 1, pooledDeficit := 0 }

theorem dc4_unchecked_enforcer_takeover_witness :
    dc4_uncheckedEnforcerSpec.predationGain ≤ dc4_uncheckedEnforcerSpec.deterrence ∧
    0 < dc4_enforcerExcess dc4_uncheckedEnforcerSpec ∧
    Closed (procStepRel (dc4_takeoverProcess dc4_uncheckedEnforcerSpec)) (fun b => b = true) ∧
    Gfp (guardBoxOp (procStepRel (dc4_takeoverProcess dc4_uncheckedEnforcerSpec))
      (fun b => b = true)) true := by
  have hDet : dc4_uncheckedEnforcerSpec.predationGain ≤ dc4_uncheckedEnforcerSpec.deterrence :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 5))))
  have hExc : 0 < dc4_enforcerExcess dc4_uncheckedEnforcerSpec := Nat.zero_lt_succ 2
  have hClosed : Closed (procStepRel (dc4_takeoverProcess dc4_uncheckedEnforcerSpec)) (fun b => b = true) := by
    intro b _ b' ⟨_, hStep⟩
    dsimp only [dc4_takeoverProcess, dc4_takeoverStep, dc4_uncheckedEnforcerSpec] at hStep
    rw [if_pos (Nat.lt_trans (Nat.lt_succ_self 6)
      (Nat.lt_trans (Nat.lt_succ_self 7) (Nat.lt_succ_self 8)))] at hStep
    exact hStep
  have hPost : PostFixed (guardBoxOp (procStepRel (dc4_takeoverProcess dc4_uncheckedEnforcerSpec))
      (fun b => b = true)) (fun b => b = true) :=
    (postFixed_guardBoxOp_iff _ _ _).mpr ⟨fun _ h => h, hClosed⟩
  exact ⟨hDet, hExc, hClosed, gfp_greatest hPost true rfl⟩

/-- Concrete inhabited corridor witness (`predationGain = 4 ≤ 6 = deterrence ≤ 8 = revocationCap`). -/
def dc4_balancedCorridorSpec : dc4_EnforcerSpec where
  predationGain := 4
  deterrence := 6
  revocationCap := 8
  envelope := { floor := 4, reserve := 10, coarseDraw := 1, ifaceDraw := 1, lagSteps := 1, lagRate := 1, pooledDeficit := 0 }

theorem dc4_balancedCorridorSpec_holds : dc4_NonSovereignCorridor dc4_balancedCorridorSpec :=
  ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))),
   Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
     (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))))),
   Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
     (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))))))⟩

/-! ## Section 4: Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Finite `n`-step prefix of an enforcement balance trajectory `Nat → Bool`. -/
def dc4_corridorPrefix : Nat → (Nat → Bool) → List Bool
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: dc4_corridorPrefix n tr

def dc4_eternalCorridorTrace : Nat → Bool := fun _ => true

def dc4_lateCaptureTrace (T : Nat) : Nat → Bool :=
  fun t => Nat.ble t T

theorem dc4_corridorPrefix_eq (T : Nat) :
    ∀ n, n ≤ T → dc4_corridorPrefix n dc4_eternalCorridorTrace =
      dc4_corridorPrefix n (dc4_lateCaptureTrace T)
  | 0, hLe => by
    dsimp only [dc4_corridorPrefix, dc4_eternalCorridorTrace, dc4_lateCaptureTrace]
    rw [Nat.ble_eq_true_of_le hLe]
  | n + 1, hLe => by
    dsimp only [dc4_corridorPrefix, dc4_eternalCorridorTrace, dc4_lateCaptureTrace]
    rw [Nat.ble_eq_true_of_le hLe]
    exact congrArg (true :: ·) (dc4_corridorPrefix_eq T n (Nat.le_trans (Nat.le_succ n) hLe))

/-- **Model–World / Finite-Prefix Boundary (`dc4_finite_prefix_cannot_certify_power_corridor`,
`0` axioms, `验 ⊭`):**
No sound and complete finite-prefix classifier `clf : List Bool → Prop` can certify eternal
non-sovereign enforcement corridor preservation from any `T`-step prefix log. -/
theorem dc4_finite_prefix_cannot_certify_power_corridor (T : Nat) (clf : List Bool → Prop) :
    ((∀ tr, clf (dc4_corridorPrefix T tr) → ∀ t, tr t = true) →
      ¬ clf (dc4_corridorPrefix T dc4_eternalCorridorTrace)) ∧
    ¬ ((∀ tr, (∀ t, tr t = true) → clf (dc4_corridorPrefix T tr)) ∧
       (∀ tr, clf (dc4_corridorPrefix T tr) → ∀ t, tr t = true)) := by
  have hGood : ∀ t, dc4_eternalCorridorTrace t = true := fun _ => rfl
  have hBad : ¬ ∀ t, dc4_lateCaptureTrace T t = true := by
    intro hAll
    have hStep : Nat.ble (T + 1) T = true := hAll (T + 1)
    exact Nat.not_succ_le_self T (Nat.le_of_ble_eq_true hStep)
  have hClosed : Closed (fun a b => dc4_corridorPrefix T a = dc4_corridorPrefix T b)
      (fun tr => clf (dc4_corridorPrefix T tr)) :=
    prefix_factored_closed dc4_corridorPrefix T clf
  have hRef := agree_refutes_exact_classifier
    (Agree := fun a b => dc4_corridorPrefix T a = dc4_corridorPrefix T b)
    (TailProp := fun tr => ∀ t, tr t = true)
    (dc4_corridorPrefix_eq T T (Nat.le_refl T)) hGood hBad
    (fun tr => clf (dc4_corridorPrefix T tr)) hClosed
  exact ⟨hRef.1, hRef.2.2⟩

/-- External normative stance independent of power-balance and corridor feasibility (`独 ⊭`). -/
inductive dc4_Orientation : Type where
  | preserveMutualism
  | seizeHegemony

/-- **Normative Non-Entailment Boundary (`dc4_power_corridor_not_entails_orientation`,
`0` axioms, `独 ⊭`):**
Even simultaneous satisfaction of the non-sovereign enforcement corridor (`dc4_NonSovereignCorridor`)
is `ParamIndep` of `dc4_Orientation` and never entails `dc4_Orientation.preserveMutualism` via
`ParamIndep.cannot_entail`. -/
theorem dc4_power_corridor_not_entails_orientation :
    ¬ (∀ (E : dc4_EnforcerSpec) (o : dc4_Orientation),
        dc4_NonSovereignCorridor E → o = dc4_Orientation.preserveMutualism) :=
  ParamIndep.cannot_entail
    (D := dc4_EnforcerSpec) (V := dc4_Orientation)
    (paramIndep_of_dynamics dc4_NonSovereignCorridor)
    (Target := fun o => o = dc4_Orientation.preserveMutualism)
    (d := dc4_balancedCorridorSpec)
    (v := dc4_Orientation.preserveMutualism)
    (v₀ := dc4_Orientation.seizeHegemony)
    dc4_balancedCorridorSpec_holds
    (fun hEq => dc4_Orientation.noConfusion hEq)

end UnificationFrontiers.PowerAsymmetryAndTransitionBarriers
