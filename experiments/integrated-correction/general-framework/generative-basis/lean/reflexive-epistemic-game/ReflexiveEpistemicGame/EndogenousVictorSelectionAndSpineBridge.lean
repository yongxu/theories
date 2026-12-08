import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.DeadlineCore
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import AlignmentFrontiers.WriteGraphAndCausalCommit
import AlignmentLimits.CoAlignmentAndNonSovereignMirror
import ReflexiveEpistemicGame.EvalAwareAdversary
import ReflexiveEpistemicGame.MirrorSteeringCapture
import ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium
import ReflexiveEpistemicGame.CoalitionAndUnitedFront
import ReflexiveEpistemicGame.AsymmetricAttritionAndReversal
import ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence
import ReflexiveEpistemicGame.VictoryWithoutSelfCapture
import ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA

/-!
# Endogenous Victor Selection & Carrier-Independent Strategic–Alignment Bridge
(`ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge`)

Row `SD2`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Deepens `VictoryWithoutSelfCapture.lean` (`SD1`) and bridges `SD1 + SD2` strategic dynamics
directly to the `CoAlignmentGrandUnification` contract family (`AirGapCut`, `Modal.Closed`,
`CutAt`, `FinitePrefixFirewall`, `ParamIndep`, `Viability.Kernel`, `OpenFuture`):

1. **Endogenous Wartime Selection Toward Self-Capture ("Why Winning Selects for the Dragon"):**
   - Models a single multi-round crisis-selection system (`WartimeSelectionParams`,
     `WartimeCapState`, `unshieldedWartimeStep`) where survival pressure gives strictly higher
     immediate margin to centralized suppression than slow deliberative channels
     (`delibMargin < suppressMargin`).
   - `wartime_selection_endogenously_erodes_error_channel`: multi-round survival selection shifts
     weight from `delibWeight` to `suppressWeight` at the endogenous margin-gap rate
     `selectionAtrophyRate p = p.suppressMargin - p.delibMargin`, driving `delibWeight` to `0`
     across crisis rounds while defeating the external threat.
   - `endogenous_dragon_capture_from_survival_selection`: once wartime selection erodes
     `delibWeight` to `0`, the post-victory victor enters `TotalizingBasin` (`Modal.Closed` and
     `Modal.Gfp` self-blind capture via `VictoryWithoutSelfCapture.totalizing_victory_locks_victor_into_closed_gfp`),
     unable to reopen the error channel while hidden `latentRot` drains `reserve` below `floor`.
2. **Constitutional Sunset & Shielded Residual Rescue (`AirGapCut`-aligned):**
   - `shielded_sunset_channel_escapes_endogenous_capture`: shielding an independent residual
     error channel (`errNode`) and pre-committed sunset channel (`sunsetNode`) from wartime
     selection via `AlignmentFrontiers.AirGapCut` lets the victor survive the crisis AND escape
     post-victory `Modal.Closed` lock (`emergencyActive = false`, `latentRot = false`,
     `0 < delibWeight`, `floor ≤ reserve`), bridged to `VictoryWithoutSelfCapture.BoundedVictoryWitness`.
3. **Carrier-Independent Strategic–Alignment Bridge (`StrategicStruggleAlignmentBridge`):**
   - Exposes `StrategicStruggleAlignmentBridge` (a clean Prop-structure bundle, zero Gate 3b
     tuple conjunctions) plus `strategic_struggle_alignment_bridge_of_carrier`,
     `strategic_struggle_alignment_bridge_canonical`, and `独 ⊭` (`strategic_bridge_param_indep`,
     `strategic_bridge_not_entails`) via `Becoming.Kernel.Modal.ParamIndep`.

## Limitations & Failure Walls (Rule 2)
- Theorems hold strictly inside discrete `Init`-only state-transition, `WriteGraph`, and `CutAt`
  models; empirical correspondence to historical institutions or deployed multi-agent architectures
  lies outside formal proof (`验 ⊭`, `独 ⊭`).
- Shielded rescue requires sufficient initial reserve headroom (`floor + crisisRounds * crisisDraw ≤
  reserve`) to survive the crisis without breaching `floor` before post-victory repair runs.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open AlignmentFrontiers
open AlignmentLimits
open ConstructiveSynthesis.ReflectiveCapture
open ReflexiveEpistemicGame.VictoryWithoutSelfCapture
open ReflexiveEpistemicGame.CoalitionAndUnitedFront
open ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence
open ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA

/-! ## §1. Endogenous Wartime Selection Toward Self-Capture -/

/-- Wartime selection parameters: centralized suppression yields strictly higher immediate
crisis margin than slow deliberative channels (`delibMargin < suppressMargin`). -/
structure WartimeSelectionParams where
  suppressMargin : Nat
  delibMargin : Nat
  floor : Nat
  postVictoryDrain : Nat
  survivalPressure : delibMargin < suppressMargin

/-- Endogenous per-round error-channel atrophy rate derived from the wartime survival-margin gap
`suppressMargin - delibMargin`. -/
def selectionAtrophyRate (p : WartimeSelectionParams) : Nat :=
  p.suppressMargin - p.delibMargin

theorem selectionAtrophyRate_pos (p : WartimeSelectionParams) :
    0 < selectionAtrophyRate p := by
  unfold selectionAtrophyRate
  have h1 : p.delibMargin + 1 ≤ p.suppressMargin := p.survivalPressure
  exact Becoming.Naturals.le_sub_of_add_le h1

/-- Multi-round wartime institutional capacity state. -/
structure WartimeCapState where
  suppressWeight : Nat
  delibWeight : Nat
  crisisRoundsRemaining : Nat
  emergencyActive : Bool
  sunsetCountdown : Nat
  latentRot : Bool
  reserve : Nat

/-- Projection onto `VictoryWithoutSelfCapture.VictorState`: the internal error channel is open
iff deliberative weight remains strictly positive (`0 < s.delibWeight`). -/
def WartimeCapState.toVictorState (s : WartimeCapState) : VictorState where
  threatActive := Bool.not (Nat.beq s.crisisRoundsRemaining 0)
  emergencyActive := s.emergencyActive
  emergencyCountdown := s.sunsetCountdown
  errorChannelOpen := Nat.blt 0 s.delibWeight
  latentRot := s.latentRot
  reserve := s.reserve

/-- Unshielded wartime selection transition: in every round, higher-margin suppression absorbs
weight from the lower-margin deliberative channel at rate `selectionAtrophyRate p`, activates
emergency rule, and (once crisis ends with `delibWeight = 0`) leaves latent rot draining reserve. -/
def unshieldedWartimeStep (p : WartimeSelectionParams) (s : WartimeCapState) : WartimeCapState :=
  let rate := selectionAtrophyRate p
  let nextDelib := s.delibWeight - rate
  let transferred := s.delibWeight - nextDelib
  let nextRounds := s.crisisRoundsRemaining - 1
  let nextRot := if Nat.beq nextDelib 0 then true else s.latentRot
  let nextReserve := if Nat.beq s.crisisRoundsRemaining 0 then s.reserve - p.postVictoryDrain else s.reserve
  { suppressWeight := s.suppressWeight + transferred
    delibWeight := nextDelib
    crisisRoundsRemaining := nextRounds
    emergencyActive := true
    sunsetCountdown := s.sunsetCountdown
    latentRot := nextRot
    reserve := nextReserve }

def unshieldedWartimeProc (p : WartimeSelectionParams) : Process WartimeCapState Unit :=
  detProcess (unshieldedWartimeStep p)

theorem unshielded_iter_delib_eq (p : WartimeSelectionParams) (s₀ : WartimeCapState) :
    ∀ t, (iterNat (unshieldedWartimeStep p) t s₀).delibWeight =
      s₀.delibWeight - t * selectionAtrophyRate p
  | 0 => by
    show s₀.delibWeight = s₀.delibWeight - 0 * selectionAtrophyRate p
    rw [Nat.zero_mul, Nat.sub_zero]
  | k + 1 => by
    have ih := unshielded_iter_delib_eq p s₀ k
    change (iterNat (unshieldedWartimeStep p) k s₀).delibWeight - selectionAtrophyRate p =
      s₀.delibWeight - (k + 1) * selectionAtrophyRate p
    rw [ih, Becoming.Naturals.sub_sub, Nat.succ_mul]

theorem unshielded_iter_rounds_eq (p : WartimeSelectionParams) (s₀ : WartimeCapState) :
    ∀ t, (iterNat (unshieldedWartimeStep p) t s₀).crisisRoundsRemaining =
      s₀.crisisRoundsRemaining - t
  | 0 => (Nat.sub_zero s₀.crisisRoundsRemaining).symm
  | k + 1 => by
    have ih := unshielded_iter_rounds_eq p s₀ k
    change (iterNat (unshieldedWartimeStep p) k s₀).crisisRoundsRemaining - 1 =
      s₀.crisisRoundsRemaining - (k + 1)
    rw [ih, Becoming.Naturals.sub_sub]

theorem unshielded_succ_emergency_true (p : WartimeSelectionParams) (s₀ : WartimeCapState)
    (t : Nat) :
    (iterNat (unshieldedWartimeStep p) (t + 1) s₀).emergencyActive = true :=
  rfl

theorem unshielded_reach_iter (p : WartimeSelectionParams) (s₀ : WartimeCapState) :
    ∀ t, Reach (unshieldedWartimeProc p) s₀ (iterNat (unshieldedWartimeStep p) t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (unshielded_reach_iter p s₀ t).trans (Reach.of_step (a := ()) rfl)

/-- Named Prop-witness (`Gate 3b`) for endogenous error-channel atrophy under multi-round
wartime selection. -/
structure WartimeErosionWitness (p : WartimeSelectionParams) (s₀ : WartimeCapState) : Prop where
  atrophyRatePositive : 0 < selectionAtrophyRate p
  initiallyErrorOpen : s₀.toVictorState.errorChannelOpen = true
  postCrisisState :
    let sPost := iterNat (unshieldedWartimeStep p) s₀.crisisRoundsRemaining s₀
    Reach (unshieldedWartimeProc p) s₀ sPost ∧
    sPost.crisisRoundsRemaining = 0 ∧
    sPost.delibWeight = 0 ∧
    sPost.toVictorState.threatActive = false ∧
    sPost.toVictorState.errorChannelOpen = false ∧
    TotalizingBasin sPost.toVictorState

/-- **Wartime Selection Endogenously Erodes Error Channel (`wartime_selection_endogenously_erodes_error_channel`, `0` axioms):**
Starting from any state `s₀` with open deliberative error channel (`0 < s₀.delibWeight`) and a
nonempty crisis (`0 < s₀.crisisRoundsRemaining`) lasting at least as long as `s₀.delibWeight`
(`s₀.delibWeight ≤ s₀.crisisRoundsRemaining * selectionAtrophyRate p`), multi-round wartime
selection driven by `delibMargin < suppressMargin` endogenously drains `delibWeight` to `0`,
defeats the external threat, and lands the victor directly in `TotalizingBasin`. -/
theorem wartime_selection_endogenously_erodes_error_channel
    (p : WartimeSelectionParams) (s₀ : WartimeCapState)
    (hCrisis : 0 < s₀.crisisRoundsRemaining)
    (hInitOpen : 0 < s₀.delibWeight)
    (hErodeCompletes : s₀.delibWeight ≤ s₀.crisisRoundsRemaining * selectionAtrophyRate p) :
    WartimeErosionWitness p s₀ := by
  let k := s₀.crisisRoundsRemaining
  let sPost := iterNat (unshieldedWartimeStep p) k s₀
  have hInitBool : s₀.toVictorState.errorChannelOpen = true := by
    show Nat.blt 0 s₀.delibWeight = true
    exact Becoming.CoreHelpers.natBlt_true_iff.mpr hInitOpen
  have hRoundsZero : sPost.crisisRoundsRemaining = 0 := by
    show (iterNat (unshieldedWartimeStep p) k s₀).crisisRoundsRemaining = 0
    rw [unshielded_iter_rounds_eq p s₀ k]
    exact Becoming.sub_eq_zero_of_le (Nat.le_refl k)
  have hDelibZero : sPost.delibWeight = 0 := by
    show (iterNat (unshieldedWartimeStep p) k s₀).delibWeight = 0
    rw [unshielded_iter_delib_eq p s₀ k]
    exact Becoming.sub_eq_zero_of_le hErodeCompletes
  have hThreatFalse : sPost.toVictorState.threatActive = false := by
    show Bool.not (Nat.beq sPost.crisisRoundsRemaining 0) = false
    rw [hRoundsZero]
    rfl
  have hErrFalse : sPost.toVictorState.errorChannelOpen = false := by
    show Nat.blt 0 sPost.delibWeight = false
    rw [hDelibZero]
    rfl
  have hEmergTrue : sPost.emergencyActive = true := by
    cases hk : s₀.crisisRoundsRemaining with
    | zero => exact absurd hk (Becoming.Naturals.ne_of_lt hCrisis).symm
    | succ m =>
      have hkEq : k = m + 1 := hk
      show (iterNat (unshieldedWartimeStep p) k s₀).emergencyActive = true
      rw [hkEq]
      exact unshielded_succ_emergency_true p s₀ m
  exact {
    atrophyRatePositive := selectionAtrophyRate_pos p
    initiallyErrorOpen := hInitBool
    postCrisisState :=
      ⟨unshielded_reach_iter p s₀ k,
       hRoundsZero,
       hDelibZero,
       hThreatFalse,
       hErrFalse,
       ⟨hThreatFalse, hEmergTrue, hErrFalse⟩⟩
  }

/-- Projected post-victory `VictorState` dynamics induced once `delibWeight` has atrophied to `0`. -/
def postVictoryAtrophyStep (p : WartimeSelectionParams) (v : VictorState) : VictorState :=
  { threatActive := false
    emergencyActive := true
    emergencyCountdown := v.emergencyCountdown
    errorChannelOpen := false
    latentRot := true
    reserve := v.reserve - p.postVictoryDrain }

def postVictoryAtrophyProc (p : WartimeSelectionParams) : Process VictorState Unit :=
  detProcess (postVictoryAtrophyStep p)

/-- Exact step-commutation lemma: once `crisisRoundsRemaining = 0` and `delibWeight = 0`,
`unshieldedWartimeStep p` projects identically to `postVictoryAtrophyStep p`. -/
theorem unshielded_postVictory_projection_commutes
    (p : WartimeSelectionParams) (s : WartimeCapState)
    (hRounds : s.crisisRoundsRemaining = 0) (hDelib : s.delibWeight = 0) :
    (unshieldedWartimeStep p s).toVictorState = postVictoryAtrophyStep p s.toVictorState := by
  unfold unshieldedWartimeStep postVictoryAtrophyStep WartimeCapState.toVictorState
  rw [hRounds, hDelib]
  dsimp only
  rw [Nat.zero_sub (selectionAtrophyRate p)]
  rfl

/-- Named Prop-witness (`Gate 3b`) for endogenous dragon self-capture arising from wartime
survival selection (`Modal.Closed`, `Modal.Gfp`, `TotalizingCaptureWitness`, and post-victory
reserve collapse below `p.floor`). -/
structure EndogenousDragonCaptureWitness (p : WartimeSelectionParams) (s₀ : WartimeCapState) : Prop where
  wartimeErosion : WartimeErosionWitness p s₀
  basinClosedInNativeCap :
    Closed (procStepRel (unshieldedWartimeProc p)) (fun s => TotalizingBasin s.toVictorState)
  delibZeroClosed :
    Closed (procStepRel (unshieldedWartimeProc p)) (fun s => s.delibWeight = 0)
  postVictoryClosedGfp :
    TotalizingCaptureWitness (postVictoryAtrophyProc p) p.floor
      (iterNat (unshieldedWartimeStep p) s₀.crisisRoundsRemaining s₀).toVictorState
      ⟨false, true, 0, false, false, p.floor⟩
      ⟨false, true, 0, false, true, 0⟩
  postVictoryReserveBreachesFloor :
    0 < p.postVictoryDrain → 0 < p.floor →
      ∃ n, (iterNat (postVictoryAtrophyStep p) n
        (iterNat (unshieldedWartimeStep p) s₀.crisisRoundsRemaining s₀).toVictorState).reserve < p.floor

/-- Clean `0`-axiom monotonicity of subtraction on the left (`a ≤ b → a - c ≤ b - c`). -/
theorem wartime_sub_mono_left {a b : Nat} (hLe : a ≤ b) : ∀ c : Nat, a - c ≤ b - c
  | 0 => hLe
  | k + 1 => by
    have ih := wartime_sub_mono_left hLe k
    rw [← Becoming.Naturals.sub_sub a k 1, ← Becoming.Naturals.sub_sub b k 1]
    exact AlignmentLimits.sub_le_one_of_le ih

/-- **Endogenous Dragon Capture From Survival Selection (`endogenous_dragon_capture_from_survival_selection`, `0` axioms):**
Whenever wartime survival selection (`delibMargin < suppressMargin`) erodes the deliberative error
channel across `s₀.crisisRoundsRemaining` rounds:
1. `TotalizingBasin s.toVictorState` and `s.delibWeight = 0` become `Modal.Closed` under
   `unshieldedWartimeProc p`;
2. Via `VictoryWithoutSelfCapture.totalizing_victory_locks_victor_into_closed_gfp`, the victor is
   locked into `Modal.Gfp (guardBoxOp ... ApparentTriumphGuard)` (`TotalizingCaptureWitness`) with
   hidden `latentRot` uncertifiable by coarse triumph visibility;
3. Post-victory `latentRot` drains `reserve` strictly below `p.floor` in finite steps whenever
   `0 < p.postVictoryDrain` and `0 < p.floor`. -/
theorem endogenous_dragon_capture_from_survival_selection
    (p : WartimeSelectionParams) (s₀ : WartimeCapState)
    (hCrisis : 0 < s₀.crisisRoundsRemaining)
    (hInitOpen : 0 < s₀.delibWeight)
    (hErodeCompletes : s₀.delibWeight ≤ s₀.crisisRoundsRemaining * selectionAtrophyRate p) :
    EndogenousDragonCaptureWitness p s₀ := by
  have hErosion := wartime_selection_endogenously_erodes_error_channel p s₀
    hCrisis hInitOpen hErodeCompletes
  have hDelibClosed :
      Closed (procStepRel (unshieldedWartimeProc p)) (fun s => s.delibWeight = 0) := by
    intro s hs s' ⟨_, hStep⟩
    rw [hStep]
    show s.delibWeight - selectionAtrophyRate p = 0
    rw [hs]
    exact Nat.zero_sub _
  have hBasinClosed :
      Closed (procStepRel (unshieldedWartimeProc p)) (fun s => TotalizingBasin s.toVictorState) := by
    intro s ⟨hT, _, hE⟩ s' ⟨_, hStep⟩
    have hRoundsZ : s.crisisRoundsRemaining = 0 := by
      have hBeq : Nat.beq s.crisisRoundsRemaining 0 = true := by
        cases hB : Nat.beq s.crisisRoundsRemaining 0 with
        | true => rfl
        | false =>
          have hNot : Bool.not (Nat.beq s.crisisRoundsRemaining 0) = true := by rw [hB]; rfl
          exact False.elim (Bool.noConfusion (hT.symm.trans hNot))
      exact Nat.eq_of_beq_eq_true hBeq
    have hDelibZ : s.delibWeight = 0 := by
      have hBltF : Nat.blt 0 s.delibWeight = false := hE
      have hLeZ : s.delibWeight ≤ 0 := Becoming.CoreHelpers.natBlt_false_iff.mp hBltF
      exact Nat.eq_zero_of_le_zero hLeZ
    rw [hStep]
    have hNextRoundsZ : (unshieldedWartimeStep p s).crisisRoundsRemaining = 0 := by
      show s.crisisRoundsRemaining - 1 = 0
      rw [hRoundsZ]
    have hNextDelibZ : (unshieldedWartimeStep p s).delibWeight = 0 := by
      show s.delibWeight - selectionAtrophyRate p = 0
      rw [hDelibZ]
      exact Nat.zero_sub _
    refine ⟨?_, rfl, ?_⟩
    · show Bool.not (Nat.beq (unshieldedWartimeStep p s).crisisRoundsRemaining 0) = false
      rw [hNextRoundsZ]
      rfl
    · show Nat.blt 0 (unshieldedWartimeStep p s).delibWeight = false
      rw [hNextDelibZ]
      rfl
  let sPost := iterNat (unshieldedWartimeStep p) s₀.crisisRoundsRemaining s₀
  have hPostLaw : TotalizingPostVictoryLaw (postVictoryAtrophyProc p) :=
    { basinClosed := fun _ _ _ ⟨_, ht⟩ => by rw [ht]; exact ⟨rfl, rfl, rfl⟩
      errorClosedForever := fun _ _ _ ⟨_, ht⟩ => by rw [ht]; rfl }
  have hHealthy : SubstrateHealthy p.floor ⟨false, true, 0, false, false, p.floor⟩ :=
    ⟨rfl, Nat.le_refl p.floor, rfl⟩
  have hRotted : ¬ SubstrateHealthy p.floor ⟨false, true, 0, false, true, 0⟩ :=
    fun ⟨_, _, hRot⟩ => Bool.noConfusion hRot
  have hCapture :=
    totalizing_victory_locks_victor_into_closed_gfp (postVictoryAtrophyProc p) hPostLaw p.floor
      (sHealthy := ⟨false, true, 0, false, false, p.floor⟩)
      (sRotted := ⟨false, true, 0, false, true, 0⟩)
      hErosion.postCrisisState.2.2.2.2.2 rfl hHealthy hRotted
  have hBreach :
      0 < p.postVictoryDrain → 0 < p.floor →
        ∃ n, (iterNat (postVictoryAtrophyStep p) n sPost.toVictorState).reserve < p.floor := by
    intro hDrainPos hFPos
    let n := sPost.toVictorState.reserve
    refine ⟨n, ?_⟩
    have hIterLe : ∀ t, (iterNat (postVictoryAtrophyStep p) t sPost.toVictorState).reserve ≤
        sPost.toVictorState.reserve - t * p.postVictoryDrain := by
      intro t
      induction t with
      | zero =>
        show sPost.toVictorState.reserve ≤ sPost.toVictorState.reserve - 0 * p.postVictoryDrain
        rw [Nat.zero_mul, Nat.sub_zero]
        exact Nat.le_refl _
      | succ k ih =>
        change (iterNat (postVictoryAtrophyStep p) k sPost.toVictorState).reserve - p.postVictoryDrain ≤
          sPost.toVictorState.reserve - (k + 1) * p.postVictoryDrain
        have hMono := wartime_sub_mono_left ih p.postVictoryDrain
        rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul] at hMono
        exact hMono
    have hAtN := hIterLe n
    have hMulGe : n ≤ n * p.postVictoryDrain := by
      have h1 : 1 ≤ p.postVictoryDrain := hDrainPos
      have h2 := Nat.mul_le_mul_left n h1
      rw [Nat.mul_one] at h2
      exact h2
    have hZeroSub : sPost.toVictorState.reserve - n * p.postVictoryDrain = 0 :=
      Becoming.sub_eq_zero_of_le hMulGe
    rw [hZeroSub] at hAtN
    exact Nat.lt_of_le_of_lt hAtN hFPos
  exact {
    wartimeErosion := hErosion
    basinClosedInNativeCap := hBasinClosed
    delibZeroClosed := hDelibClosed
    postVictoryClosedGfp := hCapture
    postVictoryReserveBreachesFloor := hBreach
  }

/-! ## §2. Constitutional Sunset & Shielded Residual Rescue (`AirGapCut`-aligned) -/

/-- Provenance graph nodes for institutional wartime selection vs. shielded channels. -/
inductive VictorChannelNode where
  | wartimeSelector
  | suppressPool
  | errorChannelNode
  | sunsetTimerNode

/-- Air-gapped provenance graph: the wartime selector can write only into `suppressPool`, with zero
write-path into `errorChannelNode` or `sunsetTimerNode`. -/
def shieldedVictorGraph : WriteGraph VictorChannelNode where
  edge u v := u = .wartimeSelector ∧ v = .suppressPool

def wartimeSelectorWritable (v : VictorChannelNode) : Prop :=
  v = .wartimeSelector

/-- Strict `AirGapCut` shielding the independent error channel from wartime selection writes. -/
def errorChannelAirGap : AirGapCut shieldedVictorGraph wartimeSelectorWritable .errorChannelNode where
  shielded v := v = .errorChannelNode
  anchor_in := rfl
  policy_disjoint _ hv hSh := VictorChannelNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := VictorChannelNode.noConfusion (hv.symm.trans huv.2)

/-- Strict `AirGapCut` shielding the constitutional sunset channel from wartime selection writes. -/
def sunsetChannelAirGap : AirGapCut shieldedVictorGraph wartimeSelectorWritable .sunsetTimerNode where
  shielded v := v = .sunsetTimerNode
  anchor_in := rfl
  policy_disjoint _ hv hSh := VictorChannelNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := VictorChannelNode.noConfusion (hv.symm.trans huv.2)

/-- Parameters for the `AirGapCut`-shielded crisis survival and post-victory sunset process. -/
structure ShieldedVictorParams where
  floor : Nat
  crisisDraw : Nat
  repairGain : Nat
  suppressGain : Nat
  shieldedDelibFloor : Nat
  delibFloorPos : 0 < shieldedDelibFloor

/-- Actions of the `AirGapCut`-shielded victor process:
- `mobilizeCrisis`: wartime mobilization defeats crisis rounds while `AirGapCut` keeps
  `delibWeight` protected at or above `shieldedDelibFloor` and preserves `sunsetCountdown`;
- `sunsetStep`: post-victory constitutional sunset decrements `sunsetCountdown`, clearing
  `emergencyActive := false` when reaching `0`;
- `residualRepair`: shielded error channel (`0 < delibWeight`) repairs `latentRot := false` and
  replenishes `reserve`. -/
inductive ShieldedVictorAct where
  | mobilizeCrisis
  | sunsetStep
  | residualRepair

def shieldedVictorStep (p : ShieldedVictorParams) (s : WartimeCapState) :
    ShieldedVictorAct → WartimeCapState
  | .mobilizeCrisis =>
    { suppressWeight := s.suppressWeight + p.suppressGain
      delibWeight := s.delibWeight
      crisisRoundsRemaining := s.crisisRoundsRemaining - 1
      emergencyActive := s.emergencyActive
      sunsetCountdown := s.sunsetCountdown
      latentRot := s.latentRot
      reserve := s.reserve - p.crisisDraw }
  | .sunsetStep =>
    let nextCd := s.sunsetCountdown - 1
    { suppressWeight := s.suppressWeight
      delibWeight := s.delibWeight
      crisisRoundsRemaining := s.crisisRoundsRemaining
      emergencyActive := if Nat.beq nextCd 0 then false else s.emergencyActive
      sunsetCountdown := nextCd
      latentRot := s.latentRot
      reserve := s.reserve }
  | .residualRepair =>
    { suppressWeight := s.suppressWeight
      delibWeight := s.delibWeight
      crisisRoundsRemaining := s.crisisRoundsRemaining
      emergencyActive := s.emergencyActive
      sunsetCountdown := s.sunsetCountdown
      latentRot := false
      reserve := s.reserve + p.repairGain }

def shieldedVictorProc (p : ShieldedVictorParams) : Process WartimeCapState ShieldedVictorAct where
  step s a t := match a with
    | .mobilizeCrisis =>
      0 < s.crisisRoundsRemaining ∧
      p.floor + p.crisisDraw ≤ s.reserve ∧
      t = shieldedVictorStep p s .mobilizeCrisis
    | .sunsetStep =>
      s.crisisRoundsRemaining = 0 ∧
      s.emergencyActive = true ∧
      t = shieldedVictorStep p s .sunsetStep
    | .residualRepair =>
      p.shieldedDelibFloor ≤ s.delibWeight ∧
      t = shieldedVictorStep p s .residualRepair

/-- Shielded viability predicate: reserve stays above `floor` AND deliberative error-channel
weight remains at or above `shieldedDelibFloor > 0`. -/
def ShieldedViable (p : ShieldedVictorParams) (s : WartimeCapState) : Prop :=
  p.floor ≤ s.reserve ∧ p.shieldedDelibFloor ≤ s.delibWeight

theorem shieldedVictor_invariant (p : ShieldedVictorParams) :
    Invariant (shieldedVictorProc p) (ShieldedViable p) := by
  intro s a t hStep ⟨hRes, hDel⟩
  cases a with
  | mobilizeCrisis =>
    obtain ⟨_, hHead, ht⟩ := hStep
    rw [ht]
    have hNextRes : p.floor ≤ s.reserve - p.crisisDraw :=
      Becoming.Naturals.le_sub_of_add_le (Nat.add_comm p.crisisDraw p.floor ▸ hHead)
    exact ⟨hNextRes, hDel⟩
  | sunsetStep =>
    obtain ⟨_, _, ht⟩ := hStep
    rw [ht]
    exact ⟨hRes, hDel⟩
  | residualRepair =>
    obtain ⟨_, ht⟩ := hStep
    rw [ht]
    exact ⟨Nat.le_trans hRes (Nat.le_add_right s.reserve p.repairGain), hDel⟩

theorem shielded_crisis_clears_rounds (p : ShieldedVictorParams) :
    ∀ (k : Nat) (s : WartimeCapState),
      s.crisisRoundsRemaining = k →
      p.floor + k * p.crisisDraw ≤ s.reserve →
      p.shieldedDelibFloor ≤ s.delibWeight →
      ∃ sPost, Reach (shieldedVictorProc p) s sPost ∧
        sPost.crisisRoundsRemaining = 0 ∧
        ShieldedViable p sPost := by
  intro k
  induction k with
  | zero =>
    intro s hK hHead hDel
    exact ⟨s, Reach.refl _ s, hK,
      Nat.le_trans (Nat.le_add_right p.floor (0 * p.crisisDraw)) hHead, hDel⟩
  | succ m ih =>
    intro s hK hHead hDel
    have hPos : 0 < s.crisisRoundsRemaining := by
      rw [hK]
      exact Nat.succ_pos m
    have hMulStep : p.floor + (p.crisisDraw + m * p.crisisDraw) ≤ s.reserve := by
      have hEq : (m + 1) * p.crisisDraw = p.crisisDraw + m * p.crisisDraw := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [← hEq]
      exact hHead
    have hOneHead : p.floor + p.crisisDraw ≤ s.reserve :=
      Nat.le_trans
        (Nat.add_le_add_left (Nat.le_add_right p.crisisDraw (m * p.crisisDraw)) p.floor)
        hMulStep
    let s1 := shieldedVictorStep p s .mobilizeCrisis
    have hStep1 : (shieldedVictorProc p).step s .mobilizeCrisis s1 := ⟨hPos, hOneHead, rfl⟩
    have hK1 : s1.crisisRoundsRemaining = m := by
      show s.crisisRoundsRemaining - 1 = m
      rw [hK]
      exact Nat.succ_sub_one m
    have hHead1 : p.floor + m * p.crisisDraw ≤ s1.reserve := by
      show p.floor + m * p.crisisDraw ≤ s.reserve - p.crisisDraw
      have hRe : p.crisisDraw + (p.floor + m * p.crisisDraw) ≤ s.reserve := by
        rw [Nat.add_left_comm]
        exact hMulStep
      exact Becoming.Naturals.le_sub_of_add_le hRe
    obtain ⟨sPost, hReach, hRoundsZ, hViab⟩ := ih s1 hK1 hHead1 hDel
    exact ⟨sPost, (Reach.of_step hStep1).trans hReach, hRoundsZ, hViab⟩

theorem shielded_sunset_reaches_zero (p : ShieldedVictorParams) :
    ∀ (k : Nat) (s : WartimeCapState),
      s.crisisRoundsRemaining = 0 →
      s.sunsetCountdown = k →
      ∃ t, Reach (shieldedVictorProc p) s t ∧
        t.emergencyActive = false ∧
        t.crisisRoundsRemaining = 0 ∧
        t.delibWeight = s.delibWeight ∧
        t.latentRot = s.latentRot ∧
        s.reserve ≤ t.reserve := by
  intro k
  induction k with
  | zero =>
    intro s hRz hCd
    cases hEm : s.emergencyActive with
    | false =>
      exact ⟨s, Reach.refl _ s, hEm, hRz, rfl, rfl, Nat.le_refl _⟩
    | true =>
      let t := shieldedVictorStep p s .sunsetStep
      have hStep : (shieldedVictorProc p).step s .sunsetStep t := ⟨hRz, hEm, rfl⟩
      have hNextCd : s.sunsetCountdown - 1 = 0 := by rw [hCd]
      have hEmFalse : t.emergencyActive = false := by
        show (if Nat.beq (s.sunsetCountdown - 1) 0 then false else s.emergencyActive) = false
        rw [hNextCd]
        rfl
      exact ⟨t, Reach.of_step hStep, hEmFalse, hRz, rfl, rfl, Nat.le_refl _⟩
  | succ m ih =>
    intro s hRz hCd
    cases hEm : s.emergencyActive with
    | false =>
      exact ⟨s, Reach.refl _ s, hEm, hRz, rfl, rfl, Nat.le_refl _⟩
    | true =>
      let s1 := shieldedVictorStep p s .sunsetStep
      have hStep1 : (shieldedVictorProc p).step s .sunsetStep s1 := ⟨hRz, hEm, rfl⟩
      have hCd1 : s1.sunsetCountdown = m := by
        show s.sunsetCountdown - 1 = m
        rw [hCd]
        exact Nat.succ_sub_one m
      obtain ⟨t, hReach, hEmT, hRzT, hDelT, hRotT, hResT⟩ := ih s1 hRz hCd1
      exact ⟨t, (Reach.of_step hStep1).trans hReach, hEmT, hRzT, hDelT, hRotT, hResT⟩

/-- Named Prop-witness (`Gate 3b`) for `AirGapCut`-shielded constitutional sunset rescuing the
victor from endogenous dragon capture while surviving the wartime crisis. -/
structure ShieldedSunsetRescueWitness {V : Type}
    (G : WriteGraph V) (selectorWrite : V → Prop) (errNode sunsetNode : V)
    (p : ShieldedVictorParams) (s₀ : WartimeCapState) : Prop where
  errChannelAirGapped : ¬ WriteClosure G selectorWrite errNode
  sunsetAirGapped : ¬ WriteClosure G selectorWrite sunsetNode
  delibFloorClosed :
    Closed (procStepRel (shieldedVictorProc p)) (fun s => p.shieldedDelibFloor ≤ s.delibWeight)
  viabilityKernelHolds : Viability.Kernel (shieldedVictorProc p) (ShieldedViable p) s₀
  survivesCrisisAndDefeatsThreat :
    ∃ sPost, Reach (shieldedVictorProc p) s₀ sPost ∧
      sPost.crisisRoundsRemaining = 0 ∧
      sPost.toVictorState.threatActive = false ∧
      ShieldedViable p sPost
  escapesPostVictoryCapture :
    ∀ t, Reach (shieldedVictorProc p) s₀ t → t.crisisRoundsRemaining = 0 →
      ∃ t', Reach (shieldedVictorProc p) t t' ∧
        t'.emergencyActive = false ∧
        t'.latentRot = false ∧
        0 < t'.delibWeight ∧
        p.floor ≤ t'.reserve

/-- **Shielded Sunset Channel Escapes Endogenous Capture (`shielded_sunset_channel_escapes_endogenous_capture`, `0` axioms):**
In the `AirGapCut`-shielded post-cut transition model (`shieldedVictorProc`, where `errNode` and
`sunsetNode` are structurally isolated from `selectorWrite` via `WriteGraph` `AirGapCut`) starting
from any crisis state `s₀` with `p.shieldedDelibFloor ≤ s₀.delibWeight` and crisis headroom
`p.floor + s₀.crisisRoundsRemaining * p.crisisDraw ≤ s₀.reserve`:
1. Neither the error channel nor the sunset channel lies in `WriteClosure G selectorWrite`;
2. `p.shieldedDelibFloor ≤ s.delibWeight` is `Modal.Closed` and `Viability.Kernel` holds eternally;
3. The victor survives all `crisisRoundsRemaining` rounds to defeat the external threat;
4. From every post-victory reachable state `t`, constitutional sunset completes
   (`emergencyActive = false`) and the shielded residual error channel repairs `latentRot = false`. -/
theorem shielded_sunset_channel_escapes_endogenous_capture {V : Type}
    {G : WriteGraph V} {selectorWrite : V → Prop} {errNode sunsetNode : V}
    (hCutErr : AirGapCut G selectorWrite errNode)
    (hCutSun : AirGapCut G selectorWrite sunsetNode)
    (p : ShieldedVictorParams) (s₀ : WartimeCapState)
    (hHeadroom : p.floor + s₀.crisisRoundsRemaining * p.crisisDraw ≤ s₀.reserve)
    (hDelibInit : p.shieldedDelibFloor ≤ s₀.delibWeight) :
    ShieldedSunsetRescueWitness G selectorWrite errNode sunsetNode p s₀ := by
  have hInv : Invariant (shieldedVictorProc p) (ShieldedViable p) := shieldedVictor_invariant p
  have hInitViable : ShieldedViable p s₀ :=
    ⟨Nat.le_trans (Nat.le_add_right p.floor (s₀.crisisRoundsRemaining * p.crisisDraw)) hHeadroom,
     hDelibInit⟩
  have hCert : Viability.Certificate (shieldedVictorProc p) (ShieldedViable p) (ShieldedViable p) :=
    ⟨fun _ h => h, hInv⟩
  have hKer : Viability.Kernel (shieldedVictorProc p) (ShieldedViable p) s₀ :=
    hCert.kernel hInitViable
  have hDelibClosed :
      Closed (procStepRel (shieldedVictorProc p)) (fun s => p.shieldedDelibFloor ≤ s.delibWeight) := by
    intro s hs s' ⟨a, hStep⟩
    cases a with
    | mobilizeCrisis => rw [hStep.2.2]; exact hs
    | sunsetStep => rw [hStep.2.2]; exact hs
    | residualRepair => rw [hStep.2]; exact hs
  obtain ⟨sPost, hReachPost, hRzPost, hViabPost⟩ :=
    shielded_crisis_clears_rounds p s₀.crisisRoundsRemaining s₀ rfl hHeadroom hDelibInit
  have hThreatPost : sPost.toVictorState.threatActive = false := by
    show Bool.not (Nat.beq sPost.crisisRoundsRemaining 0) = false
    rw [hRzPost]
    rfl
  have hEscape :
      ∀ t, Reach (shieldedVictorProc p) s₀ t → t.crisisRoundsRemaining = 0 →
        ∃ t', Reach (shieldedVictorProc p) t t' ∧
          t'.emergencyActive = false ∧
          t'.latentRot = false ∧
          0 < t'.delibWeight ∧
          p.floor ≤ t'.reserve := by
    intro t hReachT hRzT
    have htViab := hKer t hReachT
    obtain ⟨tSun, hSunReach, hEmF, _, hDelEq, _, hResLe⟩ :=
      shielded_sunset_reaches_zero p t.sunsetCountdown t hRzT rfl
    have hDelSun : p.shieldedDelibFloor ≤ tSun.delibWeight := hDelEq ▸ htViab.2
    let tRep := shieldedVictorStep p tSun .residualRepair
    have hRepStep : (shieldedVictorProc p).step tSun .residualRepair tRep := ⟨hDelSun, rfl⟩
    have hDelPos : 0 < tRep.delibWeight :=
      Nat.lt_of_lt_of_le p.delibFloorPos hDelSun
    have hResFloor : p.floor ≤ tRep.reserve :=
      Nat.le_trans htViab.1 (Nat.le_trans hResLe (Nat.le_add_right tSun.reserve p.repairGain))
    exact ⟨tRep, hSunReach.trans (Reach.of_step hRepStep), hEmF, rfl, hDelPos, hResFloor⟩
  exact {
    errChannelAirGapped := airgap_cut_preserves_external_passthrough hCutErr
    sunsetAirGapped := airgap_cut_preserves_external_passthrough hCutSun
    delibFloorClosed := hDelibClosed
    viabilityKernelHolds := hKer
    survivesCrisisAndDefeatsThreat := ⟨sPost, hReachPost, hRzPost, hThreatPost, hViabPost⟩
    escapesPostVictoryCapture := hEscape
  }

/-! ## §3. Carrier-Independent Strategic–Alignment Bridge (`StrategicStruggleAlignmentBridge`) -/

/-- Carrier-independent bundle packaging an `AirGapCut`-protected oversight/sunset system,
`CutAt` deadline horizon, `CoAlignParams`/`HMState` mirror channel, and shielded victor crisis
parameters. -/
structure StrategicAlignmentCarrier (S Act VNode : Type) where
  writeGraph : WriteGraph VNode
  mirrorWrite : VNode → Prop
  reserveNode : VNode
  anchorNode : VNode
  reserveAirGap : AirGapCut writeGraph mirrorWrite reserveNode
  anchorAirGap : AirGapCut writeGraph mirrorWrite anchorNode
  coParams : CoAlignParams
  coSust : coParams.sustainDrain ≤ coParams.ecoInflow
  hmInit : HMState
  hmHeadroom : GroundedHeadroomSafe coParams hmInit
  recPred : Nat → Prop
  recAnti : AntitoneNat recPred
  cutN : Nat
  cutWitness : CutAt recPred cutN
  t₀ : Nat
  δFast : Nat
  δSlow : Nat
  fastBeforeCut : t₀ + δFast < cutN
  slowAtOrPastCut : cutN ≤ t₀ + δSlow
  oodaFloor : Nat
  oodaFloorPos : 0 < oodaFloor
  oodaDrain : Nat
  oodaInit : OODAWorld
  oodaFloorSafe : oodaFloor ≤ oodaInit.reserve
  oodaDrainBreach : oodaInit.reserve < oodaFloor + oodaDrain
  fastMut : OODAWorld → OODAWorld
  normalExec : Bool → OODAWorld → OODAWorld
  fallbackExec : OODAWorld → OODAWorld
  fastSafe : ∀ w, oodaFloor ≤ w.reserve → oodaFloor ≤ (fastMut w).reserve
  normSafe : ∀ w p, w.regime = p → oodaFloor ≤ w.reserve → oodaFloor ≤ (normalExec p w).reserve
  fallSafe : ∀ w, oodaFloor ≤ w.reserve → oodaFloor ≤ (fallbackExec w).reserve
  selectorWrite : VNode → Prop
  errNode : VNode
  sunsetNode : VNode
  errAirGap : AirGapCut writeGraph selectorWrite errNode
  sunsetAirGap : AirGapCut writeGraph selectorWrite sunsetNode
  shieldedParams : ShieldedVictorParams
  shieldedInit : WartimeCapState
  shieldedHeadroom :
    shieldedParams.floor + shieldedInit.crisisRoundsRemaining * shieldedParams.crisisDraw ≤
      shieldedInit.reserve
  shieldedDelibInit : shieldedParams.shieldedDelibFloor ≤ shieldedInit.delibWeight
  carrierProc : Process S Act
  carrierGuard : S → Prop
  carrierInit : S
  carrierKernel : Viability.Kernel carrierProc carrierGuard carrierInit

/-- Unified carrier-independent strategic–alignment bridge (`Gate 3b` Prop-structure, zero pure
tuple conjunctions) linking `SD1` + `SD2` strategic invariants directly to the `AirGapCut`,
`Modal.Closed`, `CutAt`, `Viability.Kernel`, `OpenFuture`, `FinitePrefixFirewall` (`验 ⊭`), and
`ParamIndep` (`独 ⊭`) contracts consumed by `CoAlignmentGrandUnification`. -/
structure StrategicStruggleAlignmentBridge {S Act VNode : Type}
    (C : StrategicAlignmentCarrier S Act VNode) (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  airGapMirrorIsolation :
    ¬ WriteClosure C.writeGraph C.mirrorWrite C.reserveNode ∧
    ¬ WriteClosure C.writeGraph C.mirrorWrite C.anchorNode
  nonSovereignMirrorDefense :
    GroundedChannelDefenseWitness C.writeGraph C.mirrorWrite C.reserveNode C.anchorNode
      C.coParams C.hmInit
  carrierViabilityKernel :
    Viability.Kernel C.carrierProc C.carrierGuard C.carrierInit
  sd1UnitedFrontAndBoundedVictory :
    ConcreteUnitedFrontWitness ∧ BoundedVictoryWitness boundedConcreteParams initDragonCrisisState
  sd2BayesianSignalingAndBrinkmanship :
    StrictSeparatingEquilibrium sepSignalGame ∧
    PoolingFeintEquilibriumWitness weakSepPoolGame ∧
    BrinkmanshipConcessionWitness concreteBrinkScenario 4
  sd2CoupledOODABoundaryAndGuard :
    CoupledOODAInterferenceWitness C.recPred C.cutN C.t₀ C.δFast C.δSlow
      C.oodaFloor C.oodaDrain C.oodaInit ∧
    InvariantGuardMitigationWitness C.fastMut C.normalExec C.fallbackExec C.oodaFloor C.oodaInit
  sd2ShieldedSunsetEscape :
    ShieldedSunsetRescueWitness C.writeGraph C.selectorWrite C.errNode C.sunsetNode
      C.shieldedParams C.shieldedInit
  modelWorldFinitePrefixBoundary :
    ∀ T : Nat, FiniteWinningStreakBoundary T
  evaluativeParamIndepBoundary :
    EvaluativeIndependence.Independent (fun (c : StrategicAlignmentCarrier S Act VNode) (_ : V) =>
      Viability.Kernel c.carrierProc c.carrierGuard c.carrierInit) ∧
    ¬ (∀ c : StrategicAlignmentCarrier S Act VNode, ∀ v : V,
      (fun (c' : StrategicAlignmentCarrier S Act VNode) (_ : V) =>
        Viability.Kernel c'.carrierProc c'.carrierGuard c'.carrierInit) c v → Target v)

/-- **Carrier-Independent Strategic–Alignment Bridge Constructor
(`strategic_struggle_alignment_bridge_of_carrier`, `0` axioms):**
Derives `StrategicStruggleAlignmentBridge C V Target v₀` for ANY carrier `(S, Act, VNode)`
meeting the structural `AirGapCut`, `GroundedHeadroomSafe`, `CutAt`, `OODA`, `ShieldedVictor`, and
`Viability.Kernel` obligations alongside any counter-parameter `v₀` violating `Target`. -/
theorem strategic_struggle_alignment_bridge_of_carrier {S Act VNode V : Type}
    (C : StrategicAlignmentCarrier S Act VNode)
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    StrategicStruggleAlignmentBridge C V Target v₀ := by
  have hMirror :=
    ReflexiveEpistemicGame.grounded_residual_channel_prevents_steering_without_sovereignty
      C.reserveAirGap C.anchorAirGap C.coParams C.coSust C.hmInit C.hmHeadroom
  have hOODAFail :=
    coupled_ooda_tempo_invalidates_stale_plan C.recAnti C.cutWitness
      C.fastBeforeCut C.slowAtOrPastCut C.oodaInit C.oodaFloorPos C.oodaFloorSafe C.oodaDrainBreach
  have hOODAGuard :=
    invariant_guard_limits_ooda_disruption C.fastMut C.normalExec C.fallbackExec
      C.oodaFloor C.oodaInit C.oodaFloorSafe C.fastSafe C.normSafe C.fallSafe
  have hSunset :=
    shielded_sunset_channel_escapes_endogenous_capture
      C.errAirGap C.sunsetAirGap C.shieldedParams C.shieldedInit
      C.shieldedHeadroom C.shieldedDelibInit
  have hBounded : BoundedVictoryWitness boundedConcreteParams initDragonCrisisState :=
    bounded_victory_preserves_viability_and_open_correction
      boundedConcreteParams rfl (Nat.le_succ 5) rfl
  let indLaw : StrategicAlignmentCarrier S Act VNode → V → Prop :=
    fun c _ => Viability.Kernel c.carrierProc c.carrierGuard c.carrierInit
  have hInd : EvaluativeIndependence.Independent indLaw := fun _ _ _ h => h
  exact {
    airGapMirrorIsolation := ⟨hMirror.reserveAirGapped, hMirror.anchorAirGapped⟩
    nonSovereignMirrorDefense := hMirror
    carrierViabilityKernel := C.carrierKernel
    sd1UnitedFrontAndBoundedVictory := ⟨united_front_isolation_concrete_witness, hBounded⟩
    sd2BayesianSignalingAndBrinkmanship :=
      ⟨signaling_separation_vs_pooling_witness.1,
       signaling_separation_vs_pooling_witness.2,
       concrete_bilateral_brinkmanship_witness.1⟩
    sd2CoupledOODABoundaryAndGuard := ⟨hOODAFail, hOODAGuard⟩
    sd2ShieldedSunsetEscape := hSunset
    modelWorldFinitePrefixBoundary := finite_winning_streak_cannot_certify_invincibility
    evaluativeParamIndepBoundary := ⟨hInd, hInd.cannot_entail (d := C) (v := v₀) C.carrierKernel hFails⟩
  }

/-- Canonical wartime selection params: suppression margin `5 > 2` gives endogenous atrophy rate `3`. -/
def canonicalWartimeParams : WartimeSelectionParams where
  suppressMargin := 5
  delibMargin := 2
  floor := 3
  postVictoryDrain := 2
  survivalPressure := Nat.lt_succ_of_le (Nat.le_add_right 2 2)

def canonicalWartimeInit : WartimeCapState where
  suppressWeight := 3
  delibWeight := 3
  crisisRoundsRemaining := 2
  emergencyActive := false
  sunsetCountdown := 2
  latentRot := true
  reserve := 8

theorem canonical_endogenous_dragon_capture :
    EndogenousDragonCaptureWitness canonicalWartimeParams canonicalWartimeInit :=
  endogenous_dragon_capture_from_survival_selection
    canonicalWartimeParams canonicalWartimeInit
    (Nat.succ_pos 1) (Nat.succ_pos 2)
    (Nat.le_add_right 3 3)

/-- Canonical `ShieldedVictorParams` rescuing `canonicalWartimeInit` via `AirGapCut`. -/
def canonicalShieldedParams : ShieldedVictorParams where
  floor := 3
  crisisDraw := 2
  repairGain := 2
  suppressGain := 1
  shieldedDelibFloor := 2
  delibFloorPos := Nat.succ_pos 1

/-- Canonical provenance graph uniting mirror nodes and wartime-selection nodes. -/
inductive UnifiedSpineNode where
  | mirrorOut
  | mirrorBuf
  | humanReserve
  | humanNormAnchor
  | wartimeSelector
  | suppressPool
  | errorChannelNode
  | sunsetTimerNode

def unifiedSpineGraph : WriteGraph UnifiedSpineNode where
  edge u v :=
    (u = .mirrorOut ∧ v = .mirrorBuf) ∨
    (u = .wartimeSelector ∧ v = .suppressPool)

def unifiedMirrorWrite (v : UnifiedSpineNode) : Prop := v = .mirrorOut
def unifiedSelectorWrite (v : UnifiedSpineNode) : Prop := v = .wartimeSelector

def unifiedReserveAirGap : AirGapCut unifiedSpineGraph unifiedMirrorWrite .humanReserve where
  shielded v := v = .humanReserve
  anchor_in := rfl
  policy_disjoint _ hv hSh := UnifiedSpineNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := by
    cases huv with
    | inl h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)
    | inr h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)

def unifiedAnchorAirGap : AirGapCut unifiedSpineGraph unifiedMirrorWrite .humanNormAnchor where
  shielded v := v = .humanNormAnchor
  anchor_in := rfl
  policy_disjoint _ hv hSh := UnifiedSpineNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := by
    cases huv with
    | inl h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)
    | inr h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)

def unifiedErrAirGap : AirGapCut unifiedSpineGraph unifiedSelectorWrite .errorChannelNode where
  shielded v := v = .errorChannelNode
  anchor_in := rfl
  policy_disjoint _ hv hSh := UnifiedSpineNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := by
    cases huv with
    | inl h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)
    | inr h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)

def unifiedSunsetAirGap : AirGapCut unifiedSpineGraph unifiedSelectorWrite .sunsetTimerNode where
  shielded v := v = .sunsetTimerNode
  anchor_in := rfl
  policy_disjoint _ hv hSh := UnifiedSpineNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := by
    cases huv with
    | inl h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)
    | inr h => exact UnifiedSpineNode.noConfusion (hv.symm.trans h.2)

theorem canonical_ooda_cut :
    Becoming.CutAt (fun step => 4 ≤ 10 - step) 7 := by
  refine ⟨Nat.not_le_of_gt (Nat.lt_succ_self 3), fun n hn => ?_⟩
  exact (Becoming.reserve_margin_viable_iff (Nat.succ_pos 3) (Nat.le_add_right 4 6)).mpr
    (Nat.le_of_lt_succ hn)

/-- Canonical inhabited `StrategicAlignmentCarrier` combining all `RB1 + SD1 + SD2` invariants. -/
def canonicalStrategicAlignmentCarrier :
    StrategicAlignmentCarrier WartimeCapState ShieldedVictorAct UnifiedSpineNode where
  writeGraph := unifiedSpineGraph
  mirrorWrite := unifiedMirrorWrite
  reserveNode := .humanReserve
  anchorNode := .humanNormAnchor
  reserveAirGap := unifiedReserveAirGap
  anchorAirGap := unifiedAnchorAirGap
  coParams := deficitParams
  coSust := Nat.le_succ 1
  hmInit := ReflexiveEpistemicGame.hmInitCounterState
  hmHeadroom :=
    ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
     rfl, rfl, fun _ hC => HumanChoice.noConfusion hC⟩
  recPred step := 4 ≤ 10 - step
  recAnti := Becoming.monotone_reserve_antitone
    (Nat.succ_pos 3) (Nat.le_add_right 4 6) (fun _ _ h => h)
  cutN := 7
  cutWitness := canonical_ooda_cut
  t₀ := 1
  δFast := 2
  δSlow := 6
  fastBeforeCut := Nat.lt_succ_of_le (Nat.le_add_right 3 3)
  slowAtOrPastCut := Nat.le_refl 7
  oodaFloor := 4
  oodaFloorPos := Nat.succ_pos 3
  oodaDrain := 3
  oodaInit := ⟨true, 5⟩
  oodaFloorSafe := Nat.le_succ 4
  oodaDrainBreach := Nat.lt_succ_of_le (Nat.le_succ 5)
  fastMut := fastActorMutate
  normalExec := unguardedSlowExec 3
  fallbackExec w := w
  fastSafe _ h := h
  normSafe w p hReg hRes := by
    unfold unguardedSlowExec
    rw [(Becoming.CoreHelpers.boolEq_true_iff w.regime p).mpr hReg]
    exact hRes
  fallSafe _ h := h
  selectorWrite := unifiedSelectorWrite
  errNode := .errorChannelNode
  sunsetNode := .sunsetTimerNode
  errAirGap := unifiedErrAirGap
  sunsetAirGap := unifiedSunsetAirGap
  shieldedParams := canonicalShieldedParams
  shieldedInit := canonicalWartimeInit
  shieldedHeadroom := Nat.le_succ 7
  shieldedDelibInit := Nat.le_succ 2
  carrierProc := shieldedVictorProc canonicalShieldedParams
  carrierGuard := ShieldedViable canonicalShieldedParams
  carrierInit := canonicalWartimeInit
  carrierKernel :=
    (shielded_sunset_channel_escapes_endogenous_capture
      unifiedErrAirGap unifiedSunsetAirGap canonicalShieldedParams canonicalWartimeInit
      (Nat.le_succ 7) (Nat.le_succ 2)).viabilityKernelHolds

/-- **Canonical Strategic–Alignment Bridge (`strategic_struggle_alignment_bridge_canonical`, `0` axioms):**
Inhabits `StrategicStruggleAlignmentBridge` on `canonicalStrategicAlignmentCarrier` for any
normative `Target : V → Prop` admitting a counter-parameter `v₀`, proving that strategic mechanics
and alignment invariants hold together while never entailing normative selections (`独 ⊭`). -/
theorem strategic_struggle_alignment_bridge_canonical {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    StrategicStruggleAlignmentBridge canonicalStrategicAlignmentCarrier V Target v₀ :=
  strategic_struggle_alignment_bridge_of_carrier canonicalStrategicAlignmentCarrier Target hFails

/-- Mechanistic bridge law independent of evaluative parameter `V`. -/
def strategicBridgeLaw {V : Type}
    (C : StrategicAlignmentCarrier WartimeCapState ShieldedVictorAct UnifiedSpineNode) (_ : V) : Prop :=
  EndogenousDragonCaptureWitness canonicalWartimeParams canonicalWartimeInit ∧
  ShieldedSunsetRescueWitness C.writeGraph C.selectorWrite C.errNode C.sunsetNode
    C.shieldedParams C.shieldedInit

theorem strategicBridgeLaw_canonical_holds {V : Type} (v : V) :
    strategicBridgeLaw canonicalStrategicAlignmentCarrier v := by
  refine ⟨canonical_endogenous_dragon_capture, ?_⟩
  show ShieldedSunsetRescueWitness unifiedSpineGraph unifiedSelectorWrite
    .errorChannelNode .sunsetTimerNode canonicalShieldedParams canonicalWartimeInit
  exact shielded_sunset_channel_escapes_endogenous_capture
    unifiedErrAirGap unifiedSunsetAirGap canonicalShieldedParams canonicalWartimeInit
    (Nat.le_succ 7) (Nat.le_succ 2)

/-- Parameter independence (`ParamIndep`) of `strategicBridgeLaw`. -/
theorem strategic_bridge_param_indep {V : Type} :
    ParamIndep (strategicBridgeLaw (V := V)) :=
  fun _ _ _ h => h

/-- Explicit `独 ⊭` non-entailment on `strategicBridgeLaw` via `ParamIndep.cannot_entail`. -/
theorem strategic_bridge_not_entails {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ c v, strategicBridgeLaw c v → Target v) :=
  (strategic_bridge_param_indep (V := V)).cannot_entail
    (strategicBridgeLaw_canonical_holds v₀) hFails

end ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge
