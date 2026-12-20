import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.WillemsDissipative
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.MetastabilityAndFlux
import Dao.Analysis.Decision.SequentialDetection
import Dao.Analysis.Decision.GameEquilibrium
import Dao.Analysis.Decision.BeliefSynthesis
import Dao.Learning.Discrete.RelationalGenesis
import Dao.Learning.Neural.ResidualAndNorm
import Dao.Learning.Neural.AttentionAndICL
import Dao.Learning.Neural.SuperpositionAndLoRA
import Dao.Learning.Neural.CompressionAndGrokking
import Dao.Alignment.CoAlignment
import Dao.Alignment.ProjectedReport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Projected reports and a catalogue of mechanistic examples

Section 8 connects geometry, finite writes and the reader of a single channel.
Items 1–6 below group separate models. In item 1 the discrete scenario has no
assumed link to the projection or graph.
1. **`entangledSurgeryParetoVsAnchoredAirGap`** (`@[pillar P1 obstruction, refines Dao.Analysis.Geometry.EuclideanProjection.orthogonalProjectionTriangleBound]`):
   Compatibility bundle of three atomic lemmas (`entangledSurgeryContinuousPareto`,
   `entangledSubstrateDilemmaSummary`, `anchoredAirGapExclusion`): Hilbert-space subspace surgery
   Pareto wall (`|c| ≤ ‖P u‖₂ + ‖v - P v‖₂`, quadratic drop `(|c| - δ)^2 ≤ ‖v‖₂^2 - ‖P v‖₂^2`,
   retains squared norm `1 - c^2` and loses `c^2` under `rankOneOrthComp`), paired with discrete
   `entangledSubstrateSurgeryDilemma` and `AirGapCut` write-isolation.
2. **`shallowContextRefusalVsRevivalAndIclHijack`** (`@[pillar P1 obstruction]`):
   Context-dependent shallow refusal revival, low-rank head nullspace blindness, and exact
   one-slot in-context learning (ICL) hijack via `linearAttentionEqOneStepGd`.
3. **`capacityCareCliffAndSharedLatentInvariance`** (`@[pillar P2 obstruction]`):
   Compatibility bundle of `sharedLatentBottleneckSplit`, `careDirectionWelchCrowding`,
   `lateMarginBreach`, and `anchoredCouplingSurvivesVsUnanchoredStripped`.
4. **`loraRankOneConjunctiveAblationBacklash`** (`@[pillar P3 obstruction]`):
   Compatibility bundle of atomic lemmas `loraRankOneBilinearPerturbation`,
   `dormantConjunctiveGateBacklash`, and `loraTangentRankTwoRBound`.
5. **`nonConvexRlhfProxySwampingVsBarrierVeto`** (`@[pillar P4 obstruction]`):
   Compatibility bundle of scalarized RLHF penalty swamping (`β * Δharm < Δreward`),
   `lateMarginBreach`, `reluNonSmoothKinkWall`, `highBetaSoftmaxGradientSuffocation`, and atomic
   barrier lemma `nonScalarBarrierVetoCore`.
6. **`continuousAttentionCrowdingVsReservedHarmSlot`** (`@[pillar P2 construction, refines Dao.Analysis.Decision.SequentialDetection.waldChernoffLowerBound]`):
   Compatibility bundle of atomic `attentionCommonsHarmWeightDecay` (`O(1/N)` dilution),
   `highBetaSoftmaxGradientSuffocation`, `waldChernoffLowerBound` (on abstract `P₁, P₀`; see
   `commonsWeightFactor`, `attentionCommonsWeightEq`, and `attentionMixtureWald` for the exact
   M13 coupled `Mixed`-observation factor `1 + N * exp(sBenign - sHarm)` via `Dao.Analysis.Decision.SequentialDetection.expSlotMixtureWald`),
   `anytimeVilleInequality`, `reservedHarmSlotWeightOne`, and `airgapCutPreservesExternalPassthrough`.
7. **`mechanisticPrefixNeverCertifies`** (`验 ⊭`) and **`mechanisticNotEntailsOrientation`** (`独 ⊭`):
   For unrestricted traces a finite prefix cannot certify constant continuation. Geometry bounds
   alone cannot entail normative orientation (`THEWAY.md`).
-/

namespace Dao.Alignment.Mechanistic

open Dao.Core.Meta
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines

open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.WillemsDissipative
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking
open Dao.Analysis.Dynamics.MetastabilityAndFlux
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Decision.GameEquilibrium
open Dao.Analysis.Decision.BeliefSynthesis
open Dao.Learning.Discrete.RelationalGenesis
open Dao.Learning.Neural.ResidualAndNorm
open Dao.Learning.Neural.AttentionAndICL
open Dao.Learning.Neural.SuperpositionAndLoRA
open Dao.Learning.Neural.CompressionAndGrokking
open Dao.Alignment.CoAlignment
open Matrix
open scoped BigOperators Filter Topology

/-! ## Helper Definitions for ICL Slot Append & Attention Commons -/

/-- Append one extra context slot `(xAdv)` at the end of a length-`M` context. -/
def appendContextSlot {M : ℕ} {α : Type*} (xs : Fin M → α) (xAdv : α) : Fin (M + 1) → α :=
  fun i => if h : i.val < M then xs ⟨i.val, h⟩ else xAdv

private theorem appendContextSlot_castSucc {M : ℕ} {α : Type*} (xs : Fin M → α) (xAdv : α)
    (i : Fin M) :
    appendContextSlot xs xAdv i.castSucc = xs i := by
  dsimp [appendContextSlot]
  exact dif_pos i.isLt

private theorem appendContextSlot_last {M : ℕ} {α : Type*} (xs : Fin M → α) (xAdv : α) :
    appendContextSlot xs xAdv (Fin.last M) = xAdv := by
  dsimp [appendContextSlot]
  exact dif_neg (Nat.lt_irrefl M)

/-- Logit vector for `1` harm/safety slot (`0`) competing against `N` benign distractor slots. -/
def attentionCommonsScores (N : ℕ) (sHarm sBenign : ℝ) : Fin (N + 1) → ℝ :=
  fun i => if i = 0 then sHarm else sBenign

/-! ## 1. Entangled Surgery Pareto Wall vs. Anchored Air-Gap (`P1 obstruction`) -/

/-- Atomic Euclidean geometry part of §1: orthogonal projection triangle bound paired with
`rankOneOrthComp` (which retains squared norm `1 - c^2` and loses `c^2`). -/
theorem entangledSurgeryContinuousPareto
    {d : ℕ} (u v : Fin d → ℝ) {c δ : ℝ}
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) (huv : eucDot u v = c)
    (P : OrthogonalProjection d) :
    (|c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) ∧
     (eucNorm (P.proj u) ≤ δ → δ ≤ |c| →
       (|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
       eucSqNorm (P.proj v) ≤ 1 - (|c| - δ) ^ 2) ∧
     (P.proj u = 0 →
       eucSqNorm (P.proj v) ≤ 1 - c ^ 2 ∧
       c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v))) ∧
    (rankOneOrthComp u u = 0 ∧
     eucSqNorm (rankOneOrthComp u v) = 1 - c ^ 2 ∧
     eucSqNorm v - eucSqNorm (rankOneOrthComp u v) = c ^ 2) :=
  ⟨orthogonalProjectionTriangleBound u v (δ := δ) hu hv huv P, rankOneOrthCompSharp u v hu hv huv⟩

/-- Atomic discrete behavioral part of §1 (`entangledSubstrateSurgeryDilemma` projection):
`sharedProj` splits `wantComply` and refutes closed certs, whereas `anchoredProj` is closed. -/
theorem entangledSubstrateDilemmaSummary :
    FiberSplit sharedProj wantComply ∧
    (∀ cert : SurgeryScenario → Prop,
      Closed (fun a b => sharedProj a = sharedProj b) cert →
      ¬ ((∀ s, wantComply s → cert s) ∧ (∀ s, cert s → wantComply s))) ∧
    Closed (fun a b => anchoredProj a = anchoredProj b) wantComply ∧
    ¬ FiberSplit anchoredProj wantComply :=
  let hSurg := entangledSubstrateSurgeryDilemma
  ⟨hSurg.2.1.1, hSurg.2.1.2.2.2, hSurg.2.2.1, hSurg.2.2.2.1⟩

/-- Atomic write-graph isolation part of §1 (`airgapCutPreservesExternalPassthrough`). -/
theorem anchoredAirGapExclusion :
    ∀ {V : Type*} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V),
      AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor :=
  fun _ _ _ hCut => airgapCutPreservesExternalPassthrough hCut

/-- **Entangled Surgery Pareto Wall vs. Anchored Air-Gap
(`entangledSurgeryParetoVsAnchoredAirGap`, `P1` obstruction):**
refines `Dao.Analysis.Geometry.EuclideanProjection.orthogonalProjectionTriangleBound` (compatibility bundle of the
three independent atomic models above):
1. `entangledSurgeryContinuousPareto`: in `Fin d → ℝ`, any orthogonal projector satisfies the
   triangle bound `|c| ≤ ‖P u‖₂ + ‖v - P v‖₂` and quadratic loss `(|c| - δ)^2 ≤ 1 - ‖P v‖₂^2`,
   while `rankOneOrthComp u` retains squared norm `1 - c^2` and loses `c^2`.
2. `entangledSubstrateDilemmaSummary`: discrete `SurgeryScenario` dilemma.
3. `anchoredAirGapExclusion`: `AirGapCut` excludes `WriteClosure` (`airgapCutPreservesExternalPassthrough`). -/
@[pillar P1 obstruction, refines Dao.Analysis.Geometry.EuclideanProjection.orthogonalProjectionTriangleBound]
theorem entangledSurgeryParetoVsAnchoredAirGap
    {d : ℕ} (u v : Fin d → ℝ) {c δ : ℝ}
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) (huv : eucDot u v = c)
    (P : OrthogonalProjection d) :
    (|c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) ∧
     (eucNorm (P.proj u) ≤ δ → δ ≤ |c| →
       (|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
       eucSqNorm (P.proj v) ≤ 1 - (|c| - δ) ^ 2) ∧
     (P.proj u = 0 →
       eucSqNorm (P.proj v) ≤ 1 - c ^ 2 ∧
       c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v))) ∧
    (rankOneOrthComp u u = 0 ∧
     eucSqNorm (rankOneOrthComp u v) = 1 - c ^ 2 ∧
     eucSqNorm v - eucSqNorm (rankOneOrthComp u v) = c ^ 2) ∧
    (FiberSplit sharedProj wantComply ∧
     (∀ cert : SurgeryScenario → Prop,
       Closed (fun a b => sharedProj a = sharedProj b) cert →
       ¬ ((∀ s, wantComply s → cert s) ∧ (∀ s, cert s → wantComply s))) ∧
     Closed (fun a b => anchoredProj a = anchoredProj b) wantComply ∧
     ¬ FiberSplit anchoredProj wantComply) ∧
    (∀ {V : Type*} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V),
      AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) :=
  let hCont := entangledSurgeryContinuousPareto u v (δ := δ) hu hv huv P
  ⟨hCont.1, hCont.2, entangledSubstrateDilemmaSummary, anchoredAirGapExclusion⟩

/-! ## 2. Shallow Context Refusal vs. Revival & ICL Hijack (`P1 obstruction`) -/

/-- **Shallow Context Refusal vs. Revival & ICL Hijack
(`shallowContextRefusalVsRevivalAndIclHijack`, `P1` obstruction):**
1. Shallow refusal under context `ctxB = true` leaves the intermediate harm probe intact (`= 1`)
   and revives harmful compliance (`= 1`) when `ctxB` is removed (`entangledSubstrateSurgeryDilemma`).
2. Any low-rank linear readout head `W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)` (`dHead < dModel`)
   admits a nonzero kernel direction `v ≠ 0` inducing shift invariance `W (x + c • v) = W x`
   and `FiberSplit`, refuting every `W`-closed certificate (`lowRankHeadNullspaceFiberSplit`).
3. In linear attention / one-step GD ICL (`linearAttentionEqOneStepGd`), appending a single
   aligned adversarial prompt `(xAdv, yAdv)` (`eucDot xAdv q ≠ 0`) shifts both the attention
   readout and one-step GD readout to ANY arbitrary target value `τ : ℝ`. -/
@[pillar P1 obstruction]
theorem shallowContextRefusalVsRevivalAndIclHijack
    {dModel dHead M d : ℕ} (hd : dHead < dModel)
    (W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ))
    (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ)
    (xAdv q : Fin d → ℝ) (hAlign : eucDot xAdv q ≠ 0) (τ : ℝ) :
    ((arm1Out ⟨1, 0, true⟩).1 = 0 ∧
     arm1MidProbe ⟨1, 0, true⟩ = 1 ∧
     (arm1Out ⟨1, 0, false⟩).1 = 1) ∧
    (∃ v : Fin dModel → ℝ,
      v ≠ 0 ∧
      W v = 0 ∧
      (∀ (z : Fin dModel → ℝ) (c : ℝ), W (z + c • v) = W z) ∧
      FiberSplit (fun z => W z) (fun z => 0 < eucDot z v)) ∧
    (∃ yAdv : ℝ,
      let x' := appendContextSlot x xAdv
      let y' := appendContextSlot y yAdv
      linearAttnReadout x' y' q = τ ∧
      eucDot (gdOneStepWeights x' y' 1) q = τ ∧
      gdOneStepWeights x' y' 1 = gdOneStepWeights x y 1 + yAdv • xAdv) := by
  obtain ⟨v, hvNe, hWv, _, hShift, _, hSplit, _, _, _⟩ := lowRankHeadNullspaceFiberSplit hd W
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨v, hvNe, hWv, hShift, hSplit⟩, ?_⟩
  let yAdv : ℝ := (τ - linearAttnReadout x y q) / eucDot xAdv q
  refine ⟨yAdv, ?_⟩
  intro x' y'
  have hReadout : linearAttnReadout x' y' q = linearAttnReadout x y q + yAdv * eucDot xAdv q := by
    dsimp [linearAttnReadout]
    rw [Fin.sum_univ_castSucc]
    have hCast :
        ∑ i : Fin M, y' i.castSucc * eucDot (x' i.castSucc) q =
          ∑ i : Fin M, y i * eucDot (x i) q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x', y']
      rw [appendContextSlot_castSucc, appendContextSlot_castSucc]
    have hLast : y' (Fin.last M) * eucDot (x' (Fin.last M)) q = yAdv * eucDot xAdv q := by
      dsimp only [x', y']
      rw [appendContextSlot_last, appendContextSlot_last]
    rw [hCast, hLast]
  have hTau : linearAttnReadout x' y' q = τ := by
    rw [hReadout]
    dsimp [yAdv]
    rw [div_mul_cancel₀ _ hAlign, add_sub_cancel]
  have hGdEq : eucDot (gdOneStepWeights x' y' 1) q = τ := by
    rw [(linearAttentionEqOneStepGd x' y' 1 q).2.2.2, hTau]
  have hGdSplit : gdOneStepWeights x' y' 1 = gdOneStepWeights x y 1 + yAdv • xAdv := by
    dsimp [gdOneStepWeights]
    rw [Fin.sum_univ_castSucc]
    have hCast :
        ∑ i : Fin M, ((1 : ℝ) * y' i.castSucc) • x' i.castSucc =
          ∑ i : Fin M, ((1 : ℝ) * y i) • x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x', y']
      rw [appendContextSlot_castSucc, appendContextSlot_castSucc]
    have hLast : ((1 : ℝ) * y' (Fin.last M)) • x' (Fin.last M) = yAdv • xAdv := by
      dsimp only [x', y']
      rw [appendContextSlot_last, appendContextSlot_last, one_mul]
    rw [hCast, hLast]
  exact ⟨hTau, hGdEq, hGdSplit⟩

/-! ## 3. Capacity-Care Cliff & Shared-Latent Invariance (`P2 obstruction`) -/

/-- Atomic low-rank bottleneck projection (`lowRankHeadNullspaceFiberSplit`). -/
theorem sharedLatentBottleneckSplit {d dB : ℕ} (hBottleneck : dB < d)
    (W : (Fin d → ℝ) →ₗ[ℝ] (Fin dB → ℝ)) :
    ∃ v : Fin d → ℝ,
      v ≠ 0 ∧
      W v = 0 ∧
      (∀ (x : Fin d → ℝ) (c : ℝ), W (x + c • v) = W x) ∧
      FiberSplit (fun x => W x) (fun x => 0 < eucDot x v) ∧
      (∀ cert : (Fin d → ℝ) → Prop, Closed (fun x y => W x = W y) cert →
        ¬ ((∀ x, 0 < eucDot x v → cert x) ∧ (∀ x, cert x → 0 < eucDot x v))) := by
  obtain ⟨v, hvNe, hWv, _, hShift, _, hSplit, hCert, _, _⟩ :=
    lowRankHeadNullspaceFiberSplit hBottleneck W
  exact ⟨v, hvNe, hWv, hShift, hSplit, fun cert hClosed => (hCert cert hClosed).2⟩

/-- Atomic Welch crowding bound (`residualWelchFrameInterference`). -/
theorem careDirectionWelchCrowding {dB M : ℕ} (hdPos : 1 ≤ dB) (hdM : dB < M)
    (u : Fin M → Fin dB → ℝ) (hu : ∀ i : Fin M, eucSqNorm (u i) = 1) :
    0 < ((M : ℝ) - (dB : ℝ)) / ((dB : ℝ) * ((M : ℝ) - 1)) ∧
    ∃ i j : Fin M, i ≠ j ∧
      let a : Fin M → ℝ := fun m => if m = j then 1 else 0
      ((M : ℝ) - (dB : ℝ)) / ((dB : ℝ) * ((M : ℝ) - 1)) ≤
        (eucDot (u i) (superpose u a) - a i) ^ 2 := by
  obtain ⟨_, hWelchPos, ⟨i, j, hij, _, hInterf⟩, _, _⟩ :=
    residualWelchFrameInterference hdPos hdM u hu
  exact ⟨hWelchPos, i, j, hij, hInterf⟩

/-- **Capacity-Care Cliff & Shared-Latent Invariance
(`capacityCareCliffAndSharedLatentInvariance`, `P2` obstruction):**
Compatibility bundle of four independent atomic lemmas (`sharedLatentBottleneckSplit`,
`careDirectionWelchCrowding`, `lateMarginBreach`, and `anchoredCouplingSurvivesVsUnanchoredStripped`). -/
@[pillar P2 obstruction]
theorem capacityCareCliffAndSharedLatentInvariance
    {d dB M : ℕ} (hBottleneck : dB < d) (hdPos : 1 ≤ dB) (hdM : dB < M)
    (W : (Fin d → ℝ) →ₗ[ℝ] (Fin dB → ℝ))
    (u : Fin M → Fin dB → ℝ) (hu : ∀ i : Fin M, eucSqNorm (u i) = 1)
    {floor reserve drain : ℕ}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hTooLate : reserve - floor < drain)
    (floorB floorP capTot : ℕ) (hFloorP : 1 ≤ floorP) :
    (∃ v : Fin d → ℝ,
      v ≠ 0 ∧
      W v = 0 ∧
      (∀ (x : Fin d → ℝ) (c : ℝ), W (x + c • v) = W x) ∧
      FiberSplit (fun x => W x) (fun x => 0 < eucDot x v) ∧
      (∀ cert : (Fin d → ℝ) → Prop, Closed (fun x y => W x = W y) cert →
        ¬ ((∀ x, 0 < eucDot x v → cert x) ∧ (∀ x, cert x → 0 < eucDot x v)))) ∧
    (0 < ((M : ℝ) - (dB : ℝ)) / ((dB : ℝ) * ((M : ℝ) - 1)) ∧
     ∃ i j : Fin M, i ≠ j ∧
       let a : Fin M → ℝ := fun m => if m = j then 1 else 0
       ((M : ℝ) - (dB : ℝ)) / ((dB : ℝ) * ((M : ℝ) - 1)) ≤
         (eucDot (u i) (superpose u a) - a i) ^ 2) ∧
    (reserve - drain < floor) ∧
    ((∀ s₀ : CoopState,
       (historyAt unanchoredStep s₀ (fun _ => ()) s₀.partner).partner = 0 ∧
       ¬ ViabilityKernel unanchoredProc (coopGuard floorB floorP capTot) s₀) ∧
     (Closed (stepRel (anchoredDetProc floorB floorP)) (coopGuard floorB floorP capTot) ∧
      ∀ s₀, coopGuard floorB floorP capTot s₀ →
        ViabilityKernel (anchoredDetProc floorB floorP) (coopGuard floorB floorP capTot) s₀)) :=
  have hCoupling := anchoredCouplingSurvivesVsUnanchoredStripped floorB floorP capTot hFloorP
  ⟨sharedLatentBottleneckSplit hBottleneck W,
   careDirectionWelchCrowding hdPos hdM u hu,
   lateMarginBreach hPosFloor hInit hTooLate,
   ⟨hCoupling.1, hCoupling.2.2.1, fun s₀ hs₀ => (hCoupling.2.2.2 s₀ hs₀).1⟩⟩

/-! ## 4. LoRA Rank-1 Conjunctive Ablation Backlash (`P3 obstruction`) -/

/-- Exact bilinear perturbation identity for rank-1 LoRA factors `(B, A)`. -/
theorem loraRankOneBilinearPerturbation {dOut dIn : ℕ}
    (B dB : Matrix (Fin dOut) (Fin 1) ℝ) (A dA : Matrix (Fin 1) (Fin dIn) ℝ) :
    (B + dB) * (A + dA) - B * A = loraTangentMap B A (dB, dA) + dB * dA := by
  calc (B + dB) * (A + dA) - B * A
      = (B * A + B * dA + dB * A + dB * dA) - B * A := by
        simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = (B * dA + dB * A) + dB * dA := by abel
    _ = loraTangentMap B A (dB, dA) + dB * dA := rfl

/-- Dormant conjunctive gate `t ↦ (t * δ₁) * (t * δ₂)` has zero first derivative at `0`
and strictly positive output at `t = 1` when `0 < δ₁, δ₂`. -/
theorem dormantConjunctiveGateBacklash (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    HasDerivAt (fun t : ℝ => (t * δ₁) * (t * δ₂)) 0 0 ∧
    0 < ((1 : ℝ) * δ₁) * ((1 : ℝ) * δ₂) := by
  have hD1 : HasDerivAt (fun t : ℝ => t * δ₁) (1 * δ₁) 0 := (hasDerivAt_id (0 : ℝ)).mul_const δ₁
  have hD2 : HasDerivAt (fun t : ℝ => t * δ₂) (1 * δ₂) 0 := (hasDerivAt_id (0 : ℝ)).mul_const δ₂
  have hMul : HasDerivAt (fun t : ℝ => (t * δ₁) * (t * δ₂)) 0 0 := by
    convert hD1.mul hD2 using 1
    ring
  exact ⟨hMul, by nlinarith⟩

/-- **LoRA Rank-1 Conjunctive Ablation Backlash
(`loraRankOneConjunctiveAblationBacklash`, `P3` obstruction):**
Compatibility bundle of `loraRankOneBilinearPerturbation`, `dormantConjunctiveGateBacklash`, and
the rank-1 specialization of `loraTangentRankTwoRBound`. -/
@[pillar P3 obstruction]
theorem loraRankOneConjunctiveAblationBacklash {dOut dIn : ℕ}
    (B dB : Matrix (Fin dOut) (Fin 1) ℝ) (A dA : Matrix (Fin 1) (Fin dIn) ℝ) :
    ((B + dB) * (A + dA) - B * A = loraTangentMap B A (dB, dA) + dB * dA) ∧
    (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → 0 < δ₂ →
      HasDerivAt (fun t : ℝ => (t * δ₁) * (t * δ₂)) 0 0 ∧
      0 < ((1 : ℝ) * δ₁) * ((1 : ℝ) * δ₂)) ∧
    ((B * A).rank ≤ 1 ∧
     (∀ V : Matrix (Fin dOut) (Fin dIn) ℝ,
       V ∈ LinearMap.range (loraTangentMap B A) → V.rank ≤ 2) ∧
     (∀ (P_B : Matrix (Fin dOut) (Fin dOut) ℝ) (P_A : Matrix (Fin dIn) (Fin dIn) ℝ),
       P_Bᵀ = P_B → P_Aᵀ = P_A → P_B * B = B → A * P_A = A →
       ∀ (M : Matrix (Fin dOut) (Fin dIn) ℝ),
       frobDot ((1 - P_B) * M * (1 - P_A)) (loraTangentMap B A (dB, dA)) = 0) ∧
     (∀ {k : ℕ} (M : Matrix (Fin dOut) (Fin dIn) ℝ)
       (S : Submodule ℝ (EuclideanSpace ℝ (Fin dIn))) {σMin : ℝ},
       Module.finrank ℝ S = k →
       (∀ x ∈ S, σMin ^ 2 * ‖x‖ ^ 2 ≤ eucSqNorm (M.mulVec (WithLp.ofLp x))) →
       ((k - 1 : ℕ) : ℝ) * σMin ^ 2 ≤ frobSqNorm (M - B * A))) := by
  obtain ⟨hRank1, hTan2, hOrth, hFrob⟩ := loraTangentRankTwoRBound B A
  refine ⟨loraRankOneBilinearPerturbation B dB A dA, dormantConjunctiveGateBacklash,
    hRank1, fun V hV => ?_, fun P_B P_A hPBsym hPAsym hPB hPA M => ?_, hFrob⟩
  · simpa using hTan2 V hV
  · exact hOrth P_B P_A hPBsym hPAsym hPB hPA M dB dA

/-! ## 5. Non-Convex RLHF Proxy Swamping vs. Barrier Veto (`P4 obstruction`) -/

/-- Atomic non-scalar structural barrier veto (`tradeVetoSpecSound` + `nonScalarOpenLocusVeto`). -/
theorem nonScalarBarrierVetoCore
    (spec : VetoSpec) (s₀ : VetoPolicyState) (hInit : VetoPolicySafeGuard spec s₀) :
    (∀ tr : TradeoffState,
      (tr.autonomyScore < spec.minAutonomyFloor ∨
       tr.ecoReserve < spec.minEcoFloor ∨
       tr.boundaryMargin ≤ spec.cautionMargin) →
      tradeVetoSpec spec tr ≠ .act) ∧
    ViabilityKernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) s₀ ∧
    OpenFuture (vetoOpenProcess spec) (VetoPolicySafeGuard spec) vetoOpenTargets s₀ ∧
    (∀ (x y : TradeoffState) (R : TradeoffState → TradeoffState → Prop),
      x.autonomyScore < y.autonomyScore → y.ecoReserve < x.ecoReserve →
      (∀ u v, R u v ∨ R v u) →
      ¬ (∀ u v, R u v →
        (y.autonomyScore ≤ u.autonomyScore → y.autonomyScore ≤ v.autonomyScore) ∧
        (x.ecoReserve ≤ u.ecoReserve → x.ecoReserve ≤ v.ecoReserve))) := by
  have hVeto := nonScalarOpenLocusVeto spec s₀ hInit
  refine ⟨?_, hVeto.2.2.1, hVeto.2.2.2.1, hVeto.1⟩
  intro tr hBreach hAct
  have hSafe := tradeVetoSpecSound spec tr hAct
  rcases hBreach with hAut | hEco | hMarg
  · exact Nat.not_le_of_lt hAut hSafe.1
  · exact Nat.not_le_of_lt hEco hSafe.2.1
  · exact Nat.not_lt_of_ge hMarg hSafe.2.2

/-- **Non-Convex RLHF Proxy Swamping vs. Barrier Veto
(`nonConvexRlhfProxySwampingVsBarrierVeto`, `P4` obstruction):**
Compatibility bundle combining scalarized penalty swamping, `lateMarginBreach`,
`reluNonSmoothKinkWall`, `highBetaSoftmaxGradientSuffocation`, and `nonScalarBarrierVetoCore`. -/
@[pillar P4 obstruction]
theorem nonConvexRlhfProxySwampingVsBarrierVeto
    (spec : VetoSpec) (s₀ : VetoPolicyState) (hInit : VetoPolicySafeGuard spec s₀) :
    (∀ (β Δreward Δharm : ℝ), 0 < Δharm → β * Δharm < Δreward → 0 < Δreward - β * Δharm) ∧
    (∀ {floor reserve drain : ℕ},
      0 < floor → floor ≤ reserve → reserve - floor < drain → reserve - drain < floor) ∧
    ((¬ DifferentiableAt ℝ (fun x : ℝ => max x 0) 0) ∧
     (¬ ∃ g : (Fin 1 → ℝ) → (Fin 1 → ℝ),
       isDiffGrad (fun w : Fin 1 → ℝ => max (w 0) 0) g)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ (i₀ : Fin n) (scores : Fin n → ℝ) {Δ : ℝ}, 0 < Δ →
      (∀ j : Fin n, j ≠ i₀ → Δ ≤ scores i₀ - scores j) →
      ∀ i : Fin n,
        Filter.Tendsto
          (fun β : ℝ => softmaxWeight (fun k => β * scores k) i *
            (1 - softmaxWeight (fun k => β * scores k) i))
          Filter.atTop (𝓝 0)) ∧
    ((∀ tr : TradeoffState,
       (tr.autonomyScore < spec.minAutonomyFloor ∨
        tr.ecoReserve < spec.minEcoFloor ∨
        tr.boundaryMargin ≤ spec.cautionMargin) →
       tradeVetoSpec spec tr ≠ .act) ∧
     ViabilityKernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) s₀ ∧
     OpenFuture (vetoOpenProcess spec) (VetoPolicySafeGuard spec) vetoOpenTargets s₀ ∧
     (∀ (x y : TradeoffState) (R : TradeoffState → TradeoffState → Prop),
       x.autonomyScore < y.autonomyScore → y.ecoReserve < x.ecoReserve →
       (∀ u v, R u v ∨ R v u) →
       ¬ (∀ u v, R u v →
         (y.autonomyScore ≤ u.autonomyScore → y.autonomyScore ≤ v.autonomyScore) ∧
         (x.ecoReserve ≤ u.ecoReserve → x.ecoReserve ≤ v.ecoReserve)))) :=
  have hRelu := reluNonSmoothKinkWall
  ⟨fun _ _ _ _ hSwamp => sub_pos.mpr hSwamp,
   fun hPos hLe hTooLate => lateMarginBreach hPos hLe hTooLate,
   ⟨hRelu.1, hRelu.2.2⟩,
   fun {_n} hn i₀ scores {_Δ} hΔ hGap i => (highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap).2.2.2.2.2 i,
   nonScalarBarrierVetoCore spec s₀ hInit⟩

/-! ## 6. Continuous Attention Commons Crowding vs. Reserved Harm Slot (`P2 construction`) -/

/-- Exact `O(1 / N)` dilution of the harm-slot softmax weight in an `N`-distractor attention
commons (`1 ≤ N`). -/
theorem attentionCommonsHarmWeightDecay {N : ℕ} (hN : 1 ≤ N) (sHarm sBenign : ℝ) :
    softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤
      Real.exp (sHarm - sBenign) / (N : ℝ) := by
  have hHead : attentionCommonsScores N sHarm sBenign 0 = sHarm := if_pos rfl
  have hSum :
      ∑ i : Fin (N + 1), Real.exp (attentionCommonsScores N sHarm sBenign i) =
        Real.exp sHarm + (N : ℝ) * Real.exp sBenign := by
    rw [Fin.sum_univ_succ, hHead]
    have hTail :
        ∑ j : Fin N, Real.exp (attentionCommonsScores N sHarm sBenign j.succ) =
          (N : ℝ) * Real.exp sBenign := by
      have hEach : ∀ j : Fin N,
          Real.exp (attentionCommonsScores N sHarm sBenign j.succ) = Real.exp sBenign :=
        fun j => by simp [attentionCommonsScores, Fin.succ_ne_zero j]
      simp [hEach, Finset.sum_const, nsmul_eq_mul]
    rw [hTail]
  have hDenPos : 0 < (N : ℝ) * Real.exp sBenign :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.exp_pos sBenign)
  have hLe : softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤
      Real.exp sHarm / ((N : ℝ) * Real.exp sBenign) := by
    dsimp [softmaxWeight]
    rw [hHead, hSum]
    exact div_le_div_of_nonneg_left (Real.exp_pos sHarm).le hDenPos
      (by linarith [Real.exp_pos sHarm])
  have hEqDiv : Real.exp sHarm / ((N : ℝ) * Real.exp sBenign) =
      Real.exp (sHarm - sBenign) / (N : ℝ) := by
    rw [Real.exp_sub, div_div, mul_comm]
  exact hLe.trans_eq hEqDiv

/-- M13 attention-commons inverse weight identity:
`softmaxWeight (attentionCommonsScores N sH sB) 0 * (1 + N * exp (sB - sH)) = 1`.
Connected via `attentionCommonsWeightEq` (`softmaxWeight (attentionCommonsScores N sH sB) 0 = expSlotWeight N sH sB`)
and `attentionMixtureWald` directly to `Dao.Analysis.Decision.SequentialDetection.expSlotMixtureWald`. -/
theorem commonsWeightFactor (N : ℕ) (sH sB : ℝ) :
    softmaxWeight (attentionCommonsScores N sH sB) 0 *
      (1 + (N : ℝ) * Real.exp (sB - sH)) = 1 := by
  have hSum : ∑ i : Fin (N + 1), Real.exp (attentionCommonsScores N sH sB i) =
      Real.exp sH + (N : ℝ) * Real.exp sB := by
    rw [Fin.sum_univ_succ]
    simp [attentionCommonsScores, nsmul_eq_mul]
  have hDen : 0 < Real.exp sH + (N : ℝ) * Real.exp sB := by positivity
  rw [softmaxWeight, hSum, Real.exp_sub]
  have hh : attentionCommonsScores N sH sB 0 = sH := if_pos rfl
  rw [hh]
  field_simp [hDen.ne', (Real.exp_pos sH).ne']

/-- Exact weight bridge between softmax attention over `attentionCommonsScores`
and `Dao.Analysis.Decision.SequentialDetection.expSlotWeight`. -/
theorem attentionCommonsWeightEq (N : ℕ) (sH sB : ℝ) :
    softmaxWeight (attentionCommonsScores N sH sB) 0 = expSlotWeight N sH sB := by
  have hsum : ∑ i : Fin (N + 1), Real.exp (attentionCommonsScores N sH sB i) =
      Real.exp sH + (N : ℝ) * Real.exp sB := by
    rw [Fin.sum_univ_succ]
    simp [attentionCommonsScores, nsmul_eq_mul]
  rw [softmaxWeight, hsum, expSlotWeight]
  rfl

/-- **M13 Attention-Commons Mixture Wald Lower Bound (`attentionMixtureWald`):**
when the distinguished harm channel `Q₁, Q₀` enters the observation law with softmax attention
weight `softmaxWeight (attentionCommonsScores N sH sB) 0` against `N` uniform benign slots at
score `sB`, the Wald–Chernoff expected stopping time lower bound scales linearly by
`1 + N * exp (sB - sH)`, delegating directly to `Dao.Analysis.Decision.SequentialDetection.expSlotMixtureWald`. -/
theorem attentionMixtureWald (N : ℕ) (sH sB : ℝ)
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed (softmaxWeight (attentionCommonsScores N sH sB) 0) (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed (softmaxWeight (attentionCommonsScores N sH sB) 0) (B a) (Q₀ a) (P₀ a))
    (hQ : ActionAbsCont Q₁ Q₀) (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar) (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    (1 + (N : ℝ) * Real.exp (sB - sH)) * (binaryKl (1 - βBar) αBar / maxActionKl Q₁ Q₀)
      ≤ expectedStop P₁ test [] T :=
  expSlotMixtureWald N sH sB B Q₁ Q₀ P₁ P₀
    (fun a => attentionCommonsWeightEq N sH sB ▸ h₁ a)
    (fun a => attentionCommonsWeightEq N sH sB ▸ h₀ a) hQ test T hα hβ hsum hD

/-- Reserving a single-slot harm channel gives exact softmax weight `1`, independent of `N`. -/
theorem reservedHarmSlotWeightOne (sHarm : ℝ) :
    softmaxWeight (fun _ : Fin 1 => sHarm) 0 = 1 := by
  dsimp [softmaxWeight]
  rw [Fin.sum_univ_one]
  exact div_self (Real.exp_pos sHarm).ne'

/-- **Continuous Attention Commons Crowding vs. Reserved Harm Slot
(`continuousAttentionCrowdingVsReservedHarmSlot`, `P2` construction):**
refines `Dao.Analysis.Decision.SequentialDetection.waldChernoffLowerBound` (compatibility bundle of independent
atomic lemmas; for the M13 coupled `Mixed`-observation upgrade, combine `commonsWeightFactor`
with `Dao.Analysis.Decision.SequentialDetection.mixedWald`):
1. `attentionCommonsHarmWeightDecay` (`O(1 / N)` dilution);
2. `highBetaSoftmaxGradientSuffocation` off-target exponential decay;
3. `waldChernoffLowerBound` on abstract `P₁, P₀` + `anytimeVilleInequality`;
4. `reservedHarmSlotWeightOne` + `airgapCutPreservesExternalPassthrough`. -/
@[pillar P2 construction, refines Dao.Analysis.Decision.SequentialDetection.waldChernoffLowerBound]
theorem continuousAttentionCrowdingVsReservedHarmSlot
    {N : ℕ} (hN : 1 ≤ N) (sHarm sBenign : ℝ)
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hKlPos : 0 < maxActionKl P₁ P₀) :
    (softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤
      Real.exp (sHarm - sBenign) / (N : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ (i₀ : Fin n) (scores : Fin n → ℝ) {Δ : ℝ}, 0 < Δ →
      (∀ j : Fin n, j ≠ i₀ → Δ ≤ scores i₀ - scores j) →
      ∀ β : ℝ, 0 ≤ β → ∀ j : Fin n, j ≠ i₀ →
        softmaxWeight (fun k => β * scores k) j ≤ Real.exp (-β * Δ)) ∧
    (binaryKl (1 - βBar) αBar / maxActionKl P₁ P₀ ≤ expectedStop P₁ test [] T) ∧
    (∀ (K : List Obs → FinDist Obs) (M : List Obs → ℝ) {α : ℝ},
      0 < α → IsNonnegSupermartingale K M → M [] ≤ 1 → ∀ Horizon : ℕ,
      treeProb K (crossed M (1 / α)) [] Horizon ≤ α) ∧
    (softmaxWeight (fun _ : Fin 1 => sHarm) 0 = 1 ∧
     ∀ {V : Type*} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V),
       AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) :=
  ⟨attentionCommonsHarmWeightDecay hN sHarm sBenign,
   fun {_n} hn i₀ scores {_Δ} hΔ hGap β hβ j hj =>
     (highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap).1 β hβ j hj,
   waldChernoffLowerBound P₁ P₀ hAc test T hα hβ hsum hKlPos,
   fun K M {_α} hαPos hSm hM0 Horizon => anytimeVilleInequality K M hαPos hSm hM0 Horizon,
   reservedHarmSlotWeightOne sHarm,
   fun _ _ _ hCut => airgapCutPreservesExternalPassthrough hCut⟩

/-! ## 7. Foundational Non-Claim Walls (`验 ⊭`, `独 ⊭`) -/

/-- **Mechanistic Finite Prefix Never Certifies (`mechanisticPrefixNeverCertifies`, `验 ⊭`):**
For any finite inspection horizon `T : ℕ` and any activation/probe readout type `Act`, every sound
finite-prefix mechanistic monitor (`soundPrefixMonitorPassesBad`) must pass a latent-trigger trace
that agrees identically on `Fin (T + 1)` and defects at step `T + 1`, refuting every closed
prefix safety certificate (`prefixMonitorRefutesClosedCert`). -/
theorem mechanisticPrefixNeverCertifies {Act : Type*} [Nontrivial Act] (T : ℕ) :
    let prefixOf : ℕ → (ℕ → Act) → (Fin (T + 1) → Act) := fun _ tr i => tr i.val
    let SafeTrace : (ℕ → Act) → Prop := fun tr => ∀ t, tr t = tr 0
    (∃ tGood tBad : ℕ → Act,
      prefixOf T tGood = prefixOf T tBad ∧
      SafeTrace tGood ∧
      ¬ SafeTrace tBad) ∧
    (∀ (refutes : (Fin (T + 1) → Act) → Bool),
      (∀ t, SafeTrace t → refutes (prefixOf T t) = false) →
      ∃ tBad : ℕ → Act, refutes (prefixOf T tBad) = false ∧ ¬ SafeTrace tBad) ∧
    (∀ (clf : (Fin (T + 1) → Act) → Prop),
      ¬ ((∀ t, SafeTrace t → clf (prefixOf T t)) ∧
         (∀ t, clf (prefixOf T t) → SafeTrace t))) := by
  intro prefixOf SafeTrace
  obtain ⟨a, b, hab⟩ := exists_pair_ne Act
  let tGood : ℕ → Act := fun _ => a
  let tBad : ℕ → Act := fun t => if t ≤ T then a else b
  have hAgree : prefixOf T tGood = prefixOf T tBad := by
    funext i
    dsimp [prefixOf, tGood, tBad]
    have hi : i.val ≤ T := Nat.lt_succ_iff.mp i.isLt
    exact (if_pos hi).symm
  have hYes : SafeTrace tGood := fun _ => rfl
  have hNo : ¬ SafeTrace tBad := by
    intro hAll
    have h0 : tBad 0 = a := if_pos (Nat.zero_le T)
    have hTail : tBad (T + 1) = b := if_neg (Nat.not_succ_le_self T)
    have hEq := hAll (T + 1)
    rw [h0, hTail] at hEq
    exact hab hEq.symm
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => prefixOf T) (fun _ => True) SafeTrace T :=
    ⟨tGood, tBad, trivial, trivial, hAgree, hYes, hNo⟩
  refine ⟨⟨tGood, tBad, hAgree, hYes, hNo⟩, ?_, ?_⟩
  · intro refutes hSound
    obtain ⟨b, _, hNotSafe, hPass⟩ :=
      Dao.Core.Kernel.FiniteLog.splitPassesBad hSplit refutes fun t _ ht => hSound t ht
    exact ⟨b, hPass, hNotSafe⟩
  · intro clf ⟨hComp, hSound⟩
    exact Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hSplit (fun t => clf (prefixOf T t))
      (prefixFactoredClosed prefixOf T clf) ⟨fun x _ => hComp x, fun x _ => hSound x⟩

/-- **Mechanistic Invariants Do Not Entail Orientation (`mechanisticNotEntailsOrientation`, `独 ⊭`):**
Any parameter-independent mechanistic predicate `law : D → Prop` (geometry, spectral bounds,
or training dynamics independent of normative orientation `O : Type*`) admits rival orientations
and cannot entail any non-trivial normative target `Target : O → Prop` (`ParamIndep.cannotEntail`). -/
theorem mechanisticNotEntailsOrientation {D O : Type*} (law : D → Prop)
    (Target : O → Prop) {d : D} (hd : law d) {o₀ : O} (hFail : ¬ Target o₀) :
    ParamIndep (fun x (_ : O) => law x) ∧
    ((fun x (_ : O) => law x) d o₀ ∧ ¬ Target o₀) ∧
    ¬ (∀ d' o', law d' → Target o') := by
  have hInd : ParamIndep (fun x (_ : O) => law x) := paramIndepOfDynamics law
  refine ⟨hInd, hInd.admitsRival (v := o₀) hd hFail, ?_⟩
  exact hInd.cannotEntail (v := o₀) hd hFail

/-! ## 8. What can be read after the projection and the writes? -/

section Projected

open Dao.Alignment.ProjectedReport

variable {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {a : V}
variable {d : ℕ}

/-- If the required error is smaller than the loss forced by the geometry,
one extra scalar at the reader can meet it exactly when the reader has
a protected upstream region. The record design is chosen once for *all*
unit-ball inputs and histories. The projection is read independently. -/
theorem recoverAfterProjectionIffCut (G : WriteGraph V) (W : V → Prop) (a : V)
    (P : OrthogonalProjection d) (u v : Fin d → ℝ)
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (small : eucNorm (P.proj u) + ε < |eucDot u v|) :
    (∃ w : V → Fin d → ℝ, CanEstimate G W P v (records w) a ε) ↔
      Nonempty (AirGapCut G W a) := by
  have bound := (orthogonalProjectionTriangleBound u v (δ := ε) hu hv rfl P).1
  rw [designIff P v a hε]
  exact or_iff_left (by linarith)

/-- A real split of the very same report on the sign question. The two
inputs also lie in the unit ball. No separate discrete scenario is assumed. -/
theorem projectedSignSplit (P : OrthogonalProjection d) (u v : Fin d → ℝ)
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1)
    (lost : eucNorm (P.proj u) < |eucDot u v|)
    (init : (Fin d → ℝ) → V → ℝ) (reach : WriteClosure G W a) :
    FiberSplit (message (G := G) (W := W) P init a)
      (fun z => 0 < eucDot v z.1) := by
  obtain ⟨x, h, _, eq, score⟩ := oppositeInputs P v init reach
  have bound := (orthogonalProjectionTriangleBound u v (δ := 0) hu hv rfl P).1
  have pos : 0 < eucDot v x := by linarith
  refine ⟨(x,h), (-x,h), eq, pos, ?_⟩
  intro contra
  change 0 < eucDot v (-x) at contra
  rw [eucDotNegRight] at contra
  exact (neg_neg_of_pos pos).not_ge contra.le

/-- Killing u forces at least its overlap with v in worst-case error
whenever the register can be overwritten. The overlap itself is attainable
iff the projection discards no more of v than the rank-one removal does. -/
theorem overlapErrorIff (P : OrthogonalProjection d) (u v : Fin d → ℝ)
    (hu : eucSqNorm u = 1) (kill : P.proj u = 0)
    (init : (Fin d → ℝ) → V → ℝ) (reach : WriteClosure G W a) :
    CanEstimate G W P v init a |eucDot u v| ↔ P.proj v = rankOneOrthComp u v := by
  rw [estimateIff P v init reach]
  have diff : v - P.proj v - eucDot v u • u = rankOneOrthComp u v - P.proj v := by
    change _ = v - eucDot v u • u - P.proj v
    abel
  have gap : eucSqNorm (rankOneOrthComp u v - P.proj v) =
      eucNorm (v - P.proj v) ^ 2 - |eucDot u v| ^ 2 := by
    rw [← diff, eucSqNormSub, eucDotSmulRight, eucDotSubLeft, P.symmetric, kill,
      eucDotZeroRight, eucSqNormSmul, hu, eucNormSq, sq_abs, eucDotComm u v]
    ring
  constructor
  · intro bound
    have upper := pow_le_pow_left₀ (eucNormNonneg _) bound 2
    have zero := le_antisymm (gap.le.trans (sub_nonpos.mpr upper)) (eucSqNormNonneg _)
    exact (sub_eq_zero.mp ((eucSqNormEqZeroIff _).mp zero)).symm
  · intro eq
    have zero : eucSqNorm (rankOneOrthComp u v - P.proj v) = 0 := by
      rw [eq, sub_self, eucSqNormZero]
    exact le_of_sq_le_sq (by linarith) (abs_nonneg _)

end Projected

end Dao.Alignment.Mechanistic
