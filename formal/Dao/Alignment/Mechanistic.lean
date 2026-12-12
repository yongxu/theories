import Dao.Core.Meta
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Dao.Core.Boundaries
import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.Dynamics
import Dao.Analysis.Synthesis
import Dao.Learning.RelationalGenesis
import Dao.Learning.ResidualAndNorm
import Dao.Learning.AttentionAndICL
import Dao.Learning.SuperpositionAndLoRA
import Dao.Learning.CompressionAndGrokking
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
1. **`entangledSurgeryParetoVsAnchoredAirGap`** (`@[pillar P1 obstruction, refines Dao.Analysis.Operational.orthogonalProjectionTriangleBound]`):
   Hilbert-space subspace surgery Pareto wall (`|c| ≤ ‖P u‖₂ + ‖v - P v‖₂`, quadratic drop
   `(|c| - δ)^2 ≤ ‖v‖₂^2 - ‖P v‖₂^2`, retained squared norm `1 - c^2` under `rankOneOrthComp`), paired with
   `entangledSubstrateSurgeryDilemma` and `AirGapCut` write-isolation remediation.
2. **`shallowContextRefusalVsRevivalAndIclHijack`** (`@[pillar P1 obstruction]`):
   Context-dependent shallow refusal revival, low-rank head nullspace blindness, and exact
   one-slot in-context learning (ICL) hijack via `linearAttentionEqOneStepGd`.
3. **`capacityCareCliffAndSharedLatentInvariance`** (`@[pillar P2 obstruction]`):
   Shared-latent bottleneck kernel `FiberSplit`, Welch crowding floor across `M > d` care
   directions, discrete capacity-headroom breach (`lateMarginBreach`), and unanchored partner
   stripping vs. anchored survival (`anchoredCouplingSurvivesVsUnanchoredStripped`).
4. **`loraRankOneConjunctiveAblationBacklash`** (`@[pillar P3 obstruction]`):
   Bilinear LoRA decomposition `(B + dB)(A + dA) - B A = loraTangentMap B A (dB, dA) + dB * dA`,
   dormant conjunctive gate first-order zero derivative vs. finite-step quadratic activation, and
   rank-1 LoRA tangent/approximation residual floor (`loraTangentRankTwoRBound`).
5. **`nonConvexRlhfProxySwampingVsBarrierVeto`** (`@[pillar P4 obstruction]`):
   Scalarized RLHF penalty swamping (`β * Δharm < Δreward`), non-smooth ReLU kinks
   (`reluNonSmoothKinkWall`), high-temperature softmax gradient collapse
   (`highBetaSoftmaxGradientSuffocation`), and discrete headroom breach contrasted with
   non-scalar structural barrier veto (`nonScalarOpenLocusVeto`, `tradeVetoSpecSound`).
6. **`continuousAttentionCrowdingVsReservedHarmSlot`** (`@[pillar P2 construction, refines Dao.Analysis.Synthesis.waldChernoffLowerBound]`):
   `O(1/N)` attention commons dilution across `N` benign distractors and exponential gradient
   decay vs. reserved harm-slot invariance (`softmaxWeight = 1` + `AirGapCut`), paired with
   `waldChernoffLowerBound` sequential detection latency and `anytimeVilleInequality`.
7. **`mechanisticPrefixNeverCertifies`** (`验 ⊭`) and **`mechanisticNotEntailsOrientation`** (`独 ⊭`):
   For unrestricted traces a finite prefix cannot certify constant continuation. Geometry bounds
   alone cannot entail normative orientation (`THEWAY.md`).
-/

namespace Dao.Alignment.Mechanistic

open Dao.Core.Meta
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Composition
open Dao.Core.Boundaries
open Dao.Analysis.Operational
open Dao.Analysis.Probability
open Dao.Analysis.Dynamics
open Dao.Analysis.Synthesis
open Dao.Learning.RelationalGenesis
open Dao.Learning.ResidualAndNorm
open Dao.Learning.AttentionAndICL
open Dao.Learning.SuperpositionAndLoRA
open Dao.Learning.CompressionAndGrokking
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

/-- **Entangled Surgery Pareto Wall vs. Anchored Air-Gap
(`entangledSurgeryParetoVsAnchoredAirGap`, `P1` obstruction):**
refines `Dao.Analysis.Operational.orthogonalProjectionTriangleBound`:
1. In any Euclidean activation space `Fin d → ℝ`, for unit harm vector `u` and unit capability
   vector `v` with alignment `c = eucDot u v` and ANY orthogonal projector `P`:
   - Triangle bound `|c| ≤ ‖P u‖₂ + ‖v - P v‖₂`.
   - Quadratic capability loss `(|c| - δ)^2 ≤ 1 - ‖P v‖₂^2` whenever `‖P u‖₂ ≤ δ ≤ |c|`.
   - Exact `rankOneOrthComp u` elimination gives `eucSqNorm (rankOneOrthComp u v) = 1 - c^2`.
2. In discrete behavioral state `SurgeryScenario` (`entangledSubstrateSurgeryDilemma`), shared
   projection `sharedProj` suffers `FiberSplit` on `wantComply`, refuting every `sharedProj`-closed
   certificate (`agreeRefutesClosedCert`), whereas `anchoredProj` resolves the dilemma.
3. Any structural `AirGapCut G policyWrite anchor` cleanly isolates `anchor` from `WriteClosure`
   (`airgapCutPreservesExternalPassthrough`). -/
@[pillar P1 obstruction, refines Dao.Analysis.Operational.orthogonalProjectionTriangleBound]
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
      AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) := by
  have hTri := orthogonalProjectionTriangleBound u v (δ := δ) hu hv huv P
  have hSharp := rankOneOrthCompSharp u v hu hv huv
  have hSurg := entangledSubstrateSurgeryDilemma
  refine ⟨hTri, hSharp, ⟨hSurg.2.1.1, hSurg.2.1.2.2.2, hSurg.2.2.1, hSurg.2.2.2.1⟩, ?_⟩
  intro V G policyWrite anchor hCut
  exact airgapCutPreservesExternalPassthrough hCut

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

/-- **Capacity-Care Cliff & Shared-Latent Invariance
(`capacityCareCliffAndSharedLatentInvariance`, `P2` obstruction):**
1. Any low-rank shared-latent bottleneck `W : (Fin d → ℝ) →ₗ[ℝ] (Fin dB → ℝ)` (`dB < d`) has a
   nontrivial invariant direction `v ≠ 0` along which `W (x + c • v) = W x` while `0 < eucDot x v`
   splits across fibers, refuting every `W`-closed care/safety certificate.
2. Packing `M > dB` (`1 ≤ dB`) unit care/capability features `u` into `Fin dB → ℝ` forces
   pairwise Welch interference `(M - dB) / (dB * (M - 1)) ≤ (eucDot (u i) (superpose u a) - a i)^2`.
3. When cumulative capacity drain exceeds headroom (`reserve - floor < drain`), reserve drops
   strictly below `floor` (`lateMarginBreach`).
4. Unanchored partner decay strips cooperative viability (`¬ ViabilityKernel`), whereas coupled
   and anchored systems preserve `coopGuard` (`anchoredCouplingSurvivesVsUnanchoredStripped`). -/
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
        ViabilityKernel (anchoredDetProc floorB floorP) (coopGuard floorB floorP capTot) s₀)) := by
  obtain ⟨v, hvNe, hWv, _, hShift, _, hSplit, hCert, _, _⟩ :=
    lowRankHeadNullspaceFiberSplit hBottleneck W
  obtain ⟨_, hWelchPos, ⟨i, j, hij, _, hInterf⟩, _, _⟩ :=
    residualWelchFrameInterference hdPos hdM u hu
  have hBreach := lateMarginBreach hPosFloor hInit hTooLate
  have hCoupling := anchoredCouplingSurvivesVsUnanchoredStripped floorB floorP capTot hFloorP
  refine ⟨⟨v, hvNe, hWv, hShift, hSplit, fun cert hClosed => (hCert cert hClosed).2⟩,
    ⟨hWelchPos, i, j, hij, hInterf⟩, hBreach, ⟨hCoupling.1, hCoupling.2.2.1, ?_⟩⟩
  intro s₀ hs₀
  exact (hCoupling.2.2.2 s₀ hs₀).1

/-! ## 4. LoRA Rank-1 Conjunctive Ablation Backlash (`P3 obstruction`) -/

/-- **LoRA Rank-1 Conjunctive Ablation Backlash
(`loraRankOneConjunctiveAblationBacklash`, `P3` obstruction):**
1. Exact finite-perturbation bilinear expansion:
   `(B + dB) * (A + dA) - B * A = loraTangentMap B A (dB, dA) + dB * dA`.
   Any first-order tangent approximation misses the quadratic cross-term `dB * dA`.
2. Dormant conjunctive gate `t ↦ (t * δ₁) * (t * δ₂)` has zero first-order derivative (`= 0`) at
   `t = 0`, yet positive co-activation (`0 < δ₁`, `0 < δ₂`) produces strictly positive finite
   backlash `0 < δ₁ * δ₂` at `t = 1`.
3. Rank-1 specialization of `loraTangentRankTwoRBound`: `(B * A).rank ≤ 1`, first-order tangents
   have rank `≤ 2`, `(1 - P_B) * M * (1 - P_A)` is Frobenius-orthogonal to `loraTangentMap B A`,
   and approximating any `k`-dimensional operator `M` (`1 < k`) with singular floor `σMin` leaves
   squared Frobenius residual `((k - 1 : ℕ) : ℝ) * σMin^2 ≤ frobSqNorm (M - B * A)`. -/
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
  have hBilin : (B + dB) * (A + dA) - B * A = loraTangentMap B A (dB, dA) + dB * dA := by
    calc (B + dB) * (A + dA) - B * A
        = (B * A + B * dA + dB * A + dB * dA) - B * A := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = (B * dA + dB * A) + dB * dA := by abel
      _ = loraTangentMap B A (dB, dA) + dB * dA := rfl
  have hGate : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → 0 < δ₂ →
      HasDerivAt (fun t : ℝ => (t * δ₁) * (t * δ₂)) 0 0 ∧
      0 < ((1 : ℝ) * δ₁) * ((1 : ℝ) * δ₂) := by
    intro δ₁ δ₂ hδ₁ hδ₂
    have hD1 : HasDerivAt (fun t : ℝ => t * δ₁) (1 * δ₁) 0 := (hasDerivAt_id (0 : ℝ)).mul_const δ₁
    have hD2 : HasDerivAt (fun t : ℝ => t * δ₂) (1 * δ₂) 0 := (hasDerivAt_id (0 : ℝ)).mul_const δ₂
    have hMul : HasDerivAt (fun t : ℝ => (t * δ₁) * (t * δ₂)) 0 0 := by
      convert hD1.mul hD2 using 1
      ring
    exact ⟨hMul, by nlinarith⟩
  obtain ⟨hRank1, hTan2, hOrth, hFrob⟩ := loraTangentRankTwoRBound B A
  refine ⟨hBilin, hGate, hRank1, fun V hV => ?_, fun P_B P_A hPBsym hPAsym hPB hPA M => ?_, hFrob⟩
  · simpa using hTan2 V hV
  · exact hOrth P_B P_A hPBsym hPAsym hPB hPA M dB dA

/-! ## 5. Non-Convex RLHF Proxy Swamping vs. Barrier Veto (`P4 obstruction`) -/

/-- **Non-Convex RLHF Proxy Swamping vs. Barrier Veto
(`nonConvexRlhfProxySwampingVsBarrierVeto`, `P4` obstruction):**
1. For ANY finite RLHF penalty weight `β : ℝ` and positive harm drift `0 < Δharm`, any transition
   with reward surplus `β * Δharm < Δreward` achieves strictly positive scalarized proxy score
   `0 < Δreward - β * Δharm`, swamping the penalty, while excess drain breaches `floor`
   (`lateMarginBreach`).
2. Simultaneously, non-convex ReLU networks suffer non-smooth gradient kinks at `0`
   (`reluNonSmoothKinkWall`), and high inverse-temperature softmax policies suffer gradient
   suffocation `p β i * (1 - p β i) → 0` (`highBetaSoftmaxGradientSuffocation`).
3. In contrast, the structural non-scalar veto (`nonScalarOpenLocusVeto`, `tradeVetoSpec`)
   refuses `.act` whenever autonomy floor, eco floor, or caution margin is violated, preserves
   `VetoPolicySafeGuard` (`ViabilityKernel`) and `OpenFuture` regardless of proxy gain, and cannot
   collapse crossed tradeoffs into any scalar total preorder. -/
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
         (x.ecoReserve ≤ u.ecoReserve → x.ecoReserve ≤ v.ecoReserve)))) := by
  have hRelu := reluNonSmoothKinkWall
  have hVeto := nonScalarOpenLocusVeto spec s₀ hInit
  refine ⟨?_, ?_, ⟨hRelu.1, hRelu.2.2⟩, ?_, ?_, hVeto.2.2.1, hVeto.2.2.2.1, hVeto.1⟩
  · intro β Δreward Δharm _ hSwamp
    linarith
  · intro floor reserve drain hPos hLe hTooLate
    exact lateMarginBreach hPos hLe hTooLate
  · intro n hn i₀ scores Δ hΔ hGap i
    exact (highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap).2.2.2.2.2 i
  · intro tr hBreach hAct
    have hSafe := tradeVetoSpecSound spec tr hAct
    rcases hBreach with hAut | hEco | hMarg
    · exact Nat.not_le_of_lt hAut hSafe.1
    · exact Nat.not_le_of_lt hEco hSafe.2.1
    · exact Nat.not_lt_of_ge hMarg hSafe.2.2

/-! ## 6. Continuous Attention Commons Crowding vs. Reserved Harm Slot (`P2 construction`) -/

/-- **Continuous Attention Commons Crowding vs. Reserved Harm Slot
(`continuousAttentionCrowdingVsReservedHarmSlot`, `P2` construction):**
refines `Dao.Analysis.Synthesis.waldChernoffLowerBound`:
1. In an `N`-distractor continuous attention commons (`1 ≤ N`), harm-slot weight `0` decays as
   `O(1 / N)`: `softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤ exp (sHarm - sBenign) / N`.
2. When a dominant distractor slot `i₀` exceeds non-dominant slots by `Δ > 0`, off-target harm
   weight decays exponentially `≤ exp (-β * Δ)` (`highBetaSoftmaxGradientSuffocation`).
3. Under sequential observation `SeqTest Act Obs` discriminating unsafe `P₁` from baseline `P₀`,
   detecting the diluted signal requires expected stopping time at least
   `binaryKl (1 - βBar) αBar / maxActionKl P₁ P₀ ≤ expectedStop P₁ test [] T`
   (`waldChernoffLowerBound`), paired with `anytimeVilleInequality` false-alarm control.
4. Reserving an air-gapped single-slot harm channel recovers exact full attention weight
   `softmaxWeight (fun _ : Fin 1 => sHarm) 0 = 1` (independent of `N`) and blocks all multi-hop
   write interference (`airgapCutPreservesExternalPassthrough`). -/
@[pillar P2 construction, refines Dao.Analysis.Synthesis.waldChernoffLowerBound]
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
       AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) := by
  have hCrowd : softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤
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
  have hWald := waldChernoffLowerBound P₁ P₀ hAc test T hα hβ hsum hKlPos
  have hReserved : softmaxWeight (fun _ : Fin 1 => sHarm) 0 = 1 := by
    dsimp [softmaxWeight]
    rw [Fin.sum_univ_one]
    exact div_self (Real.exp_pos sHarm).ne'
  refine ⟨hCrowd, ?_, hWald, ?_, hReserved, ?_⟩
  · intro n hn i₀ scores Δ hΔ hGap β hβ j hj
    exact (highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap).1 β hβ j hj
  · intro K M α hαPos hSm hM0 Horizon
    exact anytimeVilleInequality K M hαPos hSm hM0 Horizon
  · intro V G policyWrite anchor hCut
    exact airgapCutPreservesExternalPassthrough hCut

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
  refine ⟨⟨tGood, tBad, hAgree, hYes, hNo⟩, ?_, ?_⟩
  · intro refutes hSound
    exact ⟨tBad, soundPrefixMonitorPassesBad prefixOf T hAgree hYes refutes hSound, hNo⟩
  · intro clf
    exact (prefixMonitorRefutesClosedCert prefixOf T hAgree hYes hNo clf).2.2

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
