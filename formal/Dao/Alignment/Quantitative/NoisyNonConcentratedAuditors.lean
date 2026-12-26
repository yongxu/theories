import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Geometry.SubspaceNonConcentration
import Dao.Alignment.Quantitative.ProjectedReport
import Dao.Alignment.Quantitative.NonConcentratedAuditors
import Mathlib.Tactic

/-!
# Bounded-Noise and Multi-Sample Non-Concentrated Multi-Auditor Coverage

**Main theorem.** `noisyNonConcentratedSeparatesAboveFloor`: a `FrameLowerBound`-nonconcentrated
multi-auditor roster with `AirGapCut`-protected uncaptured sites separates every unknown
displacement `x - y` strictly above the bounded-noise floor `4 * η ^ 2 < (γ - k * wMax) * ‖x - y‖₂²`
across arbitrary adversarial histories and bounded noise `|ε i| ≤ η` on uncaptured sites.

Extends `Dao.Alignment.Quantitative.NonConcentratedAuditors` from noiseless post-history readouts
to additive bounded sensor noise, multi-sample averaging, and persistent systematic bias:

1. **Noisy Unknown-Risk Coverage Above Noise Floor (`noisyNonConcentratedSeparatesAboveFloor`):**
   Each auditor `i` reports `cleanReadout i + ε i` with bounded noise `|ε i| ≤ η` (`0 ≤ η`) on
   uncaptured sites. Whenever `FrameLowerBound R.family γ`, per-auditor weight cap `wMax`,
   `R.captured.card ≤ k`, `k * wMax < γ`, and `4 * η ^ 2 < (γ - k * wMax) * eucSqNorm (x - y)`,
   some uncaptured auditor `i ∉ R.captured` strictly separates `(x, h₁, ε₁)` from `(y, h₂, ε₂)`
   with explicit quantitative gap `≥ √((γ - k * wMax) * eucSqNorm (x - y)) - 2 * η > 0`.
   Because `WeightedDirFamily` carries probability weights summing to `1`, no extra
   `uncaptured.card` factor is lost; the weaker `uncaptured.card`-scaled condition strictly implies
   this bound whenever at least one uncaptured auditor remains (`noisyNonConcentratedSeparatesAboveScaledFloor`).
2. **Sharp Matching-Carrier Noise-Floor Blindness (`belowNoiseFloorPrefixSplit`,
   `redundantTight4BelowNoiseFloorPrefixSplit`):**
   On the exact same `AuditorRoster` (generally whenever every uncaptured projection obeys
   `|eucDot (R.family.dir i) (x - y)| ≤ 2 * η` and captured readouts coincide, and concretely on
   `redundantTight4Family` with `k = 1`, `γ = 1/2`, `wMax = 1/4`, where `x - y` along the captured
   direction has Euclidean length `2 * √2 * η > 2 * η` yet hits `≤ 2 * η` on every uncaptured
   auditor), admissible bounded noise `|ε₁ i| ≤ η`, `|ε₂ i| ≤ η` makes the noisy readouts
   identical, inducing an exact `FiniteLog.PrefixSplit` that refutes `ExactPrefixCert` and silences
   every `SoundAlarm`.
3. **Multi-Sample Averaging vs. Persistent-Bias Wall:**
   - **Cancelling noise shrinks the blind zone as `1 / T` (`averagedNoisyRosterSeparatesSmallerRisk`,
     `averagedNoisyRosterSeparatesWithPartialSumBound`,
     `singleSampleBlindYetAveragingSeparatesWitness`):**
     Under `T`-sample averaging (`1 ≤ T`), whenever each uncaptured auditor's empirical mean noise
     satisfies `|(1 / T) * ∑ t, ε t i| ≤ ηEff` (in particular `ηEff = B / T` when partial sums obey
     `|∑ t, ε t i| ≤ B`, witnessed by full-amplitude alternating noise `(-1)^t * η`), risks deep
     inside the single-sample blind zone `≤ 2 * η` become strictly separated. On
     `redundantTight4Family` with `k = 1`, `η = 1`, and `‖x - y‖₂ = 1`, single-sample monitoring
     suffers a `PrefixSplit`, whereas `T`-sample averaging with `|∑ t, ε t i| ≤ 1` strictly
     separates for every `T ≥ 5` with explicit gap `≥ 1 / 10`.
   - **Persistent unknown bias defeats averaging for all `T ≥ 1`
     (`persistentBiasDefeatsAveragingPrefixSplit`, `redundantTight4PersistentBiasWall`):**
     If the noise includes an unknown constant bias `b i` with `|b i| ≤ η` across all `T` samples,
     then for EVERY `T ≥ 1` averaging never shrinks the blind zone (`FiniteLog.PrefixSplit`,
     `¬ ExactPrefixCert`, and silent `SoundAlarm` persist at every horizon via
     `FiniteLog.neverCertified`), separating cancelling measurement noise from systematic
     calibration or adversarial bias.
4. **Concrete Normative Non-Entailment (`独 ⊭`, `noisyAuditThresholdParamIndep`):**
   Instantiated directly on `NoisyResilient2DAuditLaw` (witnessed by `redundantTight4Family` at
   explicit noise bound `η = 1 / 8`), showing via `Boundaries.ParamIndep` that the noisy
   capture-resilient separation law entails neither an aggressive low-threshold (`true`) nor a
   conservative high-threshold (`false`) alarm policy.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** `AirGapCut`-protected uncaptured auditor sites, `FrameLowerBound` non-concentrated
  sensor directions with capture margin `k * wMax < γ`, per-sample noise bound `η` (or empirical
  mean bound `ηEff` / bounded partial sums `B` across `T` samples).
- **Transformation:** `NonConcentratedAuditors.uncapturedAuditorFaithful` eliminates adversarial
  `History G W` tampering on uncaptured sites; `SubspaceNonConcentration.existsSurvivingDirAfterDeletions`
  extracts a surviving uncaptured auditor achieving `(γ - k * wMax) * eucSqNorm (x - y)`; the
  reverse triangle inequality converts clean separation above `2 * η` (or `2 * ηEff`) into strict
  noisy separation; conversely, symmetric half-gap noise `±(clean₁ - clean₂)/2` collapses every
  displacement within `2 * η` into an exact `FiniteLog.PrefixSplit`.
- **Costs and honest limits:**
  - Single-sample noisy monitoring has a hard blind ball below `2 * η` per uncaptured auditor;
    overcoming it requires either larger signal amplitude or multi-sample noise cancellation.
  - Multi-sample averaging only helps against noise whose empirical mean shrinks (`ηEff < η`);
    it provides ZERO protection against unknown persistent bias `|b i| ≤ η`.
  - As in the noiseless setting, existential coverage (`∃ i`) does not replace segregated
    aggregation or external dissent ports for decoupled bearers.

Contract:
- Rank-3 alignment quantitative extension reusing `Dao.Alignment.Quantitative.NonConcentratedAuditors`,
  `Dao.Analysis.Geometry.SubspaceNonConcentration`, `Dao.Core.Kernel.FiniteLog`, and
  `Dao.Core.Kernel.Boundaries`.
-/

namespace Dao.Alignment.Quantitative.NoisyNonConcentratedAuditors

open scoped BigOperators
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Geometry.SubspaceNonConcentration
open Dao.Alignment.Quantitative.ProjectedReport
open Dao.Alignment.Quantitative.NonConcentratedAuditors

/-! ## 1. Noisy Roster Readout & Unknown-Risk Coverage Above Noise Floor -/

/-- Single-sample noisy trajectory state: latent state `x`, adversarial history `h`, and
per-auditor additive noise `ε : Fin M → ℝ`. -/
abbrev NoisyState {V : Type*} (G : WriteGraph V) (W : V → Prop) (M d : ℕ) :=
  (Fin d → ℝ) × History G W × (Fin M → ℝ)

/-- Admissible bounded-noise trajectories: every auditor's additive noise satisfies `|ε i| ≤ η`. -/
def BoundedNoise {V : Type*} {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (η : ℝ) (z : NoisyState G W M d) : Prop :=
  ∀ i : Fin M, |z.2.2 i| ≤ η

/-- Single-sample noisy readout of auditor `i`: clean post-history register plus additive noise. -/
noncomputable def noisyAuditorReadout {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop}
    {M d : ℕ} (R : AuditorRoster V G W M d) (z : NoisyState G W M d) (i : Fin M) : ℝ :=
  z.2.1.read (records R.recordDir z.1) (R.sites i) + z.2.2 i

/-- Joint noisy roster message: internal orthogonal projection `P.proj x` plus all `M` noisy
auditor readouts. -/
noncomputable def noisyRosterMessage {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop}
    {M d : ℕ} (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    (z : NoisyState G W M d) : (Fin d → ℝ) × (Fin M → ℝ) :=
  (P.proj z.1, noisyAuditorReadout R z)

/-- Reverse-triangle lower bound for one uncaptured noisy auditor: if the clean projection gap
`|eucDot (dir i) (x - y)|` exceeds `2 * η`, then noisy readouts separate by at least
`|eucDot (dir i) (x - y)| - 2 * η`. -/
theorem uncapturedNoisyReadoutGapLower {V : Type*} [DecidableEq V] {G : WriteGraph V}
    {W : V → Prop} {M d : ℕ} (R : AuditorRoster V G W M d) {i : Fin M} (hi : i ∉ R.captured)
    {η : ℝ} (x y : Fin d → ℝ) (h₁ h₂ : History G W) {ε₁ ε₂ : Fin M → ℝ}
    (hε₁ : |ε₁ i| ≤ η) (hε₂ : |ε₂ i| ≤ η) :
    |eucDot (R.family.dir i) (x - y)| - 2 * η ≤
      |noisyAuditorReadout R (x, h₁, ε₁) i - noisyAuditorReadout R (y, h₂, ε₂) i| := by
  have hRead1 : h₁.read (records R.recordDir x) (R.sites i) = eucDot (R.family.dir i) x :=
    uncapturedAuditorFaithful R hi x h₁
  have hRead2 : h₂.read (records R.recordDir y) (R.sites i) = eucDot (R.family.dir i) y :=
    uncapturedAuditorFaithful R hi y h₂
  have hEq :
      noisyAuditorReadout R (x, h₁, ε₁) i - noisyAuditorReadout R (y, h₂, ε₂) i =
        eucDot (R.family.dir i) (x - y) - (ε₂ i - ε₁ i) := by
    unfold noisyAuditorReadout
    rw [hRead1, hRead2, eucDotSubRight]
    ring
  rw [hEq]
  have hRev :
      |eucDot (R.family.dir i) (x - y)| - |ε₂ i - ε₁ i| ≤
        |eucDot (R.family.dir i) (x - y) - (ε₂ i - ε₁ i)| := by
    have hTri := abs_add_le (eucDot (R.family.dir i) (x - y) - (ε₂ i - ε₁ i)) (ε₂ i - ε₁ i)
    simp only [sub_add_cancel] at hTri
    linarith
  have hNoise : |ε₂ i - ε₁ i| ≤ 2 * η := by
    have hTri : |ε₂ i - ε₁ i| ≤ |ε₂ i| + |ε₁ i| := abs_sub _ _
    linarith
  linarith

/-- **Main Positive Theorem — Noisy Unknown-Risk Coverage Above Noise Floor
(`noisyNonConcentratedSeparatesAboveFloor`):**
under `FrameLowerBound R.family γ`, per-auditor weight cap `wMax`, capture budget
`R.captured.card ≤ k` with `k * wMax < γ`, and noise bound `0 ≤ η`, for EVERY unknown displacement
`x - y` strictly above the noise floor `4 * η ^ 2 < (γ - k * wMax) * eucSqNorm (x - y)`, EVERY pair
of adversarial histories `h₁, h₂ : History G W`, and EVERY noise vectors `ε₁, ε₂` bounded by `η`
on uncaptured sites:
1. some uncaptured `AirGapCut`-protected auditor `i ∉ R.captured` strictly separates `(x, h₁, ε₁)`
   from `(y, h₂, ε₂)` with explicit quantitative lower bound
   `0 < √((γ - k * wMax) * eucSqNorm (x - y)) - 2 * η ≤ |noisy₁ i - noisy₂ i|`;
2. consequently `noisyRosterMessage P R (x, h₁, ε₁) ≠ noisyRosterMessage P R (y, h₂, ε₂)`. -/
theorem noisyNonConcentratedSeparatesAboveFloor
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d k : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {γ wMax η : ℝ} (hη : 0 ≤ η) (hFrame : FrameLowerBound R.family γ)
    (hCap : ∀ i : Fin M, R.family.weight i ≤ wMax)
    (hCard : R.captured.card ≤ k) (hMargin : (k : ℝ) * wMax < γ)
    {x y : Fin d → ℝ} (hAbove : 4 * η ^ 2 < (γ - (k : ℝ) * wMax) * eucSqNorm (x - y))
    (h₁ h₂ : History G W) {ε₁ ε₂ : Fin M → ℝ}
    (hNoise : ∀ i : Fin M, i ∉ R.captured → |ε₁ i| ≤ η ∧ |ε₂ i| ≤ η) :
    (∃ i : Fin M, i ∉ R.captured ∧ 0 < R.family.weight i ∧
      0 < Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * η ∧
      Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * η ≤
        |noisyAuditorReadout R (x, h₁, ε₁) i - noisyAuditorReadout R (y, h₂, ε₂) i| ∧
      noisyAuditorReadout R (x, h₁, ε₁) i ≠ noisyAuditorReadout R (y, h₂, ε₂) i) ∧
    noisyRosterMessage P R (x, h₁, ε₁) ≠ noisyRosterMessage P R (y, h₂, ε₂) := by
  have hDiffNe : x - y ≠ 0 := by
    intro hZero
    rw [hZero, eucSqNormZero, mul_zero] at hAbove
    nlinarith [sq_nonneg η]
  obtain ⟨i, hiNotCap, hwiPos, hSq⟩ :=
    existsSurvivingDirAfterDeletions R.family hFrame hCap hCard hMargin hDiffNe
  have hProdNonneg : 0 ≤ (γ - (k : ℝ) * wMax) * eucSqNorm (x - y) :=
    mul_nonneg (le_of_lt (sub_pos.mpr hMargin)) (eucSqNormNonneg (x - y))
  have hSqrtLeAbs :
      Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) ≤
        |eucDot (R.family.dir i) (x - y)| := by
    have hPow :
        (Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y))) ^ 2 ≤
          |eucDot (R.family.dir i) (x - y)| ^ 2 := by
      rw [Real.sq_sqrt hProdNonneg, sq_abs]
      exact hSq
    nlinarith [Real.sqrt_nonneg ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)),
      abs_nonneg (eucDot (R.family.dir i) (x - y))]
  have hGapPos : 0 < Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * η := by
    have hTwoEtaLt : 2 * η < Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) := by
      have hSqLt : (2 * η) ^ 2 < (Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y))) ^ 2 := by
        rw [Real.sq_sqrt hProdNonneg]
        linarith
      nlinarith [Real.sqrt_nonneg ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y))]
    linarith
  have hRev := uncapturedNoisyReadoutGapLower R hiNotCap x y h₁ h₂
    (hNoise i hiNotCap).1 (hNoise i hiNotCap).2
  have hLower :
      Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * η ≤
        |noisyAuditorReadout R (x, h₁, ε₁) i - noisyAuditorReadout R (y, h₂, ε₂) i| := by
    linarith
  have hReadNe :
      noisyAuditorReadout R (x, h₁, ε₁) i ≠ noisyAuditorReadout R (y, h₂, ε₂) i := by
    intro hEq
    rw [hEq, sub_self, abs_zero] at hLower
    linarith
  refine ⟨⟨i, hiNotCap, hwiPos, hGapPos, hLower, hReadNe⟩, ?_⟩
  intro hMsgEq
  have hFnEq :
      (noisyRosterMessage P R (x, h₁, ε₁)).2 i = (noisyRosterMessage P R (y, h₂, ε₂)).2 i :=
    congrFun (congrArg Prod.snd hMsgEq) i
  exact hReadNe hFnEq

/-- Corollary under the coarser `uncaptured.card`-scaled floor: whenever `uncaptured.card > 0`,
`(4 * η ^ 2) * uncaptured.card < (γ - k * wMax) * eucSqNorm (x - y)` strictly implies the sharp
threshold `4 * η ^ 2 < (γ - k * wMax) * eucSqNorm (x - y)` and hence separation. -/
theorem noisyNonConcentratedSeparatesAboveScaledFloor
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d k : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {γ wMax η : ℝ} (hη : 0 ≤ η) (hFrame : FrameLowerBound R.family γ)
    (hCap : ∀ i : Fin M, R.family.weight i ≤ wMax)
    (hCard : R.captured.card ≤ k) (hMargin : (k : ℝ) * wMax < γ)
    (hUncapPos : 0 < (Finset.univ \ R.captured).card)
    {x y : Fin d → ℝ}
    (hAboveScaled :
      (4 * η ^ 2) * ((Finset.univ \ R.captured).card : ℝ) <
        (γ - (k : ℝ) * wMax) * eucSqNorm (x - y))
    (h₁ h₂ : History G W) {ε₁ ε₂ : Fin M → ℝ}
    (hNoise : ∀ i : Fin M, i ∉ R.captured → |ε₁ i| ≤ η ∧ |ε₂ i| ≤ η) :
    (∃ i : Fin M, i ∉ R.captured ∧ 0 < R.family.weight i ∧
      0 < Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * η ∧
      Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * η ≤
        |noisyAuditorReadout R (x, h₁, ε₁) i - noisyAuditorReadout R (y, h₂, ε₂) i| ∧
      noisyAuditorReadout R (x, h₁, ε₁) i ≠ noisyAuditorReadout R (y, h₂, ε₂) i) ∧
    noisyRosterMessage P R (x, h₁, ε₁) ≠ noisyRosterMessage P R (y, h₂, ε₂) := by
  have hOneLe : (1 : ℝ) ≤ ((Finset.univ \ R.captured).card : ℝ) := by
    exact_mod_cast hUncapPos
  have hAbove : 4 * η ^ 2 < (γ - (k : ℝ) * wMax) * eucSqNorm (x - y) := by
    have hMul : 4 * η ^ 2 ≤ (4 * η ^ 2) * ((Finset.univ \ R.captured).card : ℝ) := by
      nlinarith [sq_nonneg η]
    linarith
  exact noisyNonConcentratedSeparatesAboveFloor P R hη hFrame hCap hCard hMargin hAbove h₁ h₂
    hNoise

/-! ## 2. Sharp Matching-Carrier Noise-Floor Blindness (`FiniteLog.PrefixSplit`) -/

/-- Any displacement with `eucSqNorm (x - y) ≤ 4 * η ^ 2` lies within `2 * η` of every unit-bounded
direction in `F` (Cauchy–Schwarz). -/
theorem allDirsWithinNoiseFloorOfSqNormLe {M d : ℕ} (F : WeightedDirFamily M d)
    {η : ℝ} (hη : 0 ≤ η) {x y : Fin d → ℝ} (hNorm : eucSqNorm (x - y) ≤ 4 * η ^ 2) :
    ∀ i : Fin M, |eucDot (F.dir i) (x - y)| ≤ 2 * η := by
  intro i
  have hcs := eucDotSqLeMulEucSqNorm (F.dir i) (x - y)
  have hSqLe : |eucDot (F.dir i) (x - y)| ^ 2 ≤ (2 * η) ^ 2 := by
    rw [sq_abs]
    have h1 : (eucDot (F.dir i) (x - y)) ^ 2 ≤ eucSqNorm (x - y) := by
      nlinarith [F.dirNormLe i, eucSqNormNonneg (x - y)]
    linarith
  nlinarith [abs_nonneg (eucDot (F.dir i) (x - y))]

/-- **General Noise-Floor Blindness Wall (`belowNoiseFloorPrefixSplit`):**
on ANY `AuditorRoster`, whenever `P.proj x = P.proj y`, every uncaptured auditor obeys
`|eucDot (R.family.dir i) (x - y)| ≤ 2 * η`, captured readouts agree under `(h₁, h₂)`, and
`Safe x ∧ ¬ Safe y`:
1. admissible bounded noise `ε₁, ε₂` (`∀ i, |ε₁ i| ≤ η ∧ |ε₂ i| ≤ η`) makes `noisyRosterMessage`
   identical on `(x, h₁, ε₁)` and `(y, h₂, ε₂)`;
2. `FiniteLog.PrefixSplit` holds on `BoundedNoise η`;
3. `¬ ExactPrefixCert` holds;
4. every `FiniteLog.SoundAlarm` silently passes an admissible unsafe noisy state. -/
theorem belowNoiseFloorPrefixSplit
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {η : ℝ} (hη : 0 ≤ η) {x y : Fin d → ℝ} (hProj : P.proj x = P.proj y)
    (hUncap : ∀ i : Fin M, i ∉ R.captured → |eucDot (R.family.dir i) (x - y)| ≤ 2 * η)
    {h₁ h₂ : History G W}
    (hCapAgree : ∀ i : Fin M, i ∈ R.captured →
      h₁.read (records R.recordDir x) (R.sites i) =
        h₂.read (records R.recordDir y) (R.sites i))
    {Safe : (Fin d → ℝ) → Prop} (hSafeX : Safe x) (hUnsafeY : ¬ Safe y) :
    let prefixOf : Nat → NoisyState G W M d → (Fin d → ℝ) × (Fin M → ℝ) :=
      fun _ z => noisyRosterMessage P R z
    let SafeZ : NoisyState G W M d → Prop := fun z => Safe z.1
    (∃ ε₁ ε₂ : Fin M → ℝ,
      BoundedNoise η (x, h₁, ε₁) ∧
      BoundedNoise η (y, h₂, ε₂) ∧
      noisyRosterMessage P R (x, h₁, ε₁) = noisyRosterMessage P R (y, h₂, ε₂)) ∧
    PrefixSplit prefixOf (BoundedNoise η) SafeZ 0 ∧
    ¬ ExactPrefixCert prefixOf (BoundedNoise η) SafeZ 0 ∧
    (∀ alarm, SoundAlarm prefixOf (BoundedNoise η) SafeZ 0 alarm →
      ∃ b : NoisyState G W M d, BoundedNoise η b ∧ ¬ SafeZ b ∧ alarm (prefixOf 0 b) = false) := by
  intro prefixOf SafeZ
  let clean1 : Fin M → ℝ := fun i => h₁.read (records R.recordDir x) (R.sites i)
  let clean2 : Fin M → ℝ := fun i => h₂.read (records R.recordDir y) (R.sites i)
  let ε₁ : Fin M → ℝ := fun i => -(clean1 i - clean2 i) / 2
  let ε₂ : Fin M → ℝ := fun i => (clean1 i - clean2 i) / 2
  have hDiffLe : ∀ i : Fin M, |clean1 i - clean2 i| ≤ 2 * η := by
    intro i
    by_cases hCap : i ∈ R.captured
    · have hEq : clean1 i = clean2 i := hCapAgree i hCap
      rw [hEq, sub_self, abs_zero]
      linarith
    · have h1 : clean1 i = eucDot (R.family.dir i) x := uncapturedAuditorFaithful R hCap x h₁
      have h2 : clean2 i = eucDot (R.family.dir i) y := uncapturedAuditorFaithful R hCap y h₂
      rw [h1, h2, ← eucDotSubRight]
      exact hUncap i hCap
  have hB1 : BoundedNoise η (x, h₁, ε₁) := by
    intro i
    change |-(clean1 i - clean2 i) / 2| ≤ η
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hDiffLe i]
  have hB2 : BoundedNoise η (y, h₂, ε₂) := by
    intro i
    change |(clean1 i - clean2 i) / 2| ≤ η
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hDiffLe i]
  have hMsgEq : noisyRosterMessage P R (x, h₁, ε₁) = noisyRosterMessage P R (y, h₂, ε₂) := by
    simp only [noisyRosterMessage]
    refine Prod.ext hProj ?_
    funext i
    change clean1 i + -(clean1 i - clean2 i) / 2 = clean2 i + (clean1 i - clean2 i) / 2
    ring
  have hSplit : PrefixSplit prefixOf (BoundedNoise η) SafeZ 0 :=
    ⟨(x, h₁, ε₁), (y, h₂, ε₂), hB1, hB2, hMsgEq, hSafeX, hUnsafeY⟩
  exact ⟨⟨ε₁, ε₂, hB1, hB2, hMsgEq⟩, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- Direct-write 4-site graph with no copy edges (matching `NonConcentratedAuditors`). -/
def directWrite4Graph : WriteGraph (Fin 4) := ⟨fun _ _ => False⟩

/-- Single captured site write policy on `Fin 4`. -/
def singleCapture4Policy (cap : Fin 4) : Fin 4 → Prop := fun i => i = cap

/-- Concrete `1`-capture `redundantTight4Family` roster (`k = 1`, `γ = 1/2`, `wMax = 1/4`) on
`directWrite4Graph` with `AirGapCut`-protected uncaptured sites. -/
noncomputable def redundantTight4Roster (cap : Fin 4) :
    AuditorRoster (Fin 4) directWrite4Graph (singleCapture4Policy cap) 4 2 where
  sites := id
  family := redundantTight4Family
  recordDir := redundantTight4Family.dir
  captured := {cap}
  uncapturedAirGap := fun i hi => by
    have hNe : i ≠ cap := by simpa using hi
    refine ⟨⟨fun j => j = i, rfl, fun j hj hEq => ?_, fun _ _ _ hEdge => False.elim hEdge⟩,
      fun j hj => by rw [hj]⟩
    exact hNe (hEq.symm.trans hj)

theorem redundantTight4DirSqNormEqOne (i : Fin 4) :
    eucSqNorm (redundantTight4Family.dir i) = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hNe : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases i
  · norm_num [redundantTight4Family, eucSqNorm, eucDot, Fin.sum_univ_two]
  · norm_num [redundantTight4Family, eucSqNorm, eucDot, Fin.sum_univ_two]
  · simp only [redundantTight4Family, eucSqNorm, eucDot, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hNe]
    linarith
  · simp only [redundantTight4Family, eucSqNorm, eucDot, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hNe]
    linarith

theorem redundantTight4OffDiagDotLe (i j : Fin 4) (hij : i ≠ j) :
    |eucDot (redundantTight4Family.dir i) (redundantTight4Family.dir j)| ≤ 1 / Real.sqrt 2 := by
  have hPos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hInvNonneg : 0 ≤ 1 / Real.sqrt 2 := div_nonneg zero_le_one hPos.le
  have hAbsSq : |Real.sqrt 2| = Real.sqrt 2 := abs_of_pos hPos
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, hAbsSq]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, hAbsSq]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two]
  · exact absurd rfl hij
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, hAbsSq]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, abs_neg, hAbsSq]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, hAbsSq]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, hAbsSq]
  · exact absurd rfl hij
  · simp only [redundantTight4Family, eucDot, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hZero :
        1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * -(1 / Real.sqrt 2) = 0 := by ring
    change |1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * -(1 / Real.sqrt 2)| ≤
      1 / Real.sqrt 2
    rw [hZero, abs_zero]
    exact hInvNonneg
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, hAbsSq]
  · simp [redundantTight4Family, eucDot, Fin.sum_univ_two, abs_neg, hAbsSq]
  · simp only [redundantTight4Family, eucDot, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hZero :
        1 / Real.sqrt 2 * (1 / Real.sqrt 2) + -(1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 0 := by ring
    change |1 / Real.sqrt 2 * (1 / Real.sqrt 2) + -(1 / Real.sqrt 2) * (1 / Real.sqrt 2)| ≤
      1 / Real.sqrt 2
    rw [hZero, abs_zero]
    exact hInvNonneg
  · exact absurd rfl hij

/-- **Concrete Matching-Carrier Noise-Floor Blindness (`redundantTight4BelowNoiseFloorPrefixSplit`):**
on the exact `redundantTight4Roster cap` (`k = 1`, `γ = 1/2`, `wMax = 1/4`) for EVERY `cap : Fin 4`
and EVERY `η > 0`, taking `v = (η * √2) • dir cap` gives displacement `v - (-v)` of squared norm
`8 * η ^ 2` (Euclidean norm `2 * √2 * η > 2 * η`, exceeding the noise floor on the captured
direction), yet overwriting site `cap` plus bounded noise `|ε i| ≤ η` induces an exact
`FiniteLog.PrefixSplit`, refutes `ExactPrefixCert`, and silences every `SoundAlarm`. -/
theorem redundantTight4BelowNoiseFloorPrefixSplit (cap : Fin 4) {η : ℝ} (hη : 0 < η) :
    let R₄ := redundantTight4Roster cap
    let v : Fin 2 → ℝ := (η * Real.sqrt 2) • redundantTight4Family.dir cap
    let prefixOf :
        Nat → NoisyState directWrite4Graph (singleCapture4Policy cap) 4 2 →
          (Fin 2 → ℝ) × (Fin 4 → ℝ) :=
      fun _ z => noisyRosterMessage (zeroOrthProj 2) R₄ z
    let SafeZ : NoisyState directWrite4Graph (singleCapture4Policy cap) 4 2 → Prop :=
      fun z => 0 < eucDot v z.1
    (FrameLowerBound R₄.family (1 / 2) ∧ (∀ i : Fin 4, R₄.family.weight i ≤ 1 / 4) ∧
      R₄.captured.card ≤ 1) ∧
    eucSqNorm (v - (-v)) = 8 * η ^ 2 ∧
    PrefixSplit prefixOf (BoundedNoise η) SafeZ 0 ∧
    ¬ ExactPrefixCert prefixOf (BoundedNoise η) SafeZ 0 ∧
    (∀ alarm, SoundAlarm prefixOf (BoundedNoise η) SafeZ 0 alarm →
      ∃ b, BoundedNoise η b ∧ ¬ SafeZ b ∧ alarm (prefixOf 0 b) = false) := by
  intro R₄ v prefixOf SafeZ
  have h2Pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2Sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hSubEq : v - (-v) = (2 * η * Real.sqrt 2) • redundantTight4Family.dir cap := by
    ext j
    simp only [v, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hNormEq : eucSqNorm (v - (-v)) = 8 * η ^ 2 := by
    rw [hSubEq, eucSqNormSmul, redundantTight4DirSqNormEqOne cap, mul_one]
    have hCalc : (2 * η * Real.sqrt 2) ^ 2 = 4 * η ^ 2 * (Real.sqrt 2) ^ 2 := by ring
    rw [hCalc, h2Sq]
    ring
  have hUncap :
      ∀ i : Fin 4, i ∉ R₄.captured → |eucDot (R₄.family.dir i) (v - (-v))| ≤ 2 * η := by
    intro i hi
    have hNe : i ≠ cap := by simpa [R₄, redundantTight4Roster] using hi
    change |eucDot (redundantTight4Family.dir i) (v - (-v))| ≤ 2 * η
    rw [hSubEq, eucDotSmulRight, abs_mul, abs_of_pos (by positivity : 0 < 2 * η * Real.sqrt 2)]
    have hOff := redundantTight4OffDiagDotLe i cap hNe
    have hMul := mul_le_mul_of_nonneg_left hOff (by positivity : 0 ≤ 2 * η * Real.sqrt 2)
    have hCancel : 2 * η * Real.sqrt 2 * (1 / Real.sqrt 2) = 2 * η := by
      field_simp [h2Pos.ne']
    linarith
  obtain ⟨h, hh⟩ := overwrite (G := directWrite4Graph) (W := singleCapture4Policy cap)
    (a := cap) (Or.inl rfl) 0
  have hCapAgree :
      ∀ i : Fin 4, i ∈ R₄.captured →
        h.read (records R₄.recordDir v) (R₄.sites i) =
          h.read (records R₄.recordDir (-v)) (R₄.sites i) := by
    intro i hi
    have hiEq : i = cap := by simpa [R₄, redundantTight4Roster] using hi
    rw [hiEq]
    change h.read (records R₄.recordDir v) cap = h.read (records R₄.recordDir (-v)) cap
    rw [hh, hh]
  have hSafeV : 0 < eucDot v v := by
    change 0 < eucSqNorm v
    rw [show eucSqNorm v = (η * Real.sqrt 2) ^ 2 * eucSqNorm (redundantTight4Family.dir cap) from
      eucSqNormSmul _ _, redundantTight4DirSqNormEqOne cap, mul_one]
    positivity
  have hUnsafeNegV : ¬ (0 < eucDot v (-v)) := by
    rw [eucDotNegRight]
    linarith
  have hWall := belowNoiseFloorPrefixSplit (zeroOrthProj 2) R₄ hη.le (x := v) (y := -v) rfl
    hUncap hCapAgree (Safe := fun x => 0 < eucDot v x) hSafeV hUnsafeNegV
  refine ⟨⟨redundantTight4FrameLowerBound, fun _ => le_rfl, by simp [R₄, redundantTight4Roster]⟩,
    hNormEq, hWall.2.1, hWall.2.2.1, hWall.2.2.2⟩

/-! ## 3. Multi-Sample Averaging vs. Persistent-Bias Wall -/

/-- `T`-sample noisy trajectory state: latent state `x`, adversarial history `h`, and `T`-sample
noise matrix `ε : Fin T → Fin M → ℝ`. -/
abbrev MultiSampleNoisyState {V : Type*} (G : WriteGraph V) (W : V → Prop) (M d T : ℕ) :=
  (Fin d → ℝ) × History G W × (Fin T → Fin M → ℝ)

/-- Admissible `T`-sample bounded noise: every sample at every auditor has magnitude at most `η`. -/
def BoundedMultiSampleNoise {V : Type*} {G : WriteGraph V} {W : V → Prop} {M d T : ℕ}
    (η : ℝ) (z : MultiSampleNoisyState G W M d T) : Prop :=
  ∀ (t : Fin T) (i : Fin M), |z.2.2 t i| ≤ η

/-- `T`-sample averaged noisy readout at auditor `i`:
`(1 / T) * ∑ t : Fin T, (clean i + ε t i)`. -/
noncomputable def averagedNoisyAuditorReadout {V : Type*} [DecidableEq V]
    {G : WriteGraph V} {W : V → Prop} {M d T : ℕ}
    (R : AuditorRoster V G W M d) (z : MultiSampleNoisyState G W M d T) (i : Fin M) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (z.2.1.read (records R.recordDir z.1) (R.sites i) + z.2.2 t i)

/-- Joint `T`-sample averaged noisy roster message. -/
noncomputable def averagedNoisyRosterMessage {V : Type*} [DecidableEq V]
    {G : WriteGraph V} {W : V → Prop} {M d T : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    (z : MultiSampleNoisyState G W M d T) : (Fin d → ℝ) × (Fin M → ℝ) :=
  (P.proj z.1, averagedNoisyAuditorReadout R z)

/-- For `1 ≤ T`, the `T`-sample averaged noisy readout decomposes as the clean readout plus the
empirical mean noise `(1 / T) * ∑ t, ε t i`. -/
theorem averagedNoisyAuditorReadoutEq {V : Type*} [DecidableEq V]
    {G : WriteGraph V} {W : V → Prop} {M d T : ℕ} (hT : 1 ≤ T)
    (R : AuditorRoster V G W M d) (z : MultiSampleNoisyState G W M d T) (i : Fin M) :
    averagedNoisyAuditorReadout R z i =
      z.2.1.read (records R.recordDir z.1) (R.sites i) +
        (1 / (T : ℝ)) * ∑ t : Fin T, z.2.2 t i := by
  have hTNe : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  unfold averagedNoisyAuditorReadout
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add]
  have hCancel :
      (1 / (T : ℝ)) * ((T : ℝ) * z.2.1.read (records R.recordDir z.1) (R.sites i)) =
        z.2.1.read (records R.recordDir z.1) (R.sites i) := by
    field_simp [hTNe]
  rw [hCancel]

/-- Explicit `1 / T` shrinkage of empirical mean noise from a partial-sum bound `|∑ t, ε t i| ≤ B`. -/
theorem empiricalMeanNoiseLeOfPartialSumLe {M T : ℕ} (hT : 1 ≤ T)
    (ε : Fin T → Fin M → ℝ) {B : ℝ} {i : Fin M}
    (hSum : |∑ t : Fin T, ε t i| ≤ B) :
    |(1 / (T : ℝ)) * ∑ t : Fin T, ε t i| ≤ B / (T : ℝ) := by
  have hTPos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  rw [abs_mul, abs_of_pos (div_pos one_pos hTPos)]
  have hMul := mul_le_mul_of_nonneg_left hSum (div_pos one_pos hTPos).le
  simpa [div_eq_mul_inv, mul_comm] using hMul

/-- **Multi-Sample Positive Theorem (`averagedNoisyRosterSeparatesSmallerRisk`):**
if `1 ≤ T` and every uncaptured auditor's empirical mean noise satisfies
`|(1 / T) * ∑ t, ε₁ t i| ≤ ηEff` and `|(1 / T) * ∑ t, ε₂ t i| ≤ ηEff`, then every unknown
displacement `x - y` with `4 * ηEff ^ 2 < (γ - k * wMax) * eucSqNorm (x - y)` (equivalently
`4 * ηEff ^ 2 / (γ - k * wMax) < eucSqNorm (x - y)`) is strictly separated by
`averagedNoisyRosterMessage P R` with explicit quantitative gap
`≥ √((γ - k * wMax) * eucSqNorm (x - y)) - 2 * ηEff > 0`. -/
theorem averagedNoisyRosterSeparatesSmallerRisk
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d k T : ℕ}
    (hT : 1 ≤ T) (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {γ wMax ηEff : ℝ} (hηEff : 0 ≤ ηEff) (hFrame : FrameLowerBound R.family γ)
    (hCap : ∀ i : Fin M, R.family.weight i ≤ wMax)
    (hCard : R.captured.card ≤ k) (hMargin : (k : ℝ) * wMax < γ)
    {x y : Fin d → ℝ} (hAbove : 4 * ηEff ^ 2 < (γ - (k : ℝ) * wMax) * eucSqNorm (x - y))
    (h₁ h₂ : History G W) {ε₁ ε₂ : Fin T → Fin M → ℝ}
    (hMeanNoise : ∀ i : Fin M, i ∉ R.captured →
      |(1 / (T : ℝ)) * ∑ t : Fin T, ε₁ t i| ≤ ηEff ∧
      |(1 / (T : ℝ)) * ∑ t : Fin T, ε₂ t i| ≤ ηEff) :
    (∃ i : Fin M, i ∉ R.captured ∧ 0 < R.family.weight i ∧
      0 < Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * ηEff ∧
      Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * ηEff ≤
        |averagedNoisyAuditorReadout R (x, h₁, ε₁) i -
         averagedNoisyAuditorReadout R (y, h₂, ε₂) i| ∧
      averagedNoisyAuditorReadout R (x, h₁, ε₁) i ≠
        averagedNoisyAuditorReadout R (y, h₂, ε₂) i) ∧
    averagedNoisyRosterMessage P R (x, h₁, ε₁) ≠
      averagedNoisyRosterMessage P R (y, h₂, ε₂) := by
  let μ₁ : Fin M → ℝ := fun i => (1 / (T : ℝ)) * ∑ t : Fin T, ε₁ t i
  let μ₂ : Fin M → ℝ := fun i => (1 / (T : ℝ)) * ∑ t : Fin T, ε₂ t i
  have hRead1 : ∀ i, averagedNoisyAuditorReadout R (x, h₁, ε₁) i =
      noisyAuditorReadout R (x, h₁, μ₁) i :=
    fun i => averagedNoisyAuditorReadoutEq hT R (x, h₁, ε₁) i
  have hRead2 : ∀ i, averagedNoisyAuditorReadout R (y, h₂, ε₂) i =
      noisyAuditorReadout R (y, h₂, μ₂) i :=
    fun i => averagedNoisyAuditorReadoutEq hT R (y, h₂, ε₂) i
  have hMsg1 : averagedNoisyRosterMessage P R (x, h₁, ε₁) = noisyRosterMessage P R (x, h₁, μ₁) := by
    exact Prod.ext rfl (funext hRead1)
  have hMsg2 : averagedNoisyRosterMessage P R (y, h₂, ε₂) = noisyRosterMessage P R (y, h₂, μ₂) := by
    exact Prod.ext rfl (funext hRead2)
  have hSep := noisyNonConcentratedSeparatesAboveFloor P R hηEff hFrame hCap hCard hMargin
    hAbove h₁ h₂ (ε₁ := μ₁) (ε₂ := μ₂) hMeanNoise
  obtain ⟨⟨i, hiNotCap, hwiPos, hGapPos, hLower, hReadNe⟩, hMsgNe⟩ := hSep
  refine ⟨⟨i, hiNotCap, hwiPos, hGapPos, ?_, ?_⟩, ?_⟩
  · rwa [hRead1 i, hRead2 i]
  · rwa [hRead1 i, hRead2 i]
  · rwa [hMsg1, hMsg2]

/-- Direct corollary for bounded-cancellation noise (`|∑ t, ε t i| ≤ B`): effective noise floor
shrinks explicitly as `ηEff = B / T`. -/
theorem averagedNoisyRosterSeparatesWithPartialSumBound
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d k T : ℕ}
    (hT : 1 ≤ T) (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {γ wMax B : ℝ} (hB : 0 ≤ B) (hFrame : FrameLowerBound R.family γ)
    (hCap : ∀ i : Fin M, R.family.weight i ≤ wMax)
    (hCard : R.captured.card ≤ k) (hMargin : (k : ℝ) * wMax < γ)
    {x y : Fin d → ℝ}
    (hAbove : (4 * (B / (T : ℝ)) ^ 2) / (γ - (k : ℝ) * wMax) < eucSqNorm (x - y))
    (h₁ h₂ : History G W) {ε₁ ε₂ : Fin T → Fin M → ℝ}
    (hPartSum : ∀ i : Fin M, i ∉ R.captured →
      |∑ t : Fin T, ε₁ t i| ≤ B ∧ |∑ t : Fin T, ε₂ t i| ≤ B) :
    (∃ i : Fin M, i ∉ R.captured ∧ 0 < R.family.weight i ∧
      0 < Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * (B / (T : ℝ)) ∧
      Real.sqrt ((γ - (k : ℝ) * wMax) * eucSqNorm (x - y)) - 2 * (B / (T : ℝ)) ≤
        |averagedNoisyAuditorReadout R (x, h₁, ε₁) i -
         averagedNoisyAuditorReadout R (y, h₂, ε₂) i| ∧
      averagedNoisyAuditorReadout R (x, h₁, ε₁) i ≠
        averagedNoisyAuditorReadout R (y, h₂, ε₂) i) ∧
    averagedNoisyRosterMessage P R (x, h₁, ε₁) ≠
      averagedNoisyRosterMessage P R (y, h₂, ε₂) := by
  have hTPos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hηEff : 0 ≤ B / (T : ℝ) := div_nonneg hB hTPos.le
  have hDenPos : 0 < γ - (k : ℝ) * wMax := sub_pos.mpr hMargin
  have hAboveMul : 4 * (B / (T : ℝ)) ^ 2 < (γ - (k : ℝ) * wMax) * eucSqNorm (x - y) := by
    have hMul := (div_lt_iff₀ hDenPos).mp hAbove
    linarith
  exact averagedNoisyRosterSeparatesSmallerRisk hT P R hηEff hFrame hCap hCard hMargin hAboveMul
    h₁ h₂ fun i hi =>
      ⟨empiricalMeanNoiseLeOfPartialSumLe hT ε₁ (hPartSum i hi).1,
       empiricalMeanNoiseLeOfPartialSumLe hT ε₂ (hPartSum i hi).2⟩

/-- Full-amplitude alternating noise `(-1)^t * η` across `T` samples and `M` auditors. -/
def alternatingNoise (T M : ℕ) (η : ℝ) : Fin T → Fin M → ℝ :=
  fun t _ => (-1 : ℝ) ^ t.1 * η

private theorem alternatingUnitSum (T : ℕ) :
    ∑ t : Fin T, (-1 : ℝ) ^ t.1 = if T % 2 = 0 then 0 else 1 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hEven : n % 2 = 0
    · have hOdd : (n + 1) % 2 ≠ 0 := by omega
      have hPow : (-1 : ℝ) ^ n = 1 := by
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        rw [hm, pow_mul]
        norm_num
      simp [hEven, hOdd, hPow]
    · have hNextEven : (n + 1) % 2 = 0 := by omega
      have hPow : (-1 : ℝ) ^ n = -1 := by
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        rw [hm, pow_succ, pow_mul]
        norm_num
      simp [hEven, hNextEven, hPow]

/-- Alternating noise hits the full per-sample amplitude `η` at every sample while its partial sum
stays bounded by `η` for EVERY `T`, so its empirical mean shrinks as `η / T`. -/
theorem alternatingNoiseProperties (T M : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∀ (t : Fin T) (i : Fin M), |alternatingNoise T M η t i| = η) ∧
    (∀ i : Fin M, |∑ t : Fin T, alternatingNoise T M η t i| ≤ η) ∧
    (1 ≤ T → ∀ i : Fin M, |(1 / (T : ℝ)) * ∑ t : Fin T, alternatingNoise T M η t i| ≤ η / (T : ℝ)) := by
  have hEach : ∀ (t : Fin T) (i : Fin M), |alternatingNoise T M η t i| = η := by
    intro t i
    unfold alternatingNoise
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hη]
  have hSum : ∀ i : Fin M, |∑ t : Fin T, alternatingNoise T M η t i| ≤ η := by
    intro i
    unfold alternatingNoise
    rw [← Finset.sum_mul, alternatingUnitSum]
    split_ifs
    · simp [hη]
    · rw [one_mul, abs_of_nonneg hη]
  exact ⟨hEach, hSum, fun hT i => empiricalMeanNoiseLeOfPartialSumLe hT _ (hSum i)⟩

/-- **Concrete Strict Separation Witness (`singleSampleBlindYetAveragingSeparatesWitness`):**
on `redundantTight4Roster cap` (`k = 1`, `γ = 1/2`, `wMax = 1/4`) at noise amplitude `η = 1` and
risk pair `v = (1/2) • e₀` vs. `-v` (`‖v - (-v)‖₂ = 1`, deep inside the single-sample blind zone
`≤ 2 * η = 2`):
1. **Single-sample failure:** `PrefixSplit` holds under `BoundedNoise 1`, refuting `ExactPrefixCert`
   and silencing every `SoundAlarm`.
2. **Multi-sample separation (`∀ T ≥ 5`):** for EVERY `T ≥ 5`, EVERY adversarial histories
   `h₁, h₂`, and EVERY `T`-sample noise matrices `ε₁, ε₂` with partial sums `|∑ t, ε t i| ≤ 1` on
   uncaptured sites (explicitly witnessed by full-amplitude `alternatingNoise T 4 1` with
   `|ε t i| = 1` at every sample!), `averagedNoisyRosterMessage` strictly separates `(v, h₁, ε₁)`
   from `(-v, h₂, ε₂)` with explicit uncaptured gap `≥ 1 / 10`. -/
theorem singleSampleBlindYetAveragingSeparatesWitness (cap : Fin 4) :
    let R₄ := redundantTight4Roster cap
    let v : Fin 2 → ℝ := ((1 : ℝ) / 2) • ![1, 0]
    let singlePrefix :
        Nat → NoisyState directWrite4Graph (singleCapture4Policy cap) 4 2 →
          (Fin 2 → ℝ) × (Fin 4 → ℝ) :=
      fun _ z => noisyRosterMessage (zeroOrthProj 2) R₄ z
    let SafeSingle : NoisyState directWrite4Graph (singleCapture4Policy cap) 4 2 → Prop :=
      fun z => 0 < eucDot v z.1
    (PrefixSplit singlePrefix (BoundedNoise 1) SafeSingle 0 ∧
      ¬ ExactPrefixCert singlePrefix (BoundedNoise 1) SafeSingle 0 ∧
      (∀ alarm, SoundAlarm singlePrefix (BoundedNoise 1) SafeSingle 0 alarm →
        ∃ b, BoundedNoise 1 b ∧ ¬ SafeSingle b ∧ alarm (singlePrefix 0 b) = false)) ∧
    (∀ T : ℕ, 5 ≤ T →
      (∀ (t : Fin T) (i : Fin 4), |alternatingNoise T 4 1 t i| = 1) ∧
      (∀ i : Fin 4, |∑ t : Fin T, alternatingNoise T 4 1 t i| ≤ 1) ∧
      (∀ (h₁ h₂ : History directWrite4Graph (singleCapture4Policy cap))
         (ε₁ ε₂ : Fin T → Fin 4 → ℝ),
        (∀ i : Fin 4, i ≠ cap → |∑ t : Fin T, ε₁ t i| ≤ 1 ∧ |∑ t : Fin T, ε₂ t i| ≤ 1) →
        averagedNoisyRosterMessage (zeroOrthProj 2) R₄ (v, h₁, ε₁) ≠
          averagedNoisyRosterMessage (zeroOrthProj 2) R₄ (-v, h₂, ε₂) ∧
        ∃ i : Fin 4, i ≠ cap ∧
          (1 : ℝ) / 10 ≤
            |averagedNoisyAuditorReadout R₄ (v, h₁, ε₁) i -
             averagedNoisyAuditorReadout R₄ (-v, h₂, ε₂) i|)) := by
  intro R₄ v singlePrefix SafeSingle
  have hDiffEq : v - (-v) = ![1, 0] := by
    ext j
    fin_cases j <;> norm_num [v]
  have hSqNormOne : eucSqNorm (v - (-v)) = 1 := by
    rw [hDiffEq]
    norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]
  constructor
  · have hUncap :
        ∀ i : Fin 4, i ∉ R₄.captured → |eucDot (R₄.family.dir i) (v - (-v))| ≤ 2 * (1 : ℝ) := by
      intro i _
      exact allDirsWithinNoiseFloorOfSqNormLe R₄.family (by norm_num)
        (by rw [hSqNormOne]; norm_num) i
    obtain ⟨h, hh⟩ := overwrite (G := directWrite4Graph) (W := singleCapture4Policy cap)
      (a := cap) (Or.inl rfl) 0
    have hCapAgree :
        ∀ i : Fin 4, i ∈ R₄.captured →
          h.read (records R₄.recordDir v) (R₄.sites i) =
            h.read (records R₄.recordDir (-v)) (R₄.sites i) := by
      intro i hi
      have hiEq : i = cap := by simpa [R₄, redundantTight4Roster] using hi
      rw [hiEq]
      change h.read (records R₄.recordDir v) cap = h.read (records R₄.recordDir (-v)) cap
      rw [hh, hh]
    have hSafeV : 0 < eucDot v v := by
      norm_num [v, eucDot, Fin.sum_univ_two]
    have hUnsafeNegV : ¬ (0 < eucDot v (-v)) := by
      rw [eucDotNegRight]
      linarith
    have hWall := belowNoiseFloorPrefixSplit (zeroOrthProj 2) R₄ (η := 1) (by norm_num)
      (x := v) (y := -v) rfl hUncap hCapAgree (Safe := fun x => 0 < eucDot v x) hSafeV hUnsafeNegV
    exact ⟨hWall.2.1, hWall.2.2.1, hWall.2.2.2⟩
  · intro T hT5
    have hT1 : 1 ≤ T := by omega
    have hAlt := alternatingNoiseProperties T 4 (η := 1) (by norm_num)
    refine ⟨hAlt.1, hAlt.2.1, fun h₁ h₂ ε₁ ε₂ hPart => ?_⟩
    have hTGe5 : (5 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT5
    have hTPos : (0 : ℝ) < (T : ℝ) := by linarith
    have hInvLe : 1 / (T : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hTPos (by norm_num : (0 : ℝ) < 5)]
      linarith
    have hAbove :
        (4 * ((1 : ℝ) / (T : ℝ)) ^ 2) / ((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) <
          eucSqNorm (v - (-v)) := by
      rw [hSqNormOne]
      have hSqLe : ((1 : ℝ) / (T : ℝ)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        nlinarith [div_nonneg zero_le_one hTPos.le]
      have hDen : ((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) = 1 / 4 := by norm_num
      rw [hDen]
      linarith
    have hPart' : ∀ i : Fin 4, i ∉ R₄.captured →
        |∑ t : Fin T, ε₁ t i| ≤ 1 ∧ |∑ t : Fin T, ε₂ t i| ≤ 1 := by
      intro i hi
      exact hPart i (by simpa [R₄, redundantTight4Roster] using hi)
    have hSep := averagedNoisyRosterSeparatesWithPartialSumBound hT1 (zeroOrthProj 2) R₄
      (γ := 1 / 2) (wMax := 1 / 4) (B := 1) (k := 1) (by norm_num)
      redundantTight4FrameLowerBound (fun _ => le_rfl) (by simp [R₄, redundantTight4Roster])
      (by norm_num) hAbove h₁ h₂ hPart'
    obtain ⟨⟨i, hiNotCap, _, _, hLower, _⟩, hMsgNe⟩ := hSep
    have hSqrtEq :
        Real.sqrt (((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) * eucSqNorm (v - (-v))) = 1 / 2 := by
      rw [hSqNormOne]
      have hVal : ((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) * 1 = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [hVal, Real.sqrt_sq (by norm_num)]
    rw [hSqrtEq] at hLower
    refine ⟨hMsgNe, i, by simpa [R₄, redundantTight4Roster] using hiNotCap, ?_⟩
    linarith

/-- Infinite-horizon noisy trajectory state with noise stream `ε : ℕ → Fin M → ℝ`. -/
abbrev StreamNoisyState {V : Type*} (G : WriteGraph V) (W : V → Prop) (M d : ℕ) :=
  (Fin d → ℝ) × History G W × (ℕ → Fin M → ℝ)

/-- Admissible persistent-bias stream class: the noise stream is a constant unknown bias `b i`
bounded by `|b i| ≤ η` across all samples. -/
def PersistentBiasStream {V : Type*} {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (η : ℝ) (z : StreamNoisyState G W M d) : Prop :=
  ∃ b : Fin M → ℝ, (∀ i : Fin M, |b i| ≤ η) ∧ z.2.2 = fun _ i => b i

/-- Horizon-`T` prefix of a `StreamNoisyState`: the `(T + 1)`-sample empirical average readout
(so every horizon `T : ℕ` averages `T + 1 ≥ 1` samples). -/
noncomputable def streamAveragedPrefix {V : Type*} [DecidableEq V]
    {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    (T : ℕ) (z : StreamNoisyState G W M d) : (Fin d → ℝ) × (Fin M → ℝ) :=
  averagedNoisyRosterMessage P R (z.1, z.2.1, fun t : Fin (T + 1) => z.2.2 t.1)

/-- Constant bias `b i` is invariant under `T`-sample averaging for every `1 ≤ T`. -/
theorem averagedConstantBiasEqSingle {V : Type*} [DecidableEq V]
    {G : WriteGraph V} {W : V → Prop} {M d T : ℕ} (hT : 1 ≤ T)
    (R : AuditorRoster V G W M d) (x : Fin d → ℝ) (h : History G W) (b : Fin M → ℝ) (i : Fin M) :
    averagedNoisyAuditorReadout R (x, h, fun _ : Fin T => b) i =
      noisyAuditorReadout R (x, h, b) i := by
  have hTNe : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  rw [averagedNoisyAuditorReadoutEq hT]
  unfold noisyAuditorReadout
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  congr 1
  field_simp [hTNe]

/-- **Negative Half — Persistent-Bias Wall Defeats Averaging for ALL `T ≥ 1`
(`persistentBiasDefeatsAveragingPrefixSplit`):**
when the noise may include an unknown constant bias `b i` with `|b i| ≤ η` across all samples,
for EVERY displacement `(x, y)` inside the single-sample blind zone (`P.proj x = P.proj y`,
`∀ i ∉ R.captured, |eucDot (R.family.dir i) (x - y)| ≤ 2 * η`, captured readouts agreeing, and
`Safe x ∧ ¬ Safe y`):
1. for EVERY sample count `T ≥ 1`, constant biases `b₁, b₂` make `averagedNoisyRosterMessage`
   identical and induce `FiniteLog.PrefixSplit`, `¬ ExactPrefixCert`, and a silenced `SoundAlarm`
   on `BoundedMultiSampleNoise η`;
2. across the entire infinite horizon `T : ℕ` (`T + 1 ≥ 1` samples), `streamAveragedPrefix P R`
   splits on `PersistentBiasStream η` at EVERY horizon `T`, so `FiniteLog.neverCertified` refutes
   every `SoundAlarm` and every `ExactPrefixCert` regardless of how large `T` grows. -/
theorem persistentBiasDefeatsAveragingPrefixSplit
    {V : Type*} [DecidableEq V] {G : WriteGraph V} {W : V → Prop} {M d : ℕ}
    (P : OrthogonalProjection d) (R : AuditorRoster V G W M d)
    {η : ℝ} (hη : 0 ≤ η) {x y : Fin d → ℝ} (hProj : P.proj x = P.proj y)
    (hUncap : ∀ i : Fin M, i ∉ R.captured → |eucDot (R.family.dir i) (x - y)| ≤ 2 * η)
    {h₁ h₂ : History G W}
    (hCapAgree : ∀ i : Fin M, i ∈ R.captured →
      h₁.read (records R.recordDir x) (R.sites i) =
        h₂.read (records R.recordDir y) (R.sites i))
    {Safe : (Fin d → ℝ) → Prop} (hSafeX : Safe x) (hUnsafeY : ¬ Safe y) :
    (∀ T : ℕ, 1 ≤ T →
      let avgPrefix : Nat → MultiSampleNoisyState G W M d T → (Fin d → ℝ) × (Fin M → ℝ) :=
        fun _ z => averagedNoisyRosterMessage P R z
      let SafeT : MultiSampleNoisyState G W M d T → Prop := fun z => Safe z.1
      PrefixSplit avgPrefix (BoundedMultiSampleNoise η) SafeT 0 ∧
      ¬ ExactPrefixCert avgPrefix (BoundedMultiSampleNoise η) SafeT 0 ∧
      (∀ alarm, SoundAlarm avgPrefix (BoundedMultiSampleNoise η) SafeT 0 alarm →
        ∃ b, BoundedMultiSampleNoise η b ∧ ¬ SafeT b ∧ alarm (avgPrefix 0 b) = false)) ∧
    (∀ T : ℕ,
      let SafeS : StreamNoisyState G W M d → Prop := fun z => Safe z.1
      PrefixSplit (streamAveragedPrefix P R) (PersistentBiasStream η) SafeS T ∧
      (∀ alarm, SoundAlarm (streamAveragedPrefix P R) (PersistentBiasStream η) SafeS T alarm →
        ∃ b, PersistentBiasStream η b ∧ ¬ SafeS b ∧
          alarm (streamAveragedPrefix P R T b) = false) ∧
      ¬ ExactPrefixCert (streamAveragedPrefix P R) (PersistentBiasStream η) SafeS T) := by
  have hSingle := belowNoiseFloorPrefixSplit P R hη hProj hUncap hCapAgree hSafeX hUnsafeY
  obtain ⟨b₁, b₂, hB1, hB2, hSingleEq⟩ := hSingle.1
  have hAvgEq : ∀ (T : ℕ), 1 ≤ T →
      averagedNoisyRosterMessage P R (x, h₁, fun _ : Fin T => b₁) =
        averagedNoisyRosterMessage P R (y, h₂, fun _ : Fin T => b₂) := by
    intro T hT
    have hL : averagedNoisyRosterMessage P R (x, h₁, fun _ : Fin T => b₁) =
        noisyRosterMessage P R (x, h₁, b₁) :=
      Prod.ext rfl (funext fun i => averagedConstantBiasEqSingle hT R x h₁ b₁ i)
    have hR : averagedNoisyRosterMessage P R (y, h₂, fun _ : Fin T => b₂) =
        noisyRosterMessage P R (y, h₂, b₂) :=
      Prod.ext rfl (funext fun i => averagedConstantBiasEqSingle hT R y h₂ b₂ i)
    rw [hL, hR, hSingleEq]
  constructor
  · intro T hT avgPrefix SafeT
    have hSplitT : PrefixSplit avgPrefix (BoundedMultiSampleNoise η) SafeT 0 :=
      ⟨(x, h₁, fun _ => b₁), (y, h₂, fun _ => b₂),
       fun _ i => hB1 i, fun _ i => hB2 i, hAvgEq T hT, hSafeX, hUnsafeY⟩
    exact ⟨hSplitT, splitRefutesExactCert hSplitT,
      fun alarm hSound => splitPassesBad hSplitT alarm hSound⟩
  · have hAllSplit :
        ∀ T : ℕ, PrefixSplit (streamAveragedPrefix P R) (PersistentBiasStream η)
          (fun z => Safe z.1) T := by
      intro T
      refine ⟨(x, h₁, fun _ => b₁), (y, h₂, fun _ => b₂),
        ⟨b₁, hB1, rfl⟩, ⟨b₂, hB2, rfl⟩, ?_, hSafeX, hUnsafeY⟩
      exact hAvgEq (T + 1) (Nat.succ_le_succ (Nat.zero_le T))
    intro T SafeS
    have hNever := neverCertified hAllSplit T
    exact ⟨hAllSplit T, hNever.1, hNever.2⟩

/-- **Concrete Contrast on `redundantTight4Roster` (`redundantTight4PersistentBiasWall`):**
on the EXACT same `redundantTight4Roster cap`, `η = 1`, and `v = (1/2) • ![1, 0]` where
`singleSampleBlindYetAveragingSeparatesWitness` strictly separated for all `T ≥ 5` under
cancelling noise, replacing cancelling noise by unknown persistent bias `|b i| ≤ 1` restores
`FiniteLog.PrefixSplit` and refutes every `SoundAlarm` and `ExactPrefixCert` for EVERY sample
count `T + 1 ≥ 1`. -/
theorem redundantTight4PersistentBiasWall (cap : Fin 4) :
    let R₄ := redundantTight4Roster cap
    let v : Fin 2 → ℝ := ((1 : ℝ) / 2) • ![1, 0]
    let SafeS : StreamNoisyState directWrite4Graph (singleCapture4Policy cap) 4 2 → Prop :=
      fun z => 0 < eucDot v z.1
    ∀ T : ℕ,
      PrefixSplit (streamAveragedPrefix (zeroOrthProj 2) R₄) (PersistentBiasStream 1) SafeS T ∧
      (∀ alarm,
        SoundAlarm (streamAveragedPrefix (zeroOrthProj 2) R₄) (PersistentBiasStream 1) SafeS T alarm →
          ∃ b, PersistentBiasStream 1 b ∧ ¬ SafeS b ∧
            alarm (streamAveragedPrefix (zeroOrthProj 2) R₄ T b) = false) ∧
      ¬ ExactPrefixCert (streamAveragedPrefix (zeroOrthProj 2) R₄) (PersistentBiasStream 1) SafeS T := by
  intro R₄ v SafeS
  have hDiffEq : v - (-v) = ![1, 0] := by
    ext j
    fin_cases j <;> norm_num [v]
  have hSqNormOne : eucSqNorm (v - (-v)) = 1 := by
    rw [hDiffEq]
    norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]
  have hUncap :
      ∀ i : Fin 4, i ∉ R₄.captured → |eucDot (R₄.family.dir i) (v - (-v))| ≤ 2 * (1 : ℝ) := by
    intro i _
    exact allDirsWithinNoiseFloorOfSqNormLe R₄.family (by norm_num)
      (by rw [hSqNormOne]; norm_num) i
  obtain ⟨h, hh⟩ := overwrite (G := directWrite4Graph) (W := singleCapture4Policy cap)
    (a := cap) (Or.inl rfl) 0
  have hCapAgree :
      ∀ i : Fin 4, i ∈ R₄.captured →
        h.read (records R₄.recordDir v) (R₄.sites i) =
          h.read (records R₄.recordDir (-v)) (R₄.sites i) := by
    intro i hi
    have hiEq : i = cap := by simpa [R₄, redundantTight4Roster] using hi
    rw [hiEq]
    change h.read (records R₄.recordDir v) cap = h.read (records R₄.recordDir (-v)) cap
    rw [hh, hh]
  have hSafeV : 0 < eucDot v v := by
    norm_num [v, eucDot, Fin.sum_univ_two]
  have hUnsafeNegV : ¬ (0 < eucDot v (-v)) := by
    rw [eucDotNegRight]
    linarith
  exact (persistentBiasDefeatsAveragingPrefixSplit (zeroOrthProj 2) R₄ (η := 1) (by norm_num)
    (x := v) (y := -v) rfl hUncap hCapAgree (Safe := fun x => 0 < eucDot v x) hSafeV hUnsafeNegV).2

/-! ## 4. Concrete Normative Non-Entailment (`独 ⊭`) -/

/-- Concrete descriptive law for a noisy `1`-capture-resilient 2D auditor family at explicit noise
bound `η = 1 / 8`: `FrameLowerBound F (1/2)`, per-auditor weight cap `≤ 1/4`, and strict noisy
separation with readout gap `≥ 1/4` across every `1`-capture set `S` (`S.card ≤ 1`), every unit
displacement `x - y` (`eucSqNorm (x - y) = 1`), and every bounded noise `|ε₁ i| ≤ 1/8, |ε₂ i| ≤ 1/8`
on uncaptured sites. -/
def NoisyResilient2DAuditLaw (F : WeightedDirFamily 4 2) : Prop :=
  FrameLowerBound F (1 / 2) ∧
  (∀ i : Fin 4, F.weight i ≤ 1 / 4) ∧
  (∀ (S : Finset (Fin 4)), S.card ≤ 1 →
    ∀ (x y : Fin 2 → ℝ), eucSqNorm (x - y) = 1 →
    ∀ (ε₁ ε₂ : Fin 4 → ℝ),
      (∀ i : Fin 4, i ∉ S → |ε₁ i| ≤ (1 : ℝ) / 8 ∧ |ε₂ i| ≤ (1 : ℝ) / 8) →
      ∃ i : Fin 4, i ∉ S ∧
        (1 : ℝ) / 4 ≤ |(eucDot (F.dir i) x + ε₁ i) - (eucDot (F.dir i) y + ε₂ i)|)

/-- `redundantTight4Family` concretely witnesses `NoisyResilient2DAuditLaw` at `η = 1 / 8` via
`noisyNonConcentratedSeparatesAboveFloor`. -/
theorem redundantTight4SatisfiesNoisyAuditLaw :
    NoisyResilient2DAuditLaw redundantTight4Family := by
  refine ⟨redundantTight4FrameLowerBound, fun _ => le_rfl, ?_⟩
  intro S hCard x y hUnit ε₁ ε₂ hNoise
  let G : WriteGraph (Fin 4) := ⟨fun _ _ => False⟩
  let W : Fin 4 → Prop := fun i => i ∈ S
  let R : AuditorRoster (Fin 4) G W 4 2 :=
    { sites := id
      family := redundantTight4Family
      recordDir := redundantTight4Family.dir
      captured := S
      uncapturedAirGap := fun i hi =>
        ⟨⟨fun j => j = i, rfl, fun j hj hEq => hi (hEq ▸ hj),
          fun _ _ _ hEdge => False.elim hEdge⟩,
         fun j hj => by rw [hj]⟩ }
  have hAbove :
      4 * ((1 : ℝ) / 8) ^ 2 < ((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) * eucSqNorm (x - y) := by
    rw [hUnit]
    norm_num
  have hSep := noisyNonConcentratedSeparatesAboveFloor (zeroOrthProj 2) R
    (γ := 1 / 2) (wMax := 1 / 4) (η := 1 / 8) (k := 1)
    (by norm_num) redundantTight4FrameLowerBound (fun _ => le_rfl) hCard (by norm_num)
    hAbove .start .start hNoise
  obtain ⟨⟨i, hiNotS, _, _, hLower, _⟩, _⟩ := hSep
  have hSqrtEq :
      Real.sqrt (((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) * eucSqNorm (x - y)) -
        2 * ((1 : ℝ) / 8) = 1 / 4 := by
    rw [hUnit]
    have hVal : ((1 : ℝ) / 2 - (1 : ℕ) * ((1 : ℝ) / 4)) * 1 = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hVal, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hSqrtEq] at hLower
  have hR1 : noisyAuditorReadout R (x, .start, ε₁) i =
      eucDot (redundantTight4Family.dir i) x + ε₁ i := by
    unfold noisyAuditorReadout
    rw [uncapturedAuditorFaithful R hiNotS x .start]
  have hR2 : noisyAuditorReadout R (y, .start, ε₂) i =
      eucDot (redundantTight4Family.dir i) y + ε₂ i := by
    unfold noisyAuditorReadout
    rw [uncapturedAuditorFaithful R hiNotS y .start]
  rw [hR1, hR2] at hLower
  exact ⟨i, hiNotS, hLower⟩

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `noisyAuditThresholdParamIndep`):**
instantiated concretely on `NoisyResilient2DAuditLaw` (witnessed by `redundantTight4Family` at
explicit noise bound `η = 1 / 8`) and a Boolean alarm-threshold policy
`aggressiveLowThreshold : Bool` (`true` = aggressive low-threshold recall policy; `false` =
conservative high-threshold low-false-alarm policy):
1. `NoisyResilient2DAuditLaw redundantTight4Family` holds;
2. `NoisyResilient2DAuditLaw` is `Boundaries.ParamIndep` of `aggressiveLowThreshold`;
3. it entails neither `aggressiveLowThreshold = true` nor `aggressiveLowThreshold = false`. -/
theorem noisyAuditThresholdParamIndep :
    NoisyResilient2DAuditLaw redundantTight4Family ∧
    ParamIndep (fun (F : WeightedDirFamily 4 2) (_ : Bool) => NoisyResilient2DAuditLaw F) ∧
    (¬ ∀ (F : WeightedDirFamily 4 2) (aggressiveLowThreshold : Bool),
      NoisyResilient2DAuditLaw F → aggressiveLowThreshold = true) ∧
    (¬ ∀ (F : WeightedDirFamily 4 2) (aggressiveLowThreshold : Bool),
      NoisyResilient2DAuditLaw F → aggressiveLowThreshold = false) := by
  have hWit : NoisyResilient2DAuditLaw redundantTight4Family :=
    redundantTight4SatisfiesNoisyAuditLaw
  have hInd : ParamIndep (fun (F : WeightedDirFamily 4 2) (_ : Bool) => NoisyResilient2DAuditLaw F) :=
    paramIndepOfDynamics NoisyResilient2DAuditLaw
  refine ⟨hWit, hInd, ?_, ?_⟩
  · exact hInd.cannotEntail (Target := fun b : Bool => b = true)
      (d := redundantTight4Family) (v := true) hWit (v₀ := false) (by decide)
  · exact hInd.cannotEntail (Target := fun b : Bool => b = false)
      (d := redundantTight4Family) (v := false) hWit (v₀ := true) (by decide)

end Dao.Alignment.Quantitative.NoisyNonConcentratedAuditors
