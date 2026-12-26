import Dao.Core.Extensions.AttentionAndCompression
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Core.Structure.CausalCompression
import Dao.Core.Structure.SurgicalIntervention
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Dynamics.MetastabilityAndFlux
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Dao.Learning.Discrete.RelationalGenesis
import Dao.Learning.Neural.AttentionAndICL
import Dao.Learning.Neural.CompressionAndGrokking
import Dao.Learning.Neural.SuperpositionAndLoRA

/-!
# Parametric ε-Bridge, Readout Bisimulation and Surgical Resolution

**Main theorem.** `weightDecayReadoutConvergesToGivenQuotient`: constructs a causal compression system from a given quotient `q` whose weight-decay readout converges while stripping spurious directions.

**Main theorem.** `readoutBisimZeroIff`: at tolerance `0`, readout bisimulation agrees exactly with `CausalEquiv`.

Proved inside this model:
- `ApproxCausalQuotient` and `ApproxWriteIsolated` parametric `ε`-tolerance families and `ε = 0` limits.
- `weightDecayReadoutConvergesToGivenQuotient` (compat alias
  `grokkingPhaseTransitionInstantiatesCausalQuotient`), `staircaseDepthAndCodebookCosts`,
  and `superpositionOverloadTradeoff`.
- Merged `CausalReadout`: `readoutBisim`, `fiberReadoutBisim`, `readoutBisimZeroIff`,
  `fiberCausalEquivOfZero`, `fiberReadoutBisimOfTendsto`, `fiberCausalEquivOfTendsto`.
- Merged `SurgicalReadout`: `recordChannels`, `writeIsolationOfReadoutMargin`,
  `surgicalQuotientOfReadoutMargin`, `surgicalQuotientOfZeroWrite`.

External assumptions & scope:
- Absorbs the former micro-shards `CausalReadout.lean` and `SurgicalReadout.lean`.
- 5 analogies (`approxCausalQuotient{ZeroIff,OfTendsto}`, `approxWriteIsolatedZeroIff{,Real}`,
  `superpositionOverloadTradeoff`) migrated from `@[refines]` to `@[analogous_to]`.
- `weightDecayReadoutConvergesToGivenQuotient` constructs `C` directly from a given quotient `q`;
  it does not derive `q` endogenously from GD trajectories.

Contract:
- Mathlib extension (`Dao.Learning.Neural`); zero imports from `Dao.Alignment`.
-/

namespace Dao.Learning.Neural.CompressionBridge

open scoped BigOperators Topology
open Classical
open Filter
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint

open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.Extensions.AttentionAndCompression
open Dao.Core.Structure.CausalCompression
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking
open Dao.Analysis.Dynamics.MetastabilityAndFlux
open Dao.Learning.Discrete.RelationalGenesis
open Dao.Learning.Neural.CompressionAndGrokking
open Dao.Learning.Neural.AttentionAndICL
open Dao.Learning.Neural.SuperpositionAndLoRA

/-! ## 0. Parametric `ε`-families and their exact `ε = 0` limits -/

section ApproxQuotient

variable {S Q Idx Mech Out : Type*} {Val : Idx → Type*}

/-- **`ε`-approximate causal quotient.** `q` is exactly closed under the passive and admissible
surgical dynamics of `C`, while the real-valued readout `pred` varies by at most `ε` on each
`q`-fiber. The dynamics are discrete; only the readout carries a continuous tolerance. -/
structure ApproxCausalQuotient
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    {Q' : Type*} (pred : S → ℝ) (q : S → Q') (ε : ℝ) : Prop where
  readoutApprox : ∀ s t, q s = q t → |pred s - pred t| ≤ ε
  passiveClosed : PassiveClosed q (passiveStep C.modular C.sys)
  surgicalClosed : SurgicalFiberClosure q C.modular C.sys C.interventions

/-- Tolerances are monotone: an `ε`-quotient is an `ε'`-quotient for every `ε ≤ ε'`. -/
theorem ApproxCausalQuotient.mono
    {C : CausalCompressionSystem S Q Idx Val Mech Out} {Q' : Type*}
    {pred : S → ℝ} {q : S → Q'} {ε ε' : ℝ}
    (h : ApproxCausalQuotient C pred q ε) (hle : ε ≤ ε') :
    ApproxCausalQuotient C pred q ε' :=
  ⟨fun s t hq => (h.readoutApprox s t hq).trans hle, h.passiveClosed, h.surgicalClosed⟩

/-- The `ε` readout bound propagates along the dynamics: from any `q`-equal pair, one passive step
or any admissible surgical step `do(i ← m')` keeps the readout discrepancy `≤ ε`. -/
theorem ApproxCausalQuotient.propagates
    {C : CausalCompressionSystem S Q Idx Val Mech Out} {Q' : Type*}
    {pred : S → ℝ} {q : S → Q'} {ε : ℝ}
    (h : ApproxCausalQuotient C pred q ε) {s t : S} (hq : q s = q t) :
    |pred (passiveStep C.modular C.sys s) - pred (passiveStep C.modular C.sys t)| ≤ ε ∧
    ∀ i m', C.interventions i m' →
      |pred (doStep C.modular C.sys i m' s) - pred (doStep C.modular C.sys i m' t)| ≤ ε := by
  refine ⟨h.readoutApprox _ _ ?_, fun i m' hi => h.readoutApprox _ _ (h.surgicalClosed i m' hi s t hq)⟩
  exact (passiveClosedIffFiberFunctional q (passiveStep C.modular C.sys)).mp h.passiveClosed s t hq

/-- **Flagship limit (`approxCausalQuotientZeroIff`):** for a real readout, the `ε = 0` member of
the family is exactly the discrete causal quotient of `Dao.Core.Structure.CausalCompression`. -/
@[pillar P1 construction, analogous_to Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal]
theorem approxCausalQuotientZeroIff
    (C : CausalCompressionSystem S Q Idx Val Mech ℝ) {Q' : Type*} (q : S → Q') :
    ApproxCausalQuotient C C.eval q 0 ↔ IsCausalQuotient C q := by
  constructor
  · intro h
    refine ⟨fun s t hq => ?_, h.passiveClosed, h.surgicalClosed⟩
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.readoutApprox s t hq))
  · intro h
    refine ⟨fun s t hq => ?_, h.passiveClosed, h.surgicalClosed⟩
    rw [h.evalClosed s t hq, sub_self, abs_zero]

/-- **Flagship limit (`approxCausalQuotientOfTendsto`):** if a readout family `pred t` is an
`ε t`-quotient for every `t`, `ε t → 0`, and `pred t → predLim` pointwise, then `predLim` is an
exact (`ε = 0`) quotient. This is the passage from continuous asymptotics to the discrete core. -/
@[pillar P1 construction, analogous_to Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal]
theorem approxCausalQuotientOfTendsto
    {C : CausalCompressionSystem S Q Idx Val Mech Out} {Q' : Type*} {q : S → Q'}
    (pred : ℕ → S → ℝ) (predLim : S → ℝ) (ε : ℕ → ℝ)
    (hApprox : ∀ t, ApproxCausalQuotient C (pred t) q (ε t))
    (hε : Tendsto ε atTop (𝓝 0))
    (hPred : ∀ s, Tendsto (fun t => pred t s) atTop (𝓝 (predLim s))) :
    ApproxCausalQuotient C predLim q 0 := by
  refine ⟨fun s t hq => ?_, (hApprox 0).passiveClosed, (hApprox 0).surgicalClosed⟩
  have hLim : Tendsto (fun n => |pred n s - pred n t|) atTop (𝓝 |predLim s - predLim t|) :=
    ((hPred s).sub (hPred t)).abs
  exact le_of_tendsto_of_tendsto' hLim hε fun n => (hApprox n).readoutApprox s t hq

end ApproxQuotient

section ApproxWrite

variable {S Idx Mech : Type*} {Val : Idx → Type*}

/-- **`ε`-approximate write isolation.** `CausalScope` is reflexive and every admissible write
`do(i ← m')` moves each non-downstream channel `j` (`¬ CausalScope i j`), read in `ℝ` through
`read j`, by at most `ε` relative to the passive step. -/
def ApproxWriteIsolated
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (read : (j : Idx) → Val j → ℝ) (ε : ℝ) : Prop :=
  (∀ i, CausalScope i i) ∧
  ∀ i m' j s, I i m' → ¬ CausalScope i j →
    |read j (M.channel j (doStep M sys i m' s)) - read j (M.channel j (passiveStep M sys s))| ≤ ε

/-- Exact discrete write isolation gives zero real cross-talk under any readout. -/
theorem approxWriteIsolatedZeroOfModular
    {M : ModularSystem S Idx Val Mech} {sys : Idx → Mech}
    {CausalScope : Idx → Idx → Prop} {I : Idx → Mech → Prop}
    (read : (j : Idx) → Val j → ℝ)
    (h : ModularWriteIsolated M sys CausalScope I) :
    ApproxWriteIsolated M sys CausalScope I read 0 := by
  refine ⟨h.1, fun i m' j s hi hNot => ?_⟩
  rw [h.2 i m' j s hi hNot, sub_self, abs_zero]

/-- **Flagship limit (`approxWriteIsolatedZeroIff`):** with injective channel readouts, zero
real cross-talk is exactly discrete `ModularWriteIsolated`. -/
@[pillar P1 construction, analogous_to Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff]
theorem approxWriteIsolatedZeroIff
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (read : (j : Idx) → Val j → ℝ) (hRead : ∀ j, Function.Injective (read j)) :
    ApproxWriteIsolated M sys CausalScope I read 0 ↔ ModularWriteIsolated M sys CausalScope I := by
  refine ⟨fun h => ⟨h.1, fun i m' j s hi hNot => hRead j ?_⟩, approxWriteIsolatedZeroOfModular read⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.2 i m' j s hi hNot))

/-- **Flagship limit, real channels (`approxWriteIsolatedZeroIffReal`):** for real-valued
channels read by the identity, `ApproxWriteIsolated … 0 ↔ ModularWriteIsolated …`. -/
@[pillar P1 construction, analogous_to Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff]
theorem approxWriteIsolatedZeroIffReal
    (M : ModularSystem S Idx (fun _ => ℝ) Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) :
    ApproxWriteIsolated M sys CausalScope I (fun _ v => v) 0 ↔
      ModularWriteIsolated M sys CausalScope I :=
  approxWriteIsolatedZeroIff M sys CausalScope I (fun _ v => v) fun _ _ _ h => h

end ApproxWrite

/-! ## 1. Weight Decay Drives a Readout to a Given Quotient -/

/-- Discrete quotient plant induced by a symmetry quotient `q : X → Q` with section `sec` and
factored readout `dec : Q → Out` (admissible interventions preserve `q`-fibers). -/
def quotientProjectionSystem {X Q Out : Type*}
    (q : X → Q) (sec : Q → X) (dec : Q → Out) :
    CausalCompressionSystem X Q Unit (fun _ => X) (X → X) Out where
  modular :=
    { channel := fun _ x => x
      mech := fun _ x => sec (q x)
      stepOf := fun sys x => sys () x
      override := fun _ _ m' _ => m'
      overrideEq := fun _ _ _ => rfl
      overrideNe := fun _ _ _ _ hne => absurd rfl hne }
  sys _ x := sec (q x)
  causalScope _ _ := True
  interventions _ m := ∀ x y, q x = q y → q (m x) = q (m y)
  eval x := dec (q x)
  quot := q
  codebookCost := 1
  evalStepCost _ := 2
  compressedStepCost _ := 1

private theorem vecDotSmulLeft {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  unfold vecDot
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem vecSqNormNonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecSqNorm u := by
  unfold vecSqNorm vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Cauchy–Schwarz for `vecDot` against a feature of squared norm `≤ B²`. -/
private theorem absVecDotLeOfSqNormLe {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (w v : Fin d → ℝ)
    (hv : vecSqNorm v ≤ B ^ 2) :
    |vecDot w v| ≤ Real.sqrt (vecSqNorm w) * B := by
  have hCS : (vecDot w v) ^ 2 ≤ vecSqNorm w * vecSqNorm v := eucDotSqLeMulEucSqNorm w v
  have hRB : 0 ≤ Real.sqrt (vecSqNorm w) * B := mul_nonneg (Real.sqrt_nonneg _) hB
  have hSq : (vecDot w v) ^ 2 ≤ (Real.sqrt (vecSqNorm w) * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (vecSqNormNonneg w)]
    exact hCS.trans (mul_le_mul_of_nonneg_left hv (vecSqNormNonneg w))
  exact (sq_le_sq.mp hSq).trans_eq (abs_of_nonneg hRB)

/-- **Bridge Theorem 1 (`weightDecayReadoutConvergesToGivenQuotient`, P1 construction):**
Weight decay `w_t = wdTraj η ℓ wSpur0 0 t` at `ℓ = 0` and at `ℓ = lam` (two runs, not stages), and
`pred ℓ t x = dec (q x) + vecDot w_t (phi x)` with `vecSqNorm (phi x) ≤ B²` over a **pre-given**
quotient `q`, section `sec` (`q (sec k) = k`), and injective `dec`.
*Scope note:* `C := quotientProjectionSystem q sec dec` constructs the `CausalCompressionSystem`
directly from the pre-given `(q, sec, dec)` (`passiveStep := sec ∘ q`, `interventions :=`
`q`-fiber-preserving maps, `eval := dec ∘ q`), rather than deriving `q` from `wdTraj`. Thus
`IsCausalQuotient C q` holds by construction of `C`, while item 2 proves
`ApproxCausalQuotient` convergence `ε_t = 2 √(vecSqNorm wSpur0) B (1 - η lam)^t → 0`.
1. **Run with `ℓ = 0` (frozen):** `pred 0 t = pred 0 0`; the nonzero gap `hGap` induces
   `FiberSplit q` and blocks `ApproxCausalQuotient` below `|vecDot wSpur0 (phi x₀) - vecDot wSpur0 (phi y₀)|`;
2. **Run with `ℓ = lam > 0`:** `pred lam t` is an `ApproxCausalQuotient` at
   `ε_t → 0`, `pred lam t x → dec (q x)`, and the independent `wSym0` block stays in its
   `ViabilityKernel`;
3. **The given limit (`ε = 0`):** `C.eval = dec ∘ q` satisfies `ApproxCausalQuotient C C.eval q 0`,
   `IsCausalQuotient C q`, `minimalCausalQuotientUniversal`, and `ModularSurgicalQuotient`. -/
@[pillar P1 construction, refines Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal]
theorem weightDecayReadoutConvergesToGivenQuotient {d : ℕ}
    {η lam qMin B : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hProd : η * lam < 1) (hB : 0 ≤ B)
    (wSpur0 wSym0 u_q : Fin d → ℝ)
    (hInit : qMin / lam ≤ vecDot u_q wSym0)
    (gSym : ℕ → Fin d → ℝ) (hg : ∀ t : ℕ, qMin ≤ vecDot u_q (gSym t))
    {X Q : Type*} (q : X → Q) (sec : Q → X) (hBack : ∀ k, q (sec k) = k)
    (dec : Q → ℝ) (hDecInj : Function.Injective dec)
    (phi : X → Fin d → ℝ) (hPhi : ∀ x, vecSqNorm (phi x) ≤ B ^ 2)
    {x₀ y₀ : X} (hq₀ : q x₀ = q y₀)
    (hGap : vecDot wSpur0 (phi x₀) ≠ vecDot wSpur0 (phi y₀)) :
    let C := quotientProjectionSystem q sec dec
    let pred : ℝ → ℕ → X → ℝ := fun ℓ t x =>
      dec (q x) + vecDot (wdTraj η ℓ wSpur0 (fun _ => 0) t) (phi x)
    let εSeq : ℕ → ℝ := fun t => 2 * Real.sqrt (vecSqNorm wSpur0) * B * (1 - η * lam) ^ t
    ((∀ t : ℕ, pred 0 t = pred 0 0) ∧
      FiberSplit q (fun x => vecDot wSpur0 (phi x) = vecDot wSpur0 (phi x₀)) ∧
      (∀ (t : ℕ) (ε : ℝ), ε < |vecDot wSpur0 (phi x₀) - vecDot wSpur0 (phi y₀)| →
        ¬ ApproxCausalQuotient C (pred 0 t) q ε)) ∧
    ((∀ t : ℕ, ApproxCausalQuotient C (pred lam t) q (εSeq t)) ∧
      Tendsto εSeq atTop (𝓝 0) ∧
      (∀ x, Tendsto (fun t => pred lam t x) atTop (𝓝 (dec (q x)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t, T ≤ t → ApproxCausalQuotient C (pred lam t) q ε) ∧
      Tendsto (fun t : ℕ => vecSqNorm (wdTraj η lam wSpur0 (fun _ => 0) t)) atTop (𝓝 0) ∧
      ViabilityKernel (Dao.Core.Kernel.Unfolding.detProcess (fun (s : ℕ × (Fin d → ℝ)) =>
        (s.1 + 1, wdStep η lam s.2 (gSym s.1))))
        (fun s => qMin / lam ≤ vecDot u_q s.2) (0, wSym0)) ∧
    (ApproxCausalQuotient C C.eval q 0 ∧
      IsCausalQuotient C q ∧
      (∀ x y, q x = q y ↔ CausalEquiv C x y) ∧
      (∀ {Q' : Type*} (q' : X → Q'), IsCausalQuotient C q' → ∀ x y, q' x = q' y → q x = q y) ∧
      ModularSurgicalQuotient q C.modular C.sys C.causalScope C.interventions) := by
  intro C pred εSeq
  -- shared dynamical facts of the plant
  have hPass : PassiveClosed q (passiveStep C.modular C.sys) :=
    (passiveClosedIffFiberFunctional q (passiveStep C.modular C.sys)).mpr fun x y hq => by
      change q (sec (q x)) = q (sec (q y))
      rw [hBack (q x), hBack (q y), hq]
  have hSurg : SurgicalFiberClosure q C.modular C.sys C.interventions := by
    intro _ m' hm' x y hq
    exact hm' x y hq
  have hIso : ModularWriteIsolated C.modular C.sys C.causalScope C.interventions :=
    ⟨fun _ => trivial, fun _ _ _ _ _ hNot => False.elim (hNot trivial)⟩
  -- closed form of the predictor along the trajectory
  have hPredEq : ∀ ℓ t x, pred ℓ t x = dec (q x) + (1 - η * ℓ) ^ t * vecDot wSpur0 (phi x) := by
    intro ℓ t x
    change dec (q x) + vecDot (wdTraj η ℓ wSpur0 (fun _ => 0) t) (phi x) = _
    rw [wdTrajZeroGradEq, vecDotSmulLeft]
  have hFiberDiff : ∀ ℓ t x y, q x = q y →
      pred ℓ t x - pred ℓ t y = (1 - η * ℓ) ^ t * (vecDot wSpur0 (phi x) - vecDot wSpur0 (phi y)) := by
    intro ℓ t x y hq
    rw [hPredEq, hPredEq, hq]
    ring
  -- the run with `ℓ = 0`
  have hFrozen : ∀ t : ℕ, pred 0 t = pred 0 0 := by
    intro t
    funext x
    rw [hPredEq, hPredEq, mul_zero, sub_zero, one_pow, one_pow]
  have hSplitMem : FiberSplit q (fun x => vecDot wSpur0 (phi x) = vecDot wSpur0 (phi x₀)) :=
    ⟨x₀, y₀, hq₀, rfl, fun h => hGap h.symm⟩
  have hGapNoApprox : ∀ (t : ℕ) (ε : ℝ),
      ε < |vecDot wSpur0 (phi x₀) - vecDot wSpur0 (phi y₀)| →
        ¬ ApproxCausalQuotient C (pred 0 t) q ε := by
    intro t ε hε hA
    have h := hA.readoutApprox x₀ y₀ hq₀
    rw [hFiberDiff 0 t x₀ y₀ hq₀, mul_zero, sub_zero, one_pow, one_mul] at h
    exact absurd h (not_le.mpr hε)
  -- the run with `ℓ = lam`
  have hr0 : 0 ≤ 1 - η * lam := sub_nonneg.mpr hProd.le
  have hr1 : 1 - η * lam < 1 := sub_lt_self 1 (mul_pos hη hlam)
  have hPow : Tendsto (fun t : ℕ => (1 - η * lam) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hBound : ∀ x, |vecDot wSpur0 (phi x)| ≤ Real.sqrt (vecSqNorm wSpur0) * B :=
    fun x => absVecDotLeOfSqNormLe hB wSpur0 (phi x) (hPhi x)
  have hApproxT : ∀ t : ℕ, ApproxCausalQuotient C (pred lam t) q (εSeq t) := by
    intro t
    refine ⟨fun x y hq => ?_, hPass, hSurg⟩
    rw [hFiberDiff lam t x y hq, abs_mul, abs_of_nonneg (pow_nonneg hr0 t)]
    have hDiff : |vecDot wSpur0 (phi x) - vecDot wSpur0 (phi y)| ≤
        2 * Real.sqrt (vecSqNorm wSpur0) * B := by
      calc |vecDot wSpur0 (phi x) - vecDot wSpur0 (phi y)|
          ≤ |vecDot wSpur0 (phi x)| + |vecDot wSpur0 (phi y)| := abs_sub _ _
        _ ≤ Real.sqrt (vecSqNorm wSpur0) * B + Real.sqrt (vecSqNorm wSpur0) * B :=
            add_le_add (hBound x) (hBound y)
        _ = 2 * Real.sqrt (vecSqNorm wSpur0) * B := by ring
    calc (1 - η * lam) ^ t * |vecDot wSpur0 (phi x) - vecDot wSpur0 (phi y)|
        ≤ (1 - η * lam) ^ t * (2 * Real.sqrt (vecSqNorm wSpur0) * B) :=
          mul_le_mul_of_nonneg_left hDiff (pow_nonneg hr0 t)
      _ = εSeq t := by
          change _ = 2 * Real.sqrt (vecSqNorm wSpur0) * B * (1 - η * lam) ^ t
          ring
  have hεLim : Tendsto εSeq atTop (𝓝 0) := by
    have h := hPow.const_mul (2 * Real.sqrt (vecSqNorm wSpur0) * B)
    rw [mul_zero] at h
    exact h
  have hPredLim : ∀ x, Tendsto (fun t => pred lam t x) atTop (𝓝 (dec (q x))) := by
    intro x
    have h := (hPow.mul_const (vecDot wSpur0 (phi x))).const_add (dec (q x))
    rw [zero_mul, add_zero] at h
    exact h.congr fun t => (hPredEq lam t x).symm
  have hEventually : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t, T ≤ t →
      ApproxCausalQuotient C (pred lam t) q ε := by
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hεLim.eventually (gt_mem_nhds hε))
    exact ⟨T, fun t ht => (hApproxT t).mono (hT t ht).le⟩
  have h3 := weightDecayThreeFactsGivenQuotient hη hlam hProd wSpur0 wSpur0 wSym0 u_q
    hInit gSym hg q _ hSplitMem (fun _ => True)
  -- the given quotient at `ε = 0`
  have hExact : ApproxCausalQuotient C C.eval q 0 :=
    approxCausalQuotientOfTendsto (fun t => pred lam t) C.eval εSeq hApproxT hεLim hPredLim
  have hIsQuot : IsCausalQuotient C q := (approxCausalQuotientZeroIff C q).mp hExact
  have hRealizes : ∀ x y, q x = q y ↔ CausalEquiv C x y := by
    intro x y
    constructor
    · intro hq
      exact causalQuotientRefinesCausalEquiv C q hIsQuot hq
    · intro hEq
      have hEv : C.eval x = C.eval y := ((causalEquivFixed C).mp hEq).1
      exact hDecInj hEv
  have hMin := minimalCausalQuotientUniversal C hIso q hRealizes
  exact ⟨⟨hFrozen, hSplitMem, hGapNoApprox⟩,
    ⟨hApproxT, hεLim, hPredLim, hEventually, h3.2.2.1.2.1, h3.2.2.1.2.2.2⟩,
    ⟨hExact, hIsQuot, hRealizes, hMin.1, hMin.2.2.1 sec hBack⟩⟩

/-! ## 2. Leap-1 Staircase Correlations, and Two-Level Codebook Costs with the Same `K` -/

/-- **Bridge Theorem 2 (`staircaseDepthAndCodebookCosts`, P4 construction):**
The staircase depth `K` is the shared parameter. A nested chain `S₀ ⊂ S₁ ⊂ ⋯ ⊂ S_K` of `n ≥ 3`
bits, one new bit per stage, is read as a 2-level workload whose `L1` motif (one leap-1 stage, `b`
primitives) is reused `r = K` times inside the `L2` motif, invoked `m` times. The costs are
given numbers. The parity facts and the cost facts share only `K`:
1. **Depth bookkeeping**: `|S_j| = |S₀| + j`, hence `K ≤ n`;
2. **Flat wall at the staircase top**: every predictor of degree `< |S₀| + K` has zero correlation
   with, and MSE `≥ 1` against, the top parity `walshParity S_K` (`kXorZeroLinearGradientWall`);
3. **Leap-1 signal**: each stage `j` has positive conditional signal `coeff j`
   (`bimodalSeparatrixAndLeapKStaircase`);
4. **Exact depth threshold**: inner reuse pays (`cDef1 + b + K * cRef1 < K * b`) iff
   `cRef1 < b ∧ (cDef1 + b) / (b - cRef1) + 1 ≤ K` (`coalescenceLeverageThresholdIff`);
5. **Cost separation at `r = K`**: under the depth threshold and the outer threshold
   `(cDef2 + K cRef1) / (K cRef1 - cRef2) + 1 ≤ m`, the nested `L0 -> L1 -> L2` cost is below three
   fixed flat costs (`hierarchicalCompressionBeatsFlat` with `r = K`), not every flat codebook. -/
@[pillar P4 construction, refines Dao.Core.Structure.CausalCompression.hierarchicalCompressionBeatsFlat]
theorem staircaseDepthAndCodebookCosts
    {N aWell sSaddle : ℕ} (V : ℕ → ℝ) (hN : 0 < N) (haLe : aWell ≤ sSaddle) (hsLt : sSaddle < N)
    (hMin : ∀ j : ℕ, j < N → V aWell ≤ V j)
    (hMax : ∀ k : ℕ, k < N → edgeBarrier V k ≤ edgeBarrier V sSaddle)
    {η lam c : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hProd : η * lam < 1) (hc : 0 < c)
    {n K : ℕ} (hn : 3 ≤ n) (S : Fin (K + 1) → Finset (Fin n)) (idx : Fin K → Fin n)
    (hStep : ∀ j : Fin K, idx j ∉ S j.castSucc ∧ S j.succ = insert (idx j) (S j.castSucc))
    (hInj : Function.Injective (fun j : Fin K => S j.succ))
    (coeff : Fin K → ℝ) (hCoeff : ∀ j : Fin K, 0 < coeff j)
    (b m cDef1 cRef1 cDef2 cRef2 : ℕ)
    (hRef1 : cRef1 < b) (hDepth : (cDef1 + b) / (b - cRef1) + 1 ≤ K)
    (hRef2 : cRef2 < K * cRef1) (hUses : (cDef2 + K * cRef1) / (K * cRef1 - cRef2) + 1 ≤ m) :
    ((∀ j : Fin (K + 1), (S j).card = (S 0).card + (j : ℕ)) ∧ K ≤ n) ∧
    (∀ α : Finset (Fin n) → ℝ,
      let lowDeg := Finset.univ.filter (fun T : Finset (Fin n) => T.card < (S 0).card + K)
      let pred : (Fin n → Bool) → ℝ := fun x => ∑ T ∈ lowDeg, α T * walshParity T x
      boolMean (fun x => pred x * walshParity (S (Fin.last K)) x) = 0 ∧
      1 ≤ boolMean (fun x => (pred x - walshParity (S (Fin.last K)) x) ^ 2)) ∧
    (let fStair : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin K, coeff j * walshParity (S j.succ) x
     ∀ j : Fin K,
       boolMean (fun x => fStair x * (walshParity (S j.castSucc) x * bitSign (x (idx j)))) = coeff j ∧
       0 < coeff j) ∧
    ((cDef1 + b + K * cRef1 < K * b) ↔ (cRef1 < b ∧ (cDef1 + b) / (b - cRef1) + 1 ≤ K)) ∧
    (∀ strat : FlatCodebookKind,
      hierarchicalTwoLevelCost b K m cDef1 cRef1 cDef2 cRef2 <
        flatCodebookCost b K m cDef1 cRef1 cDef2 cRef2 strat) := by
  -- depth bookkeeping
  have hCard : ∀ j : Fin (K + 1), (S j).card = (S 0).card + (j : ℕ) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [(hStep i).2, Finset.card_insert_of_notMem (hStep i).1, ih]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
  have hTop : (S (Fin.last K)).card = (S 0).card + K := by
    rw [hCard (Fin.last K), Fin.val_last]
  have hKn : K ≤ n := by
    have h := Finset.card_le_univ (S (Fin.last K))
    rw [Fintype.card_fin, hTop] at h
    omega
  -- exact depth threshold via the coalescence leverage law
  have hInnerIff : (cDef1 + b + K * cRef1 < K * b) ↔
      (cRef1 < b ∧ (cDef1 + b) / (b - cRef1) + 1 ≤ K) := by
    have h := (coalescenceLeverageThresholdIff K b (cDef1 + b) cRef1 0).1
    simp only [EarnsCoalescence, coalescedTotalCost, inlineTotalCost, Nat.add_zero] at h
    exact h
  have hOuterIff : (cDef2 + K * cRef1 + m * cRef2 < m * (K * cRef1)) ↔
      (cRef2 < K * cRef1 ∧ (cDef2 + K * cRef1) / (K * cRef1 - cRef2) + 1 ≤ m) := by
    have h := (coalescenceLeverageThresholdIff m (K * cRef1) (cDef2 + K * cRef1) cRef2 0).1
    simp only [EarnsCoalescence, coalescedTotalCost, inlineTotalCost, Nat.add_zero] at h
    exact h
  have hInner : cDef1 + b + K * cRef1 < K * b := hInnerIff.mpr ⟨hRef1, hDepth⟩
  have hOuter : cDef2 + K * cRef1 + m * cRef2 < m * (K * cRef1) := hOuterIff.mpr ⟨hRef2, hUses⟩
  have hWall := kXorZeroLinearGradientWall hn
  have hLeap := bimodalSeparatrixAndLeapKStaircase V hN haLe hsLt hMin hMax
    hη hlam hProd hc S idx hStep hInj coeff hCoeff
  have hHier := hierarchicalCompressionBeatsFlat b K m cDef1 cRef1 cDef2 cRef2 hInner hOuter
  refine ⟨⟨hCard, hKn⟩, fun α => ?_, hLeap.2.2, hInnerIff, hHier.1⟩
  have hk := hWall.2.1 ((S 0).card + K) (S (Fin.last K)) hTop α
  exact ⟨hk.1, hk.2.2⟩

/-- Unit-cost instance of Bridge Theorem 2: with one-unit definition/reference costs and a
two-primitive leap-1 motif (`b = 2`: previous parity × new bit sign), inner reuse pays exactly when
`K ≥ 4`. If also `m ≥ 2`, nested compression costs less than each of the three flat strategies in
`FlatCodebookKind`. -/
theorem staircaseUnitCostDepthThreshold (K m : ℕ) :
    ((1 + 2 + K * 1 < K * 2) ↔ 4 ≤ K) ∧
    (4 ≤ K → 2 ≤ m → ∀ strat : FlatCodebookKind,
      hierarchicalTwoLevelCost 2 K m 1 1 1 1 < flatCodebookCost 2 K m 1 1 1 1 strat) := by
  refine ⟨by omega, fun hK hm => ?_⟩
  have hOuter : 1 + K * 1 + m * 1 < m * (K * 1) := by
    simp only [Nat.mul_one]
    nlinarith
  exact (hierarchicalCompressionBeatsFlat 2 K m 1 1 1 1 (by omega) hOuter).1

/-! ## 3. Superposition Overload vs Discrete `Wen-Core` Write Isolation -/

/-- Superposition write/read system on the residual stream `ℝ^d`: feature `m` writes amplitude
`sys m` along `u m` (the stream is `superpose u sys`), and channel `j` reads `⟪u j, x⟫`. -/
noncomputable def superpositionChannelSystem {M d : ℕ} (u : Fin M → Fin d → ℝ) :
    ModularSystem (Fin d → ℝ) (Fin M) (fun _ => ℝ) ℝ where
  channel j x := eucDot (u j) x
  mech _ := 0
  stepOf sys _ := superpose u sys
  override sys i m' := Function.update sys i m'
  overrideEq sys i m' := Function.update_self i m' sys
  overrideNe sys _ m' _ hne := Function.update_of_ne hne m' sys

/-- Cross-talk of the superposition system: a write `m'` on feature `i` moves channel `j ≠ i` by
exactly `m' * ⟪u j, u i⟫` relative to the silent passive stream. -/
theorem superpositionCrossTalk {M d : ℕ} (u : Fin M → Fin d → ℝ)
    (i j : Fin M) (hji : j ≠ i) (m' : ℝ) (s : Fin d → ℝ) :
    (superpositionChannelSystem u).channel j
        (doStep (superpositionChannelSystem u) (fun _ => 0) i m' s) -
      (superpositionChannelSystem u).channel j
        (passiveStep (superpositionChannelSystem u) (fun _ => 0) s) =
      m' * eucDot (u j) (u i) := by
  change eucDot (u j) (superpose u (Function.update (fun _ => (0 : ℝ)) i m')) -
    eucDot (u j) (superpose u (fun _ => (0 : ℝ))) = _
  rw [eucDotSuperpose, eucDotSuperpose]
  have hSum : ∑ k ∈ Finset.univ.erase j,
      Function.update (fun _ => (0 : ℝ)) i m' k * eucDot (u j) (u k) = m' * eucDot (u j) (u i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)]
    · rw [Function.update_self]
    · intro k _ hki
      rw [Function.update_of_ne hki, zero_mul]
  rw [hSum, Function.update_of_ne hji]
  simp

/-- Exact tolerance characterization: under unit-bounded writes and the diagonal scope, the
superposition system is `ε`-write-isolated iff every cross-talk `|⟪u j, u i⟫|` (`i ≠ j`) is `≤ ε`. -/
theorem superpositionApproxWriteIsolatedIff {M d : ℕ} (u : Fin M → Fin d → ℝ) (ε : ℝ) :
    ApproxWriteIsolated (superpositionChannelSystem u) (fun _ => 0) (fun i j => i = j)
        (fun _ m' => |m'| ≤ 1) (fun _ v => v) ε ↔
      ∀ i j : Fin M, i ≠ j → |eucDot (u j) (u i)| ≤ ε := by
  constructor
  · intro h i j hij
    have hj := h.2 i 1 j 0 (by norm_num) hij
    rw [superpositionCrossTalk u i j (Ne.symm hij), one_mul] at hj
    exact hj
  · intro h
    refine ⟨fun _ => rfl, fun i m' j s hm hij => ?_⟩
    change |(superpositionChannelSystem u).channel j _ - (superpositionChannelSystem u).channel j _| ≤ ε
    rw [superpositionCrossTalk u i j (Ne.symm hij), abs_mul]
    calc |m'| * |eucDot (u j) (u i)| ≤ 1 * |eucDot (u j) (u i)| :=
          mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      _ = |eucDot (u j) (u i)| := one_mul _
      _ ≤ ε := h i j hij

/-- **Bridge Theorem 3 (`superpositionOverloadTradeoff`, P1 obstruction):**
`ApproxWriteIsolated` is the shared parameter between continuous superposition and discrete
`Wen-Core` write isolation. For `1 ≤ d < M` unit directions `u` in `ℝ^d`, with Welch floor
`ε_W = (M - d) / (d (M - 1)) > 0`:
1. **Exact cross-talk law**: the superposition system (`superpositionChannelSystem u`, unit-bounded
   writes, diagonal scope) is `ε`-write-isolated iff `|⟪u j, u i⟫| ≤ ε` for all `i ≠ j`;
2. **Welch refutation below the floor**: every admissible tolerance obeys `√ε_W ≤ ε` (amplitude)
   and `ε_W ≤ ε²` (squared leakage); so `ApproxWriteIsolated ε` fails for every `ε < √ε_W`;
3. **Coherence attains the bound**: any coherence `μ` of `u` is an admissible tolerance, so
   `√ε_W ≤ μ` (the Welch coherence bound read through write isolation);
4. Low-rank heads split kernel fibers; entangled vs anchored surgery (unchanged links);
5. **Discrete side**: every `ModularWriteIsolated` system is `ApproxWriteIsolated 0` under any
   readout (exact zero interference), while a slot capacity `C < M` forces pigeonhole collisions
   and crossed contexts admit no Pareto-dominant codebook (`crossedContextNoSingleOptimalCodebook`). -/
@[pillar P1 obstruction, analogous_to Dao.Core.Structure.CausalCompression.noUltimateStaticCodebook]
theorem superpositionOverloadTradeoff {M d dModel dHead : ℕ}
    (hd : 1 ≤ d) (hdM : d < M) (hHead : dHead < dModel)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, eucSqNorm (u i) = 1)
    (W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)) :
    let εW : ℝ := ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))
    let isoAt : ℝ → Prop := fun ε =>
      ApproxWriteIsolated (superpositionChannelSystem u) (fun _ => 0) (fun i j => i = j)
        (fun _ m' => |m'| ≤ 1) (fun _ v => v) ε
    (0 < εW ∧
      (∀ ε : ℝ, isoAt ε ↔ ∀ i j : Fin M, i ≠ j → |eucDot (u j) (u i)| ≤ ε) ∧
      (∀ ε : ℝ, isoAt ε → Real.sqrt εW ≤ ε ∧ εW ≤ ε ^ 2) ∧
      (∀ ε : ℝ, ε < Real.sqrt εW → ¬ isoAt ε) ∧
      (∀ μ : ℝ, IsCoherentDictionary u μ → isoAt μ ∧ Real.sqrt εW ≤ μ)) ∧
    (∃ v : Fin dModel → ℝ, v ≠ 0 ∧ W v = 0 ∧ FiberSplit (fun x => W x) (fun x => x = v)) ∧
    (FiberSplit sharedProj wantComply ∧ Closed (fun a b => anchoredProj a = anchoredProj b) wantComply) ∧
    (∀ {S Q Idx Out : Type*} {Val : Idx → Type*} {Mech : Type*}
      (C : CausalCompressionSystem S Q Idx Val Mech Out) (read : (j : Idx) → Val j → ℝ),
      ModularWriteIsolated C.modular C.sys C.causalScope C.interventions →
      ApproxWriteIsolated C.modular C.sys C.causalScope C.interventions read 0) ∧
    (∀ (Ccap Mitems : ℕ), Ccap < Mitems → ∀ code : ℕ → ℕ, (∀ i, i < Mitems → code i < Ccap) →
      ∃ i j : ℕ, i < j ∧ j < Mitems ∧ code i = code j) ∧
    (¬ ParetoBetter crossedCost true false ∧ ¬ ParetoBetter crossedCost false true) := by
  intro εW isoAt
  have hWelch := residualWelchFrameInterference hd hdM u hu
  have hNull := lowRankHeadNullspaceFiberSplit hHead W
  have hSurg := entangledSubstrateSurgeryDilemma
  have hCross := crossedContextNoSingleOptimalCodebook
  have hIff : ∀ ε : ℝ, isoAt ε ↔ ∀ i j : Fin M, i ≠ j → |eucDot (u j) (u i)| ≤ ε :=
    superpositionApproxWriteIsolatedIff u
  have hFloor : ∀ ε : ℝ, isoAt ε → Real.sqrt εW ≤ ε ∧ εW ≤ ε ^ 2 := by
    intro ε hε
    rcases hWelch.2.2.1 with ⟨i, j, hij, hSq, _⟩
    -- the Welch pair, read as a write on `j` observed on channel `i`
    have hAbs : |eucDot (u i) (u j)| ≤ ε := (hIff ε).mp hε j i (Ne.symm hij)
    have hSqAbs : εW ≤ |eucDot (u i) (u j)| ^ 2 := by rw [sq_abs]; exact hSq
    refine ⟨?_, ?_⟩
    · calc Real.sqrt εW ≤ Real.sqrt (|eucDot (u i) (u j)| ^ 2) := Real.sqrt_le_sqrt hSqAbs
        _ = |eucDot (u i) (u j)| := Real.sqrt_sq (abs_nonneg _)
        _ ≤ ε := hAbs
    · exact hSqAbs.trans (pow_le_pow_left₀ (abs_nonneg _) hAbs 2)
  have hBelow : ∀ ε : ℝ, ε < Real.sqrt εW → ¬ isoAt ε :=
    fun ε hlt hε => absurd (hFloor ε hε).1 (not_le.mpr hlt)
  have hCoh : ∀ μ : ℝ, IsCoherentDictionary u μ → isoAt μ ∧ Real.sqrt εW ≤ μ := by
    intro μ hμ
    have hIso : isoAt μ := (hIff μ).mpr fun i j hij => hμ.2 j i (Ne.symm hij)
    exact ⟨hIso, (hFloor μ hIso).1⟩
  refine ⟨⟨hWelch.2.1, hIff, hFloor, hBelow, hCoh⟩, ?_, ⟨hSurg.2.1.1, hSurg.2.2.1⟩, ?_,
    pigeonholeForcesLossyCompression, ⟨hCross.2.1, hCross.2.2.1⟩⟩
  · rcases hNull with ⟨v, hvNe, hWv, _, _, hSplit, _⟩
    exact ⟨v, hvNe, hWv, hSplit⟩
  · intro _ _ _ _ _ _ C read hIso
    exact approxWriteIsolatedZeroOfModular read hIso

/-- Compatibility alias for `weightDecayReadoutConvergesToGivenQuotient`
(former name `grokkingPhaseTransitionInstantiatesCausalQuotient`). -/
abbrev grokkingPhaseTransitionInstantiatesCausalQuotient := @weightDecayReadoutConvergesToGivenQuotient

/-! ## 4. Real-Valued Readout Tolerance Bisimulation (Merged `CausalReadout`) -/

section CausalReadoutBridge
open Filter
open scoped Topology

variable {S Q Idx Mech Out Code : Type*} {Val : Idx → Type*}

/-- 在相同的被动步和容许干预下，读数始终相差至多 ε 的最大关系。 -/
def readoutBisim (C : CausalCompressionSystem S Q Idx Val Mech Out) (pred : S → ℝ) (ε : ℝ)
    (s t : S) : Prop :=
  Gfp (fun R p => |pred p.1 - pred p.2| ≤ ε ∧
    R (passiveStep C.modular C.sys p.1, passiveStep C.modular C.sys p.2) ∧
    ∀ i m, C.interventions i m →
      R (doStep C.modular C.sys i m p.1, doStep C.modular C.sys i m p.2)) (s, t)

/-- 同纤维的两态沿共同的被动步和容许干预始终相差至多 ε。
以商码 q 为读出，Core 的精确商定理保证每一步仍同码；同码时的读数界
把这个精确双模拟送入原动力学的 ε 双模拟。 -/
theorem fiberReadoutBisim {C : CausalCompressionSystem S Q Idx Val Mech Out}
    {pred : S → ℝ} {q : S → Code} {ε : ℝ} (h : ApproxCausalQuotient C pred q ε)
    {s t : S} (hst : q s = q t) : readoutBisim C pred ε s t := by
  let codeSystem : CausalCompressionSystem S Q Idx Val Mech Code := { C with eval := q }
  have quotient : IsCausalQuotient codeSystem q :=
    ⟨fun _ _ eqCode => eqCode, h.passiveClosed, h.surgicalClosed⟩
  have sameCodes := causalQuotientRefinesCausalEquiv codeSystem q quotient hst
  apply gfpMono (F := causalBisimStep codeSystem) _ (s, t) sameCodes
  intro R p step
  exact ⟨h.readoutApprox _ _ step.1, step.2⟩

/-- 零容差时，两种双模拟的单步条件等价，故最大关系逐点相同。 -/
theorem readoutBisimZeroIff (C : CausalCompressionSystem S Q Idx Val Mech ℝ) (s t : S) :
    readoutBisim C C.eval 0 s t ↔ CausalEquiv C s t := by
  constructor
  · apply gfpMono _ (s, t)
    intro R p h
    exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h.1), h.2⟩
  · apply gfpMono _ (s, t)
    intro R p h
    exact ⟨by simp [h.1], h.2⟩

/-- 在系统自身的读出上取零容差，同纤维两态因果等价。 -/
theorem fiberCausalEquivOfZero {C : CausalCompressionSystem S Q Idx Val Mech ℝ}
    {q : S → Code} (h : ApproxCausalQuotient C C.eval q 0) {s t : S} (hst : q s = q t) :
    CausalEquiv C s t :=
  (readoutBisimZeroIff C s t).mp (fiberReadoutBisim h hst)

/-- 读出逐点收敛、容差收敛到 ε 时，同一纤维在极限中仍满足 ε 双模拟。 -/
theorem fiberReadoutBisimOfTendsto {C : CausalCompressionSystem S Q Idx Val Mech Out}
    {q : S → Code} (pred : ℕ → S → ℝ) (predLim : S → ℝ) (err : ℕ → ℝ) {ε : ℝ}
    (hApprox : ∀ n, ApproxCausalQuotient C (pred n) q (err n))
    (hErr : Tendsto err atTop (𝓝 ε))
    (hPred : ∀ s, Tendsto (fun n => pred n s) atTop (𝓝 (predLim s)))
    {s t : S} (hst : q s = q t) : readoutBisim C predLim ε s t := by
  apply fiberReadoutBisim (q := q) _ hst
  refine ⟨fun a b hab => ?_, (hApprox 0).passiveClosed, (hApprox 0).surgicalClosed⟩
  exact le_of_tendsto_of_tendsto' ((hPred a).sub (hPred b)).abs hErr
    (fun n => (hApprox n).readoutApprox a b hab)

/-- 容差趋零且极限读出等于 C.eval 时，得到原系统 C 的同纤维因果等价。 -/
theorem fiberCausalEquivOfTendsto {C : CausalCompressionSystem S Q Idx Val Mech ℝ}
    {q : S → Code} (pred : ℕ → S → ℝ) (predLim : S → ℝ) (err : ℕ → ℝ)
    (hApprox : ∀ n, ApproxCausalQuotient C (pred n) q (err n))
    (hErr : Tendsto err atTop (𝓝 0))
    (hPred : ∀ s, Tendsto (fun n => pred n s) atTop (𝓝 (predLim s)))
    (hEval : predLim = C.eval) {s t : S} (hst : q s = q t) : CausalEquiv C s t := by
  exact fiberCausalEquivOfZero (hEval ▸ approxCausalQuotientOfTendsto pred predLim err
    hApprox hErr hPred) hst
end CausalReadoutBridge

/-! ## 5. Readout Margin & Surgical Quotient Resolution (Merged `SurgicalReadout`) -/

section SurgicalReadoutBridge
variable {S Q Idx Mech : Type*} {Val Label : Idx → Type*}

/-- 记录每个通道的标签，沿用原系统的机制、被动步和手术步。 -/
def recordChannels (M : ModularSystem S Idx Val Mech) (label : (j : Idx) → Val j → Label j) :
    ModularSystem S Idx Label Mech where
  channel j s := label j (M.channel j s)
  mech := M.mech
  stepOf := M.stepOf
  override := M.override
  overrideEq := M.overrideEq
  overrideNe := M.overrideNe

/-- 在受保护的被动读数周围，若改变标签所需的读数变化超过 ε，
则 ε 写误差保证该标签精确隔离。只需在实际的被动通道值处有这个余量。 -/
theorem writeIsolationOfReadoutMargin (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (read : (j : Idx) → Val j → ℝ)
    (label : (j : Idx) → Val j → Label j) {ε : ℝ}
    (hWrite : ApproxWriteIsolated M sys scope I read ε)
    (hMargin : ∀ i m j s, I i m → ¬ scope i j → ∀ v,
      label j v ≠ label j (M.channel j (passiveStep M sys s)) →
      ε < |read j v - read j (M.channel j (passiveStep M sys s))|) :
    ModularWriteIsolated (recordChannels M label) sys scope I := by
  refine ⟨hWrite.1, fun i m j s hi hj => ?_⟩
  by_contra hDiff
  exact (not_lt_of_ge (hWrite.2 i m j s hi hj)) (hMargin i m j s hi hj _ hDiff)

/-- 截面与手术纤维闭合给出一个宏观干预。它在可由商读取的受保护通道上
保留 ε 界，同时系统对有余量的标签精确隔离。取常标签即可只用误差界；
取零容差与单射读出，则恒等标签恢复原通道的手术商。 -/
theorem surgicalQuotientOfReadoutMargin (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (read : (j : Idx) → Val j → ℝ)
    (label : (j : Idx) → Val j → Label j) {ε : ℝ}
    (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k)
    (hClosed : SurgicalFiberClosure q M sys I)
    (hWrite : ApproxWriteIsolated M sys scope I read ε)
    (hMargin : ∀ i m j s, I i m → ¬ scope i j → ∀ v,
      label j v ≠ label j (M.channel j (passiveStep M sys s)) →
      ε < |read j v - read j (M.channel j (passiveStep M sys s))|) :
    ∃ reducedDo : Q → Idx → Mech → Q,
      (∀ i m, I i m → ∀ s, q (doStep M sys i m s) = reducedDo (q s) i m) ∧
      ModularWriteIsolated (recordChannels M label) sys scope I ∧
      ∀ j (measure : Q → ℝ), (∀ s, measure (q s) = read j (M.channel j s)) →
        ∀ i m s, I i m → ¬ scope i j →
          |measure (reducedDo (q s) i m) - measure (q (passiveStep M sys s))| ≤ ε := by
  obtain ⟨⟨reducedDo, commutes⟩, isolated⟩ :=
    (surgicalQuotientExistsIff q sectionMap hBack (recordChannels M label) sys scope I).mpr
      ⟨hClosed, writeIsolationOfReadoutMargin M sys scope I read label hWrite hMargin⟩
  refine ⟨reducedDo, commutes, isolated, fun j measure hMeasure i m s hi hj => ?_⟩
  rw [← commutes i m hi s, hMeasure, hMeasure]
  exact hWrite.2 i m j s hi hj

/-- 零误差下，单射读出可以恢复原通道值，前述宏观干预遂给出原系统的手术商。 -/
theorem surgicalQuotientOfZeroWrite (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (read : (j : Idx) → Val j → ℝ)
    (hRead : ∀ j, Function.Injective (read j))
    (q : S → Q) (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k)
    (hClosed : SurgicalFiberClosure q M sys I) (hWrite : ApproxWriteIsolated M sys scope I read 0) :
    ModularSurgicalQuotient q M sys scope I := by
  obtain ⟨reducedDo, commutes, isolated, _⟩ := surgicalQuotientOfReadoutMargin M sys scope I read
    (fun _ v => v) q sectionMap hBack hClosed hWrite
    (fun _ _ j _ _ _ _ hNe => abs_pos.mpr (sub_ne_zero.mpr (fun he => hNe (hRead j he))))
  exact ⟨⟨reducedDo, commutes⟩, isolated⟩
end SurgicalReadoutBridge


end Dao.Learning.Neural.CompressionBridge
