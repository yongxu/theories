import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.Recovery
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Dynamics.ContractionAndTracking
import Mathlib.Tactic

/-!
# Rotation-Invariant Nonlinear Spectral Discovery and Finite-Sample Ladder Walls

Can a learner discover an unknown nonlinear interaction direction without any preset direction or
concept menu, and where do the finite-sample, operator-order, and non-stationary walls still hold?

Distilled and refactored from three archived modules in `archive/v1-final`:
- `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/ContinuousConceptEmergence/NonlinearSpectralBridge.lean`
- `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/FiniteSampleSpectralGap.lean`
- `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/ExponentialDegreeAndDriftWall.lean`

**Main theorem.** `secondOrderSteinRotateLaw`: under any orthogonal transformation `Q` in `O(d)`,
the menu-free 2nd-order Stein estimator `secondOrderStein` transforms equivariantly by conjugation
`Q * secondOrderStein L h * Qᵀ`, eliminating any dependence on a preset coordinate basis or
direction menu.

**Main theorem.** `secondOrderSteinBilinearOfIsotropic4`: on any 4th-order isotropic symmetric law
(proven inhabited in finite support by the 9-point 2D Gaussian cubature `gaussianCubature2Law`),
`secondOrderStein` recovers the rank-2 Stein operator `steinRank2Op γ w₊ w₋` for every orthogonal
pair `(u₁, u₂)` at arbitrary orientation, with exact eigenvalues `{+γ, -γ, 0}` and Frobenius energy
`2 * γ ^ 2`.

**Main theorem.** `steinRank2OpOrthogonalInvariant`: conjugating `steinRank2Op` by any orthogonal
matrix `Q` preserves orthonormality of eigenvectors, exact eigenvalues `{+γ, -γ}`, the orthogonal
`0`-eigenspace, spectral gap `γ`, and Frobenius energy `2 * γ ^ 2`.

**Main theorem.** `finiteSampleChebyshevNCrit`: when the sample count clears
`nCritFrob sigmaSq gap delta = (4 * sigmaSq) / (delta * gap ^ 2)`, empirical Frobenius perturbation
breaches `gap / 2` with probability at most `delta`, preserving top-subspace alignment; below
`nCritFrob`, `subthresholdSampleNoiseInvertsTopEigendirection` exhibits an explicit 2D countermodel
that inverts the leading eigendirection.

**Main theorem.** `degreeDHypercubeLeCamSampleFloor`: for every degree `d ≥ 1`, any degree-`< d`
Walsh predictor incurs unnormalized `L²` error at least `2 ^ d`, any sample of fewer than
`2 ^ (d - 1)` hypercube points admits a balanced parity sign flip, and any `N`-sample two-point
classifier achieving error sum `≤ ε` requires `Ω(2 ^ (d - 1))` samples via Pinsker and Le Cam.

**Main theorem.** `driftVelocityCadenceOutrunsGapMargin`: whenever target drift velocity times
probe cadence exceeds `gapMargin`, stale anchors escape and a cocoercive moving-target process
breaks `Dao.Core.Kernel.Fixpoint.ViabilityKernel` in one round; conversely,
`feasibleTrackingCorridorHalfMargin` certifies eternal invariance when `v * k ≤ gapMargin / 2` and
samples clear `nCritTrack`.

## Honest Scope and Limitations

Orthogonal-rotation-invariant 2nd-order Stein discovery eliminates any preset direction or concept
menu, but it is not a universal oracle:
1. **Operator-order ladder:** every odd interaction (including 3-way cubic interactions) is
   identically invisible to both 1st-order linear projections and the 2nd-order Stein tensor
   (`cubicSecondOrderSteinBlind`, `rademacher3SeparationAndDegree3Wall`); general degree-`d`
   parity requires degree-`d` observables (`degreeDHypercubeLeCamSampleFloor`). Discrete 8-point
   3D Rademacher (`rademacher3Law`) has 4th moment `1 ≠ 3`, so exact bilinear recovery on it holds
   for coordinate-aligned pairs and their rotated images under `rotateLaw Q rademacher3Law`, whereas
   arbitrary unrotated orientations require 4th-order isotropy (`IsIsotropic4Law`).
2. **Sample-size floors:** finite-sample spectral recovery requires `N ≥ nCritFrob` under
   uncorrelated finite-support noise (Chebyshev, not sub-Gaussian matrix Bernstein on unbounded
   continuous laws), and degree-`d` hypercube parity separation requires `Ω(2 ^ (d - 1))` samples.
3. **Drift-cadence and reserve squeeze:** fast target drift outruns finite probe cadence, and under
   `(inflow - maintDraw) * gapMargin < v * probeDraw` no cadence survives both reserve depletion
   and drift outrun (`probeDrawVsDriftSqueezeBoundary`).
4. **Dual non-entailment boundaries:** finite-order or finite-prefix observations cannot certify
   absence of higher-order or late-drifting threats (`order2SpectralPrefixSplit`,
   `undersampledHypercubePrefixSplit`, `movingTargetFinitePrefixBlindness`), and descriptive
   spectral discovery never entails normative stances (`spectralDiscoveryDoesNotEntailNorm`).
-/

namespace Dao.Learning.Neural.NonlinearSpectralDiscovery

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking

/-! ## 1. Matrix Primitives, Orthogonal Group, Sign-Symmetric Laws & Linear Blindness -/

/-- Row `i` of a real `d × d` matrix `M : Fin d → Fin d → ℝ`. -/
def matRow {d : ℕ} (M : Fin d → Fin d → ℝ) (i : Fin d) : Fin d → ℝ :=
  fun j => M i j

/-- Matrix-vector product `(M x)_i = ⟨row_i(M), x⟩` on `Fin d → ℝ`. -/
def matVec {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => eucDot (matRow M i) x

/-- Entrywise matrix sum `A + B`. -/
def matAdd {d : ℕ} (A B : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => A i j + B i j

/-- Matrix transpose `Qᵀ`. -/
def matTranspose {d : ℕ} (Q : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => Q j i

/-- Matrix product `A * B`. -/
def matMul {d : ℕ} (A B : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => ∑ k : Fin d, A i k * B k j

/-- Identity matrix `I_d`. -/
def matId (d : ℕ) : Fin d → Fin d → ℝ :=
  fun i j => if i = j then 1 else 0

/-- Squared Frobenius norm `∑ i, ‖row_i(M)‖₂²`. -/
def frobSqNorm {d : ℕ} (M : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, eucSqNorm (matRow M i)

/-- Frobenius norm `‖M‖_F = √(frobSqNorm M)`. -/
noncomputable def frobNorm {d : ℕ} (M : Fin d → Fin d → ℝ) : ℝ :=
  Real.sqrt (frobSqNorm M)

/-- Symmetry predicate for real `d × d` matrices. -/
def IsSymmetricMat {d : ℕ} (M : Fin d → Fin d → ℝ) : Prop :=
  ∀ i j : Fin d, M i j = M j i

/-- Real orthogonal group predicate `Q ∈ O(d)`: `Qᵀ Q = I_d` and `Q Qᵀ = I_d`. -/
def IsOrthogonal {d : ℕ} (Q : Fin d → Fin d → ℝ) : Prop :=
  matMul (matTranspose Q) Q = matId d ∧ matMul Q (matTranspose Q) = matId d

/-- Bilinear quadratic form `⟨x, M y⟩`. -/
def quadForm {d : ℕ} (M : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) : ℝ :=
  eucDot x (matVec M y)

/-- Rayleigh numerator `⟨x, M x⟩` (coincides with Rayleigh quotient at unit norm). -/
def rayleighForm {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  quadForm M x x

/-- Eigenvector relation `M u = lam • u`. -/
def IsEigenvec {d : ℕ} (M : Fin d → Fin d → ℝ) (u : Fin d → ℝ) (lam : ℝ) : Prop :=
  matVec M u = lam • u

theorem matVecAddVec {d : ℕ} (M : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    matVec M (x + y) = matVec M x + matVec M y := by
  funext i
  exact eucDotAddRight (matRow M i) x y

theorem matVecSmulVec {d : ℕ} (M : Fin d → Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    matVec M (c • x) = c • matVec M x := by
  funext i
  exact eucDotSmulRight c (matRow M i) x

theorem matVecNeg {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    matVec M (-x) = -matVec M x := by
  funext i
  exact eucDotNegRight (matRow M i) x

theorem matVecMatId {d : ℕ} (x : Fin d → ℝ) :
    matVec (matId d) x = x := by
  funext i
  simp [matVec, matRow, matId, eucDot]

theorem matVecMatMul {d : ℕ} (A B : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  simp only [matVec, matRow, matMul, eucDot]
  calc ∑ j : Fin d, (∑ k : Fin d, A i k * B k j) * x j
      = ∑ j : Fin d, ∑ k : Fin d, A i k * (B k j * x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin d, ∑ j : Fin d, A i k * (B k j * x j) := Finset.sum_comm
    _ = ∑ k : Fin d, A i k * ∑ j : Fin d, B k j * x j :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

theorem eucDotMatVecTranspose {d : ℕ} (Q : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    eucDot (matVec Q x) y = eucDot x (matVec (matTranspose Q) y) := by
  simp only [eucDot, matVec, matRow, matTranspose]
  calc ∑ i : Fin d, (∑ j : Fin d, Q i j * x j) * y i
      = ∑ i : Fin d, ∑ j : Fin d, x j * (Q i j * y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin d, ∑ i : Fin d, x j * (Q i j * y i) := Finset.sum_comm
    _ = ∑ j : Fin d, x j * ∑ i : Fin d, Q i j * y i :=
        Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

theorem isOrthogonalTransposeLeft {d : ℕ} {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (x : Fin d → ℝ) :
    matVec (matTranspose Q) (matVec Q x) = x := by
  rw [← matVecMatMul, hQ.1, matVecMatId]

theorem isOrthogonalTransposeRight {d : ℕ} {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (x : Fin d → ℝ) :
    matVec Q (matVec (matTranspose Q) x) = x := by
  rw [← matVecMatMul, hQ.2, matVecMatId]

theorem isOrthogonalPreservesEucDot {d : ℕ} {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (x y : Fin d → ℝ) :
    eucDot (matVec Q x) (matVec Q y) = eucDot x y := by
  rw [eucDotMatVecTranspose, isOrthogonalTransposeLeft hQ]

theorem isOrthogonalRowOrthonormal {d : ℕ} {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (i j : Fin d) :
    ∑ k : Fin d, Q i k * Q j k = if i = j then 1 else 0 := by
  have h := congrFun (congrFun hQ.2 i) j
  simpa [matMul, matTranspose, matId] using h

theorem frobSqNormNonneg {d : ℕ} (M : Fin d → Fin d → ℝ) : 0 ≤ frobSqNorm M :=
  Finset.sum_nonneg fun i _ => eucSqNormNonneg (matRow M i)

theorem frobNormNonneg {d : ℕ} (M : Fin d → Fin d → ℝ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

theorem frobNormSq {d : ℕ} (M : Fin d → Fin d → ℝ) : (frobNorm M) ^ 2 = frobSqNorm M :=
  Real.sq_sqrt (frobSqNormNonneg M)

theorem matVecEucNormLeFrobNormMul {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    eucNorm (matVec M x) ≤ frobNorm M * eucNorm x := by
  have hSq : eucSqNorm (matVec M x) ≤ frobSqNorm M * eucSqNorm x := by
    unfold eucSqNorm eucDot matVec frobSqNorm
    calc ∑ i : Fin d, eucDot (matRow M i) x * eucDot (matRow M i) x
        ≤ ∑ i : Fin d, eucSqNorm (matRow M i) * eucSqNorm x := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [sq] using eucDotSqLeMulEucSqNorm (matRow M i) x
      _ = (∑ i : Fin d, eucSqNorm (matRow M i)) * eucSqNorm x := (Finset.sum_mul _ _ _).symm
  have hProd : frobSqNorm M * eucSqNorm x = (frobNorm M * eucNorm x) ^ 2 := by
    rw [mul_pow, frobNormSq, eucNormSq]
  have hSqrt := Real.sqrt_le_sqrt (hProd ▸ hSq)
  rwa [Real.sqrt_sq (mul_nonneg (frobNormNonneg M) (eucNormNonneg x))] at hSqrt

theorem quadFormSymm {d : ℕ} {M : Fin d → Fin d → ℝ} (hSym : IsSymmetricMat M)
    (x y : Fin d → ℝ) :
    quadForm M x y = quadForm M y x := by
  simp only [quadForm, eucDot, matVec, matRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hSym i j]
  ring

theorem quadFormAddLeft {d : ℕ} (M : Fin d → Fin d → ℝ) (x₁ x₂ y : Fin d → ℝ) :
    quadForm M (x₁ + x₂) y = quadForm M x₁ y + quadForm M x₂ y :=
  eucDotAddLeft x₁ x₂ (matVec M y)

theorem quadFormAddRight {d : ℕ} (M : Fin d → Fin d → ℝ) (x y₁ y₂ : Fin d → ℝ) :
    quadForm M x (y₁ + y₂) = quadForm M x y₁ + quadForm M x y₂ := by
  unfold quadForm
  rw [matVecAddVec, eucDotAddRight]

theorem quadFormSmulLeft {d : ℕ} (M : Fin d → Fin d → ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    quadForm M (c • x) y = c * quadForm M x y :=
  eucDotSmulLeft c x (matVec M y)

theorem quadFormSmulRight {d : ℕ} (M : Fin d → Fin d → ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    quadForm M x (c • y) = c * quadForm M x y := by
  unfold quadForm
  rw [matVecSmulVec, eucDotSmulRight]

theorem quadFormMatAdd {d : ℕ} (A B : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    quadForm (matAdd A B) x y = quadForm A x y + quadForm B x y := by
  simp only [quadForm, matAdd, eucDot, matVec, matRow]
  have hTerm : ∀ i : Fin d,
      x i * ∑ j : Fin d, (A i j + B i j) * y j =
        x i * (∑ j : Fin d, A i j * y j) + x i * (∑ j : Fin d, B i j * y j) := fun i => by
    have hIn : ∀ j : Fin d, (A i j + B i j) * y j = A i j * y j + B i j * y j :=
      fun j => by ring
    simp only [hIn, Finset.sum_add_distrib, mul_add]
  simp only [hTerm, Finset.sum_add_distrib]

theorem rayleighFormAddVec {d : ℕ} {M : Fin d → Fin d → ℝ} (hSym : IsSymmetricMat M)
    {x y : Fin d → ℝ} (hOrth : quadForm M x y = 0) :
    rayleighForm M (x + y) = rayleighForm M x + rayleighForm M y := by
  unfold rayleighForm
  rw [quadFormAddLeft, quadFormAddRight, quadFormAddRight, quadFormSymm hSym y x, hOrth]
  ring

theorem absQuadFormLeFrobNorm {d : ℕ} (M : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    |quadForm M x y| ≤ frobNorm M * eucNorm x * eucNorm y := by
  unfold quadForm
  have h1 : |eucDot x (matVec M y)| ≤ eucNorm x * eucNorm (matVec M y) :=
    absEucDotLeMulEucNorm x (matVec M y)
  have h2 : eucNorm (matVec M y) ≤ frobNorm M * eucNorm y :=
    matVecEucNormLeFrobNormMul M y
  have h3 : eucNorm x * eucNorm (matVec M y) ≤ eucNorm x * (frobNorm M * eucNorm y) :=
    mul_le_mul_of_nonneg_left h2 (eucNormNonneg x)
  have hEq : eucNorm x * (frobNorm M * eucNorm y) = frobNorm M * eucNorm x * eucNorm y := by ring
  exact le_trans h1 (hEq ▸ h3)

theorem absRayleighFormLeFrobNormMulSq {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    |rayleighForm M x| ≤ frobNorm M * eucSqNorm x := by
  have h := absQuadFormLeFrobNorm M x x
  have hSq : frobNorm M * eucNorm x * eucNorm x = frobNorm M * eucSqNorm x := by
    rw [mul_assoc, ← sq, eucNormSq]
  exact hSq ▸ h

/-- Unit-vector Rayleigh perturbation bound: `|⟨x, (M + E) x⟩ - ⟨x, M x⟩| ≤ ‖E‖_F`. -/
theorem rayleighFormPerturbAbsLe {d : ℕ} (M E : Fin d → Fin d → ℝ)
    {x : Fin d → ℝ} (hx : eucSqNorm x = 1) :
    |rayleighForm (matAdd M E) x - rayleighForm M x| ≤ frobNorm E := by
  have hEq : rayleighForm (matAdd M E) x - rayleighForm M x = rayleighForm E x := by
    unfold rayleighForm
    rw [quadFormMatAdd]
    ring
  rw [hEq]
  simpa [hx] using absRayleighFormLeFrobNormMulSq E x

/-- Finite sign-symmetric distribution on `ℝ^d` witnessed by an involution `inv` satisfying
`sample (inv ω) = -sample ω` and `weight (inv ω) = weight ω`. -/
structure SymmetricLaw (Ω : Type) [Fintype Ω] (d : ℕ) where
  sample : Ω → (Fin d → ℝ)
  weight : Ω → ℝ
  inv : Ω → Ω
  weightNonneg : ∀ ω, 0 ≤ weight ω
  weightSum : ∑ ω : Ω, weight ω = 1
  invInvol : ∀ ω, inv (inv ω) = ω
  weightInv : ∀ ω, weight (inv ω) = weight ω
  sampleInv : ∀ ω, sample (inv ω) = -sample ω

/-- Expectation of a scalar observable `f : (Fin d → ℝ) → ℝ` under `SymmetricLaw L`. -/
def expectScalar {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ ω : Ω, L.weight ω * f (L.sample ω)

/-- 1st-order linear cross-moment `E_L[h(x) x] ∈ ℝ^d`. -/
def firstOrderMean {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ) : Fin d → ℝ :=
  fun i => expectScalar L (fun x => h x * x i)

/-- Menu-free 2nd-order Stein tensor `E_L[h(x) (x xᵀ - I_d)] ∈ ℝ^{d × d}`. -/
noncomputable def secondOrderStein {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => expectScalar L (fun x => h x * (x i * x j - if i = j then 1 else 0))

/-- Bilinear nonlinear interaction `h*(x) = γ ⟨u₁, x⟩ ⟨u₂, x⟩`. -/
def bilinearInteraction {d : ℕ} (γ : ℝ) (u₁ u₂ x : Fin d → ℝ) : ℝ :=
  γ * (eucDot u₁ x * eucDot u₂ x)

/-- 3-way cubic interaction `h₃(x) = γ₃ ⟨u₁, x⟩ ⟨u₂, x⟩ ⟨u₃, x⟩`. -/
def cubicInteraction {d : ℕ} (γ₃ : ℝ) (u₁ u₂ u₃ x : Fin d → ℝ) : ℝ :=
  γ₃ * (eucDot u₁ x * eucDot u₂ x * eucDot u₃ x)

/-- Under any `SymmetricLaw L`, every odd scalar observable (`f (-x) = -f x`) has exact
expectation `0`. -/
theorem expectScalarEqZeroOfOdd {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (f : (Fin d → ℝ) → ℝ)
    (hOdd : ∀ x : Fin d → ℝ, f (-x) = -f x) :
    expectScalar L f = 0 := by
  let e : Ω ≃ Ω := ⟨L.inv, L.inv, L.invInvol, L.invInvol⟩
  have hComp : ∑ ω : Ω, L.weight (e ω) * f (L.sample (e ω)) =
      ∑ ω : Ω, L.weight ω * f (L.sample ω) :=
    Equiv.sum_comp e (fun ω => L.weight ω * f (L.sample ω))
  have hNeg : ∑ ω : Ω, L.weight (e ω) * f (L.sample (e ω)) =
      -(∑ ω : Ω, L.weight ω * f (L.sample ω)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change L.weight (L.inv ω) * f (L.sample (L.inv ω)) = -(L.weight ω * f (L.sample ω))
    rw [L.weightInv ω, L.sampleInv ω, hOdd (L.sample ω)]
    ring
  unfold expectScalar
  linarith

/-- **First-Order Linear Blindness:** every even nonlinear interaction `h (-x) = h x` vanishes
identically under 1st-order linear projections `firstOrderMean L h = 0` for any `SymmetricLaw L`. -/
theorem evenInteractionFirstOrderBlind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ)
    (hEven : ∀ x : Fin d → ℝ, h (-x) = h x) :
    firstOrderMean L h = 0 := by
  funext i
  refine expectScalarEqZeroOfOdd L (fun x => h x * x i) fun x => ?_
  dsimp only
  rw [hEven x, Pi.neg_apply]
  ring

theorem bilinearInteractionEven {d : ℕ} (γ : ℝ) (u₁ u₂ x : Fin d → ℝ) :
    bilinearInteraction γ u₁ u₂ (-x) = bilinearInteraction γ u₁ u₂ x := by
  unfold bilinearInteraction
  rw [eucDotNegRight, eucDotNegRight]
  ring

/-- **Bilinear Linear Blindness:** `bilinearInteraction γ u₁ u₂` has identically zero 1st-order
linear cross-moment under every sign-symmetric input law. -/
theorem bilinearFirstOrderBlind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    firstOrderMean L (bilinearInteraction γ u₁ u₂) = 0 :=
  evenInteractionFirstOrderBlind L (bilinearInteraction γ u₁ u₂)
    (bilinearInteractionEven γ u₁ u₂)

/-! ## 2. Orthogonal-Rotation-Invariant 2nd-Order Stein Spectral Emergence -/

/-- Symmetric rank-2 Stein operator `M_⊥ = γ (w₊ w₊ᵀ - w₋ w₋ᵀ)`. -/
def steinRank2Op {d : ℕ} (γ : ℝ) (wPlus wMinus : Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => γ * (wPlus i * wPlus j - wMinus i * wMinus j)

/-- Positive eigen-direction `w₊ = (u₁ + u₂) / √2`. -/
noncomputable def wPlusOf {d : ℕ} (u₁ u₂ : Fin d → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt 2) • (u₁ + u₂)

/-- Negative eigen-direction `w₋ = (u₁ - u₂) / √2`. -/
noncomputable def wMinusOf {d : ℕ} (u₁ u₂ : Fin d → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt 2) • (u₁ - u₂)

/-- Recovered quadratic concept `φ_nl(x) = (1 / 2) (⟨w₊, x⟩² - ⟨w₋, x⟩²)`. -/
noncomputable def quadConcept {d : ℕ} (wPlus wMinus x : Fin d → ℝ) : ℝ :=
  (1 / 2) * ((eucDot wPlus x) ^ 2 - (eucDot wMinus x) ^ 2)

theorem oneDivSqrtTwoSq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Orthonormal `(u₁, u₂)` map to orthonormal `(w₊, w₋)`. -/
theorem wPlusMinusOrthonormal {d : ℕ} {u₁ u₂ : Fin d → ℝ}
    (hu₁ : eucSqNorm u₁ = 1) (hu₂ : eucSqNorm u₂ = 1) (hOrth : eucDot u₁ u₂ = 0) :
    eucSqNorm (wPlusOf u₁ u₂) = 1 ∧
    eucSqNorm (wMinusOf u₁ u₂) = 1 ∧
    eucDot (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) = 0 := by
  have h11 : eucDot u₁ u₁ = 1 := hu₁
  have h22 : eucDot u₂ u₂ = 1 := hu₂
  refine ⟨?_, ?_, ?_⟩
  · unfold wPlusOf
    rw [eucSqNormSmul, eucSqNormAdd, hu₁, hu₂, hOrth, oneDivSqrtTwoSq]
    ring
  · unfold wMinusOf
    rw [eucSqNormSmul, eucSqNormSub, hu₁, hu₂, hOrth, oneDivSqrtTwoSq]
    ring
  · unfold wPlusOf wMinusOf
    rw [eucDotSmulLeft, eucDotSmulRight, eucDotAddLeft,
      eucDotSubRight, eucDotSubRight, eucDotComm u₂ u₁, h11, h22, hOrth]
    ring

/-- Exact rank-2 identity: `γ (w₊ w₊ᵀ - w₋ w₋ᵀ) = γ (u₁ u₂ᵀ + u₂ u₁ᵀ)`. -/
theorem steinRank2OpEqBilinearSymm {d : ℕ} (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    steinRank2Op γ (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) =
      fun i j => γ * (u₁ i * u₂ j + u₂ i * u₁ j) := by
  funext i j
  unfold steinRank2Op wPlusOf wMinusOf
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  calc
    γ * (1 / Real.sqrt 2 * (u₁ i + u₂ i) * (1 / Real.sqrt 2 * (u₁ j + u₂ j)) -
         1 / Real.sqrt 2 * (u₁ i - u₂ i) * (1 / Real.sqrt 2 * (u₁ j - u₂ j)))
        = γ * ((1 / Real.sqrt 2) ^ 2 * (2 * (u₁ i * u₂ j + u₂ i * u₁ j))) := by ring
    _ = γ * ((1 / 2 : ℝ) * (2 * (u₁ i * u₂ j + u₂ i * u₁ j))) := by rw [oneDivSqrtTwoSq]
    _ = γ * (u₁ i * u₂ j + u₂ i * u₁ j) := by ring

/-- Exact concept recovery: `φ_nl(x) = (1 / 2) (⟨w₊, x⟩² - ⟨w₋, x⟩²) = ⟨u₁, x⟩ ⟨u₂, x⟩`. -/
theorem quadConceptRecoversBilinear {d : ℕ} (u₁ u₂ x : Fin d → ℝ) :
    quadConcept (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) x = eucDot u₁ x * eucDot u₂ x := by
  unfold quadConcept wPlusOf wMinusOf
  rw [eucDotSmulLeft, eucDotSmulLeft, eucDotAddLeft, eucDotSubLeft]
  calc
    1 / 2 * ((1 / Real.sqrt 2 * (eucDot u₁ x + eucDot u₂ x)) ^ 2 -
             (1 / Real.sqrt 2 * (eucDot u₁ x - eucDot u₂ x)) ^ 2)
        = (1 / Real.sqrt 2) ^ 2 * (2 * (eucDot u₁ x * eucDot u₂ x)) := by ring
    _ = (1 / 2 : ℝ) * (2 * (eucDot u₁ x * eucDot u₂ x)) := by rw [oneDivSqrtTwoSq]
    _ = eucDot u₁ x * eucDot u₂ x := by ring

theorem matVecSteinRank2Op {d : ℕ} (γ : ℝ) (wPlus wMinus v : Fin d → ℝ) :
    matVec (steinRank2Op γ wPlus wMinus) v =
      (γ * eucDot wPlus v) • wPlus - (γ * eucDot wMinus v) • wMinus := by
  funext i
  simp only [matVec, matRow, steinRank2Op, eucDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hTerm : ∀ j : Fin d,
      γ * (wPlus i * wPlus j - wMinus i * wMinus j) * v j =
        (γ * wPlus i) * (wPlus j * v j) - (γ * wMinus i) * (wMinus j * v j) := fun j => by ring
  simp only [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem frobSqNormSteinRank2Op {d : ℕ} (γ : ℝ) {wPlus wMinus : Fin d → ℝ}
    (hwP : eucSqNorm wPlus = 1) (hwM : eucSqNorm wMinus = 1) (hOrth : eucDot wPlus wMinus = 0) :
    frobSqNorm (steinRank2Op γ wPlus wMinus) = 2 * γ ^ 2 := by
  have hRow : ∀ i : Fin d,
      eucSqNorm (matRow (steinRank2Op γ wPlus wMinus) i) =
        γ ^ 2 * (wPlus i * wPlus i + wMinus i * wMinus i) := by
    intro i
    have hInner :
        eucSqNorm (matRow (steinRank2Op γ wPlus wMinus) i) =
          γ ^ 2 * (wPlus i * wPlus i * eucSqNorm wPlus -
            2 * (wPlus i * wMinus i) * eucDot wPlus wMinus +
            wMinus i * wMinus i * eucSqNorm wMinus) := by
      simp only [eucSqNorm, eucDot, matRow, steinRank2Op]
      have hTerm : ∀ j : Fin d,
          γ * (wPlus i * wPlus j - wMinus i * wMinus j) *
            (γ * (wPlus i * wPlus j - wMinus i * wMinus j)) =
            (γ ^ 2 * (wPlus i * wPlus i)) * (wPlus j * wPlus j) -
            (γ ^ 2 * (2 * (wPlus i * wMinus i))) * (wPlus j * wMinus j) +
            (γ ^ 2 * (wMinus i * wMinus i)) * (wMinus j * wMinus j) := fun j => by ring
      simp only [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hInner, hwP, hwM, hOrth]
    ring
  unfold frobSqNorm
  simp only [hRow]
  have hDist : ∀ i : Fin d,
      γ ^ 2 * (wPlus i * wPlus i + wMinus i * wMinus i) =
        γ ^ 2 * (wPlus i * wPlus i) + γ ^ 2 * (wMinus i * wMinus i) := fun i => by ring
  simp only [hDist, Finset.sum_add_distrib, ← Finset.mul_sum]
  change γ ^ 2 * eucSqNorm wPlus + γ ^ 2 * eucSqNorm wMinus = 2 * γ ^ 2
  rw [hwP, hwM]
  ring

/-- **Exact 2nd-Order Spectral Decomposition & Nuisance Separation:**
for orthonormal `(w₊, w₋)` and `γ > 0`, `M_⊥ = steinRank2Op γ w₊ w₋` has exact eigenvalues
`{+γ, -γ}` on `{w₊, w₋}`, exact `0`-eigenspace on every vector orthogonal to `span(w₊, w₋)`,
and squared Frobenius energy `2 * γ ^ 2 > 0`. -/
theorem steinRank2OpSpectralEigengap {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {wPlus wMinus : Fin d → ℝ}
    (hwP : eucSqNorm wPlus = 1) (hwM : eucSqNorm wMinus = 1) (hOrth : eucDot wPlus wMinus = 0) :
    matVec (steinRank2Op γ wPlus wMinus) wPlus = γ • wPlus ∧
    matVec (steinRank2Op γ wPlus wMinus) wMinus = (-γ) • wMinus ∧
    (∀ v : Fin d → ℝ, eucDot wPlus v = 0 → eucDot wMinus v = 0 →
      matVec (steinRank2Op γ wPlus wMinus) v = 0) ∧
    frobSqNorm (steinRank2Op γ wPlus wMinus) = 2 * γ ^ 2 ∧
    0 < frobSqNorm (steinRank2Op γ wPlus wMinus) := by
  have hPP : eucDot wPlus wPlus = 1 := hwP
  have hMM : eucDot wMinus wMinus = 1 := hwM
  have hMP : eucDot wMinus wPlus = 0 := by rw [eucDotComm, hOrth]
  refine ⟨?_, ?_, ?_, frobSqNormSteinRank2Op γ hwP hwM hOrth, ?_⟩
  · rw [matVecSteinRank2Op, hPP, hMP]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [matVecSteinRank2Op, hOrth, hMM]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro v hvP hvM
    rw [matVecSteinRank2Op, hvP, hvM]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  · rw [frobSqNormSteinRank2Op γ hwP hwM hOrth]
    positivity

/-- Conjugation identity `Q M_⊥ Qᵀ = steinRank2Op γ (Q w₊) (Q w₋)` for any matrix `Q`. -/
theorem matMulSteinRank2OpMatTranspose {d : ℕ} (Q : Fin d → Fin d → ℝ)
    (γ : ℝ) (wPlus wMinus : Fin d → ℝ) :
    matMul (matMul Q (steinRank2Op γ wPlus wMinus)) (matTranspose Q) =
      steinRank2Op γ (matVec Q wPlus) (matVec Q wMinus) := by
  funext i j
  simp only [matMul, matTranspose, steinRank2Op, matVec, matRow, eucDot]
  have hMid : ∀ l : Fin d,
      (∑ k : Fin d, Q i k * (γ * (wPlus k * wPlus l - wMinus k * wMinus l))) =
        (γ * wPlus l) * (∑ k : Fin d, Q i k * wPlus k) -
        (γ * wMinus l) * (∑ k : Fin d, Q i k * wMinus k) := by
    intro l
    have hTerm : ∀ k : Fin d,
        Q i k * (γ * (wPlus k * wPlus l - wMinus k * wMinus l)) =
          (γ * wPlus l) * (Q i k * wPlus k) - (γ * wMinus l) * (Q i k * wMinus k) := fun k => by
      ring
    simp only [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [hMid]
  have hOut : ∀ l : Fin d,
      ((γ * wPlus l) * (∑ k : Fin d, Q i k * wPlus k) -
       (γ * wMinus l) * (∑ k : Fin d, Q i k * wMinus k)) * Q j l =
        (γ * (∑ k : Fin d, Q i k * wPlus k)) * (Q j l * wPlus l) -
        (γ * (∑ k : Fin d, Q i k * wMinus k)) * (Q j l * wMinus l) := fun l => by ring
  simp only [hOut, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Orthogonal-Rotation-Invariant Spectral Recovery:** for ANY `d`, ANY orthogonal matrix
`Q ∈ O(d)`, and ANY orthonormal `(w₊, w₋)`, `Q M_⊥ Qᵀ` has orthonormal rotated eigenvectors
`(Q w₊, Q w₋)` with identical eigenvalues `{+γ, -γ}`, identical orthogonal `0`-eigenspace
(preserving spectral gap `γ`), and identical Frobenius energy `2 * γ ^ 2`. -/
theorem steinRank2OpOrthogonalInvariant {d : ℕ} {Q : Fin d → Fin d → ℝ}
    (hQ : IsOrthogonal Q) {γ : ℝ} (hγ : 0 < γ)
    {wPlus wMinus : Fin d → ℝ}
    (hwP : eucSqNorm wPlus = 1) (hwM : eucSqNorm wMinus = 1) (hOrth : eucDot wPlus wMinus = 0) :
    let MRot := matMul (matMul Q (steinRank2Op γ wPlus wMinus)) (matTranspose Q)
    let qPlus := matVec Q wPlus
    let qMinus := matVec Q wMinus
    MRot = steinRank2Op γ qPlus qMinus ∧
    eucSqNorm qPlus = 1 ∧
    eucSqNorm qMinus = 1 ∧
    eucDot qPlus qMinus = 0 ∧
    matVec MRot qPlus = γ • qPlus ∧
    matVec MRot qMinus = (-γ) • qMinus ∧
    (∀ v : Fin d → ℝ, eucDot qPlus v = 0 → eucDot qMinus v = 0 → matVec MRot v = 0) ∧
    frobSqNorm MRot = frobSqNorm (steinRank2Op γ wPlus wMinus) := by
  have hConj := matMulSteinRank2OpMatTranspose Q γ wPlus wMinus
  have hqP : eucSqNorm (matVec Q wPlus) = 1 := by
    unfold eucSqNorm
    rw [isOrthogonalPreservesEucDot hQ wPlus wPlus]
    exact hwP
  have hqM : eucSqNorm (matVec Q wMinus) = 1 := by
    unfold eucSqNorm
    rw [isOrthogonalPreservesEucDot hQ wMinus wMinus]
    exact hwM
  have hqO : eucDot (matVec Q wPlus) (matVec Q wMinus) = 0 := by
    rw [isOrthogonalPreservesEucDot hQ wPlus wMinus]
    exact hOrth
  have hSpec := steinRank2OpSpectralEigengap hγ hqP hqM hqO
  have hFrobOrig := frobSqNormSteinRank2Op γ hwP hwM hOrth
  refine ⟨hConj, hqP, hqM, hqO, ?_, ?_, ?_, ?_⟩
  · rw [hConj]; exact hSpec.1
  · rw [hConj]; exact hSpec.2.1
  · intro v hvP hvM
    rw [hConj]
    exact hSpec.2.2.1 v hvP hvM
  · rw [hConj, hSpec.2.2.2.1, hFrobOrig]

/-- Exact invariance of the recovered quadratic concept under simultaneous orthogonal rotation. -/
theorem quadConceptOrthogonalInvariant {d : ℕ} {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (wPlus wMinus x : Fin d → ℝ) :
    quadConcept (matVec Q wPlus) (matVec Q wMinus) (matVec Q x) =
      quadConcept wPlus wMinus x := by
  unfold quadConcept
  rw [isOrthogonalPreservesEucDot hQ wPlus x, isOrthogonalPreservesEucDot hQ wMinus x]

/-- Pushforward of a `SymmetricLaw` by a linear map `Q : Fin d → Fin d → ℝ`. -/
def rotateLaw {Ω : Type} [Fintype Ω] {d : ℕ}
    (Q : Fin d → Fin d → ℝ) (L : SymmetricLaw Ω d) : SymmetricLaw Ω d where
  sample ω := matVec Q (L.sample ω)
  weight := L.weight
  inv := L.inv
  weightNonneg := L.weightNonneg
  weightSum := L.weightSum
  invInvol := L.invInvol
  weightInv := L.weightInv
  sampleInv ω := by rw [L.sampleInv ω, matVecNeg]

/-- **Estimator-Level `O(d)` Equivariance (`secondOrderSteinRotateLaw`):**
for ANY `SymmetricLaw Ω d`, ANY observable `h`, and ANY orthogonal matrix `Q ∈ O(d)`, the
menu-free estimator `secondOrderStein` on the rotated law `rotateLaw Q L` and rotated observable
`x ↦ h (Qᵀ x)` equals `Q * secondOrderStein L h * Qᵀ`. -/
theorem secondOrderSteinRotateLaw {Ω : Type} [Fintype Ω] {d : ℕ}
    {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ) :
    secondOrderStein (rotateLaw Q L) (fun x => h (matVec (matTranspose Q) x)) =
      matMul (matMul Q (secondOrderStein L h)) (matTranspose Q) := by
  funext i j
  simp only [secondOrderStein, expectScalar, rotateLaw, matMul, matTranspose]
  have hLhsTerm : ∀ ω : Ω,
      L.weight ω *
        (h (matVec (matTranspose Q) (matVec Q (L.sample ω))) *
          (matVec Q (L.sample ω) i * matVec Q (L.sample ω) j - if i = j then 1 else 0)) =
      L.weight ω *
        (h (L.sample ω) *
          (∑ k : Fin d, ∑ l : Fin d,
            Q i k * Q j l * (L.sample ω k * L.sample ω l - if k = l then 1 else 0))) := by
    intro ω
    rw [isOrthogonalTransposeLeft hQ (L.sample ω)]
    congr 2
    have hProd :
        matVec Q (L.sample ω) i * matVec Q (L.sample ω) j =
          ∑ k : Fin d, ∑ l : Fin d, Q i k * Q j l * (L.sample ω k * L.sample ω l) := by
      simp only [matVec, matRow, eucDot]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hDelta :
        (if i = j then (1 : ℝ) else 0) =
          ∑ k : Fin d, ∑ l : Fin d, Q i k * Q j l * (if k = l then (1 : ℝ) else 0) := by
      rw [← isOrthogonalRowOrthonormal hQ i j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hne
        simp [hne.symm]
      · intro hMem
        exact absurd (Finset.mem_univ k) hMem
    rw [hProd, hDelta, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun ω _ => hLhsTerm ω]
  have hRhsExpand :
      (∑ l : Fin d, (∑ k : Fin d, Q i k *
        (∑ ω : Ω, L.weight ω * (h (L.sample ω) *
          (L.sample ω k * L.sample ω l - if k = l then 1 else 0)))) * Q j l) =
      ∑ l : Fin d, ∑ k : Fin d, ∑ ω : Ω,
        L.weight ω * (h (L.sample ω) *
          (Q i k * Q j l * (L.sample ω k * L.sample ω l - if k = l then 1 else 0))) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hRhsExpand]
  have hSwap1 :
      (∑ ω : Ω, L.weight ω * (h (L.sample ω) *
        ∑ k : Fin d, ∑ l : Fin d,
          Q i k * Q j l * (L.sample ω k * L.sample ω l - if k = l then 1 else 0))) =
      ∑ ω : Ω, ∑ k : Fin d, ∑ l : Fin d,
        L.weight ω * (h (L.sample ω) *
          (Q i k * Q j l * (L.sample ω k * L.sample ω l - if k = l then 1 else 0))) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hSwap1, Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Corollary: `secondOrderStein` on `rotateLaw Q L` and rotated bilinear directions `(Q u₁, Q u₂)`
equals `Q * secondOrderStein L (bilinearInteraction γ u₁ u₂) * Qᵀ`. -/
theorem secondOrderSteinRotateLawBilinear {Ω : Type} [Fintype Ω] {d : ℕ}
    {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (L : SymmetricLaw Ω d) (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    secondOrderStein (rotateLaw Q L) (bilinearInteraction γ (matVec Q u₁) (matVec Q u₂)) =
      matMul (matMul Q (secondOrderStein L (bilinearInteraction γ u₁ u₂))) (matTranspose Q) := by
  have hFun : bilinearInteraction γ (matVec Q u₁) (matVec Q u₂) =
      fun x => bilinearInteraction γ u₁ u₂ (matVec (matTranspose Q) x) := by
    funext x
    unfold bilinearInteraction
    rw [eucDotMatVecTranspose, eucDotMatVecTranspose]
  rw [hFun]
  exact secondOrderSteinRotateLaw hQ L (bilinearInteraction γ u₁ u₂)

/-- 4th-order `O(d)`-isotropic Stein identity (satisfied by standard Gaussian `N(0, I_d)` and
by finite-support 4-designs / Gaussian cubature rules). -/
def IsIsotropic4Law {Ω : Type} [Fintype Ω] {d : ℕ} (L : SymmetricLaw Ω d) : Prop :=
  ∀ (a b : Fin d → ℝ) (i j : Fin d),
    expectScalar L (fun x => (eucDot a x * eucDot b x) * (x i * x j - if i = j then 1 else 0)) =
      a i * b j + a j * b i

/-- **Coordinate-Free Bilinear Recovery on Any 4th-Order Isotropic Law:**
for ANY `SymmetricLaw L` satisfying `IsIsotropic4Law L` and ANY directions `u₁, u₂ : Fin d → ℝ`
(no coordinate-axis alignment assumed), `secondOrderStein L (bilinearInteraction γ u₁ u₂)` equals
`steinRank2Op γ (wPlusOf u₁ u₂) (wMinusOf u₁ u₂)`. -/
theorem secondOrderSteinBilinearOfIsotropic4 {Ω : Type} [Fintype Ω] {d : ℕ}
    {L : SymmetricLaw Ω d} (hIso : IsIsotropic4Law L)
    (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    secondOrderStein L (bilinearInteraction γ u₁ u₂) =
      steinRank2Op γ (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) := by
  rw [steinRank2OpEqBilinearSymm]
  funext i j
  unfold secondOrderStein expectScalar bilinearInteraction
  have hPull :
      ∑ ω : Ω, L.weight ω *
        (γ * (eucDot u₁ (L.sample ω) * eucDot u₂ (L.sample ω)) *
          (L.sample ω i * L.sample ω j - if i = j then 1 else 0)) =
      γ * ∑ ω : Ω, L.weight ω *
        ((eucDot u₁ (L.sample ω) * eucDot u₂ (L.sample ω)) *
          (L.sample ω i * L.sample ω j - if i = j then 1 else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hPull]
  have h := hIso u₁ u₂ i j
  unfold expectScalar at h
  rw [h]
  ring

/-- Explicit 9-point symmetric 2D Gaussian cubature sample points:
`0 ↦ (0, 0)`, `1,2 ↦ (±2, 0)`, `3,4 ↦ (0, ±2)`, `5,6,7,8 ↦ (±√2, ±√2)`. -/
noncomputable def gaussianCubature2Sample (k : Fin 9) : Fin 2 → ℝ :=
  match k.1 with
  | 0 => ![0, 0]
  | 1 => ![2, 0]
  | 2 => ![-2, 0]
  | 3 => ![0, 2]
  | 4 => ![0, -2]
  | 5 => ![Real.sqrt 2, Real.sqrt 2]
  | 6 => ![-Real.sqrt 2, -Real.sqrt 2]
  | 7 => ![Real.sqrt 2, -Real.sqrt 2]
  | _ => ![-Real.sqrt 2, Real.sqrt 2]

/-- Sign-flip involution on `Fin 9` pairing opposite points of `gaussianCubature2Sample`. -/
def gaussianCubature2Inv (k : Fin 9) : Fin 9 :=
  match k.1 with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨3, by omega⟩
  | 5 => ⟨6, by omega⟩
  | 6 => ⟨5, by omega⟩
  | 7 => ⟨8, by omega⟩
  | _ => ⟨7, by omega⟩

/-- Weights of the 9-point 2D Gaussian cubature: `1 / 2` at the origin and `1 / 16` at each of the
8 nonzero nodes. -/
noncomputable def gaussianCubature2Weight (k : Fin 9) : ℝ :=
  if k.1 = 0 then (1 / 2 : ℝ) else (1 / 16 : ℝ)

/-- Inhabited finite-support 9-point 2D Gaussian cubature `SymmetricLaw`. -/
noncomputable def gaussianCubature2Law : SymmetricLaw (Fin 9) 2 where
  sample := gaussianCubature2Sample
  weight := gaussianCubature2Weight
  inv := gaussianCubature2Inv
  weightNonneg k := by
    unfold gaussianCubature2Weight
    split_ifs <;> norm_num
  weightSum := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, gaussianCubature2Weight]
    norm_num
  invInvol k := by
    fin_cases k <;> rfl
  weightInv k := by
    fin_cases k <;> rfl
  sampleInv k := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [gaussianCubature2Sample, gaussianCubature2Inv]

theorem expectScalarBilinearExpand {Ω : Type} [Fintype Ω]
    (L : SymmetricLaw Ω 2) (a b : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    expectScalar L (fun x => (eucDot a x * eucDot b x) * g x) =
      (a 0 * b 0) * expectScalar L (fun x => x 0 * x 0 * g x) +
      (a 0 * b 1 + a 1 * b 0) * expectScalar L (fun x => x 0 * x 1 * g x) +
      (a 1 * b 1) * expectScalar L (fun x => x 1 * x 1 * g x) := by
  unfold expectScalar
  have hPt : ∀ ω : Ω,
      L.weight ω * ((eucDot a (L.sample ω) * eucDot b (L.sample ω)) * g (L.sample ω)) =
        (a 0 * b 0) * (L.weight ω * (L.sample ω 0 * L.sample ω 0 * g (L.sample ω))) +
        (a 0 * b 1 + a 1 * b 0) * (L.weight ω * (L.sample ω 0 * L.sample ω 1 * g (L.sample ω))) +
        (a 1 * b 1) * (L.weight ω * (L.sample ω 1 * L.sample ω 1 * g (L.sample ω))) := by
    intro ω
    simp only [eucDot, Fin.sum_univ_two]
    ring
  rw [Finset.sum_congr rfl fun ω _ => hPt ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Non-vacuity witness: the 9-point finite-support 2D Gaussian cubature satisfies
`IsIsotropic4Law`, so `secondOrderSteinBilinearOfIsotropic4` recovers `steinRank2Op` for EVERY
orthogonal pair `(u₁, u₂)` at arbitrary orientation in `ℝ²`. -/
theorem gaussianCubature2LawIsIsotropic4 : IsIsotropic4Law gaussianCubature2Law := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hCalc : ∀ (f : (Fin 2 → ℝ) → ℝ),
      expectScalar gaussianCubature2Law f =
        (1 / 2 : ℝ) * f ![0, 0] +
        (1 / 16 : ℝ) * (f ![2, 0] + f ![-2, 0] + f ![0, 2] + f ![0, -2] +
          f ![Real.sqrt 2, Real.sqrt 2] + f ![-Real.sqrt 2, -Real.sqrt 2] +
          f ![Real.sqrt 2, -Real.sqrt 2] + f ![-Real.sqrt 2, Real.sqrt 2]) := by
    intro f
    simp [expectScalar, gaussianCubature2Law, gaussianCubature2Weight,
      gaussianCubature2Sample, Fin.sum_univ_succ]
    ring
  intro a b i j
  rw [expectScalarBilinearExpand]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp only [↓reduceIte, hCalc, Matrix.cons_val_zero, Matrix.cons_val_one]
    have m1 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0 - 1)) +
        (1 / 16 : ℝ) * (2 * 2 * (2 * 2 - 1) + -2 * -2 * (-2 * -2 - 1) + 0 * 0 * (0 * 0 - 1) +
          0 * 0 * (0 * 0 - 1) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1)) = 2 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m2 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0 - 1)) +
        (1 / 16 : ℝ) * (2 * 0 * (2 * 2 - 1) + -2 * 0 * (-2 * -2 - 1) + 0 * 2 * (0 * 0 - 1) +
          0 * -2 * (0 * 0 - 1) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          Real.sqrt 2 * -Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m3 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0 - 1)) +
        (1 / 16 : ℝ) * (0 * 0 * (2 * 2 - 1) + 0 * 0 * (-2 * -2 - 1) + 2 * 2 * (0 * 0 - 1) +
          -2 * -2 * (0 * 0 - 1) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          Real.sqrt 2 * Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    rw [m1, m2, m3]; ring
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, sub_zero, hCalc,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have m1 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0)) +
        (1 / 16 : ℝ) * (2 * 2 * (2 * 0) + -2 * -2 * (-2 * 0) + 0 * 0 * (0 * 2) +
          0 * 0 * (0 * -2) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2) +
          Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * -Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * Real.sqrt 2)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m2 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0)) +
        (1 / 16 : ℝ) * (2 * 0 * (2 * 0) + -2 * 0 * (-2 * 0) + 0 * 2 * (0 * 2) +
          0 * -2 * (0 * -2) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2) +
          Real.sqrt 2 * -Real.sqrt 2 * (Real.sqrt 2 * -Real.sqrt 2) +
          -Real.sqrt 2 * Real.sqrt 2 * (-Real.sqrt 2 * Real.sqrt 2)) = 1 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m3 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0)) +
        (1 / 16 : ℝ) * (0 * 0 * (2 * 0) + 0 * 0 * (-2 * 0) + 2 * 2 * (0 * 2) +
          -2 * -2 * (0 * -2) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (Real.sqrt 2 * -Real.sqrt 2) +
          Real.sqrt 2 * Real.sqrt 2 * (-Real.sqrt 2 * Real.sqrt 2)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    rw [m1, m2, m3]; ring
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub_zero, hCalc,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have m1 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0)) +
        (1 / 16 : ℝ) * (2 * 2 * (0 * 2) + -2 * -2 * (0 * -2) + 0 * 0 * (2 * 0) +
          0 * 0 * (-2 * 0) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2) +
          Real.sqrt 2 * Real.sqrt 2 * (-Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (Real.sqrt 2 * -Real.sqrt 2)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m2 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0)) +
        (1 / 16 : ℝ) * (2 * 0 * (0 * 2) + -2 * 0 * (0 * -2) + 0 * 2 * (2 * 0) +
          0 * -2 * (-2 * 0) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2) +
          Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * -Real.sqrt 2)) = 1 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m3 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0)) +
        (1 / 16 : ℝ) * (0 * 0 * (0 * 2) + 0 * 0 * (0 * -2) + 2 * 2 * (2 * 0) +
          -2 * -2 * (-2 * 0) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * Real.sqrt 2) +
          Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * -Real.sqrt 2)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    rw [m1, m2, m3]; ring
  · simp only [↓reduceIte, hCalc, Matrix.cons_val_zero, Matrix.cons_val_one]
    have m1 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0 - 1)) +
        (1 / 16 : ℝ) * (2 * 2 * (0 * 0 - 1) + -2 * -2 * (0 * 0 - 1) + 0 * 0 * (2 * 2 - 1) +
          0 * 0 * (-2 * -2 - 1) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          Real.sqrt 2 * Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m2 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0 - 1)) +
        (1 / 16 : ℝ) * (2 * 0 * (0 * 0 - 1) + -2 * 0 * (0 * 0 - 1) + 0 * 2 * (2 * 2 - 1) +
          0 * -2 * (-2 * -2 - 1) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          -Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1)) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    have m3 : (1 / 2 : ℝ) * (0 * 0 * (0 * 0 - 1)) +
        (1 / 16 : ℝ) * (0 * 0 * (0 * 0 - 1) + 0 * 0 * (0 * 0 - 1) + 2 * 2 * (2 * 2 - 1) +
          -2 * -2 * (-2 * -2 - 1) + Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          -Real.sqrt 2 * -Real.sqrt 2 * (-Real.sqrt 2 * -Real.sqrt 2 - 1) +
          Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2 - 1)) = 2 := by
      simp only [neg_mul, mul_neg, neg_neg, hs2]; norm_num
    rw [m1, m2, m3]; ring

/-! ## 3. Finite-Sample Rayleigh Spectral-Gap Survival, Chebyshev `N_crit`, & Inversion Countermodel -/

/-- Event probability under a finite distribution `μ : FinDist Ω`. -/
noncomputable def probOf {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (E : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if E ω then μ.w ω else 0

/-- Expectation of `X : Ω → ℝ` under `μ : FinDist Ω`. -/
def expectVal {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * X ω

theorem probOfMono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {E₁ E₂ : Ω → Prop}
    (hSub : ∀ ω, E₁ ω → E₂ ω) :
    probOf μ E₁ ≤ probOf μ E₂ := by
  unfold probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hSub ω h1) h2
  · exact μ.nonneg ω
  · exact le_rfl

/-- Finite-support Markov inequality over `Divergences.FinDist`. -/
theorem markovFinDist {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (X : Ω → ℝ) (hNonneg : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    probOf μ (fun ω => t ≤ X ω) ≤ expectVal μ X / t := by
  have hMul : t * probOf μ (fun ω => t ≤ X ω) ≤ expectVal μ X := by
    unfold probOf expectVal
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hge
    · have h1 : t * μ.w ω ≤ X ω * μ.w ω := mul_le_mul_of_nonneg_right hge (μ.nonneg ω)
      linarith [show X ω * μ.w ω = μ.w ω * X ω by ring]
    · rw [mul_zero]
      exact mul_nonneg (μ.nonneg ω) (hNonneg ω)
  exact (le_div_iff₀ ht).mpr (by linarith [mul_comm (probOf μ (fun ω => t ≤ X ω)) t])

/-- Orthogonal signal/nuisance subspace splitting of a unit vector `w` under symmetric `M` with
spectral gap `gap` below top eigenvalue `lamTop`. -/
structure SpectralSubspaceSplit {d : ℕ} (M : Fin d → Fin d → ℝ) (lamTop gap : ℝ)
    (w wSig wPerp : Fin d → ℝ) : Prop where
  decomp : w = wSig + wPerp
  unitW : eucSqNorm w = 1
  orthVec : eucDot wSig wPerp = 0
  orthOp : quadForm M wSig wPerp = 0
  sigBound : rayleighForm M wSig ≤ lamTop * eucSqNorm wSig
  perpBound : rayleighForm M wPerp ≤ (lamTop - gap) * eucSqNorm wPerp

/-- Prop-witness bundling quantitative subspace alignment preservation under `2 * ‖E‖_F < gap`. -/
structure SubspaceAlignmentWitness {d : ℕ} (M E : Fin d → Fin d → ℝ)
    (uTop w wSig wPerp : Fin d → ℝ) (lamTop gap : ℝ) : Prop where
  gapPos : 0 < gap
  perturbWithinHalfGap : 2 * frobNorm E < gap
  perpEnergyLe : eucSqNorm wPerp ≤ (2 * frobNorm E) / gap
  sigEnergyGe : 1 - (2 * frobNorm E) / gap ≤ eucSqNorm wSig
  sigEnergyPos : 0 < eucSqNorm wSig
  empiricalRayleighLower : lamTop - 2 * frobNorm E ≤ rayleighForm M w

/-- **Rayleigh Spectral-Gap Ordering Survival:** whenever `2 * ‖E‖_F < gap`, population Rayleigh
separation `gap ≤ R_M(u) - R_M(v)` strictly survives perturbation with margin `≥ gap - 2 * ‖E‖_F`. -/
theorem rayleighGapSurvivesOfTwoMulPerturbLt {d : ℕ} (M E : Fin d → Fin d → ℝ)
    {u v : Fin d → ℝ} (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) {gap : ℝ}
    (hSep : rayleighForm M v + gap ≤ rayleighForm M u)
    (hPerturb : 2 * frobNorm E < gap) :
    rayleighForm (matAdd M E) v < rayleighForm (matAdd M E) u ∧
    gap - 2 * frobNorm E ≤ rayleighForm (matAdd M E) u - rayleighForm (matAdd M E) v := by
  have hU := abs_le.mp (rayleighFormPerturbAbsLe M E hu)
  have hV := abs_le.mp (rayleighFormPerturbAbsLe M E hv)
  exact ⟨by linarith [hU.1, hV.2], by linarith [hU.1, hV.2]⟩

/-- **Quantitative Subspace Alignment Preservation:** under symmetric `M` with spectral gap
`gap > 0` and perturbation `2 * ‖E‖_F < gap`, any unit empirical winner `w` beating `uTop` retains
strictly positive signal-subspace energy `1 - 2 * ‖E‖_F / gap ≤ eucSqNorm wSig`. -/
theorem subspaceAlignmentPreserved {d : ℕ} {M E : Fin d → Fin d → ℝ}
    (hSym : IsSymmetricMat M) {uTop w wSig wPerp : Fin d → ℝ} {lamTop gap : ℝ}
    (hGap : 0 < gap) (hPerturb : 2 * frobNorm E < gap)
    (huUnit : eucSqNorm uTop = 1) (huTop : lamTop ≤ rayleighForm M uTop)
    (hSplit : SpectralSubspaceSplit M lamTop gap w wSig wPerp)
    (hEmpBeats : rayleighForm (matAdd M E) uTop ≤ rayleighForm (matAdd M E) w) :
    SubspaceAlignmentWitness M E uTop w wSig wPerp lamTop gap := by
  have hPU := abs_le.mp (rayleighFormPerturbAbsLe M E huUnit)
  have hPW := abs_le.mp (rayleighFormPerturbAbsLe M E hSplit.unitW)
  have hLower : lamTop - 2 * frobNorm E ≤ rayleighForm M w := by linarith [hPU.1, hPW.2]
  have hSigPerpOne : eucSqNorm wSig + eucSqNorm wPerp = 1 := by
    have hSum : eucSqNorm w = eucSqNorm wSig + eucSqNorm wPerp := by
      rw [hSplit.decomp, eucSqNormAdd, hSplit.orthVec]
      ring
    linarith [hSplit.unitW]
  have hRayleighSum : rayleighForm M w = rayleighForm M wSig + rayleighForm M wPerp := by
    rw [hSplit.decomp]
    exact rayleighFormAddVec hSym hSplit.orthOp
  have hUpper : rayleighForm M w ≤ lamTop - gap * eucSqNorm wPerp := by
    have hB1 := hSplit.sigBound
    have hB2 := hSplit.perpBound
    have hLin :
        lamTop * eucSqNorm wSig + (lamTop - gap) * eucSqNorm wPerp =
          lamTop * (eucSqNorm wSig + eucSqNorm wPerp) - gap * eucSqNorm wPerp := by ring
    rw [hSigPerpOne, mul_one] at hLin
    linarith
  have hGapMul : gap * eucSqNorm wPerp ≤ 2 * frobNorm E := by linarith
  have hPerpLe : eucSqNorm wPerp ≤ (2 * frobNorm E) / gap :=
    (le_div_iff₀ hGap).mpr (by linarith [mul_comm gap (eucSqNorm wPerp)])
  have hSigGe : 1 - (2 * frobNorm E) / gap ≤ eucSqNorm wSig := by linarith
  have hFracLt : (2 * frobNorm E) / gap < 1 := (div_lt_iff₀ hGap).mpr (by linarith)
  exact ⟨hGap, hPerturb, hPerpLe, hSigGe, by linarith, hLower⟩

/-- **Top-Eigenvector Alignment Corollary:** any empirical maximizer `w` retains squared inner
product `(eucDot uTop w) ^ 2 ≥ 1 - 2 * ‖E‖_F / gap > 0` with the true top eigenvector `uTop`. -/
theorem topEigenvectorAlignmentPreserved {d : ℕ} {M E : Fin d → Fin d → ℝ}
    (hSym : IsSymmetricMat M) {uTop w : Fin d → ℝ} {lamTop gap : ℝ}
    (hGap : 0 < gap) (hPerturb : 2 * frobNorm E < gap)
    (huUnit : eucSqNorm uTop = 1) (huEig : IsEigenvec M uTop lamTop)
    (hwUnit : eucSqNorm w = 1)
    (hComplementGap : ∀ v : Fin d → ℝ, eucDot uTop v = 0 →
      rayleighForm M v ≤ (lamTop - gap) * eucSqNorm v)
    (hEmpBeats : rayleighForm (matAdd M E) uTop ≤ rayleighForm (matAdd M E) w) :
    1 - (2 * frobNorm E) / gap ≤ (eucDot uTop w) ^ 2 ∧
    0 < (eucDot uTop w) ^ 2 := by
  let c := eucDot uTop w
  let wSig := c • uTop
  let wPerp := w - wSig
  have hDecomp : w = wSig + wPerp := by
    funext i
    simp [wPerp]
  have hDotPerp : eucDot uTop wPerp = 0 := by
    unfold wPerp wSig
    rw [eucDotSubRight, eucDotSmulRight]
    have hUU : eucDot uTop uTop = 1 := huUnit
    rw [hUU]
    ring
  have hOrthVec : eucDot wSig wPerp = 0 := by
    unfold wSig
    rw [eucDotSmulLeft, hDotPerp, mul_zero]
  have hOrthOp : quadForm M wSig wPerp = 0 := by
    unfold wSig
    rw [quadFormSmulLeft, quadFormSymm hSym uTop wPerp]
    unfold quadForm
    rw [huEig, eucDotSmulRight, eucDotComm wPerp uTop, hDotPerp, mul_zero, mul_zero]
  have hRayU : rayleighForm M uTop = lamTop := by
    unfold rayleighForm quadForm
    rw [huEig, eucDotSmulRight]
    have hUU : eucDot uTop uTop = 1 := huUnit
    rw [hUU, mul_one]
  have hSigBound : rayleighForm M wSig ≤ lamTop * eucSqNorm wSig := by
    unfold rayleighForm wSig
    rw [quadFormSmulLeft, quadFormSmulRight, eucSqNormSmul, huUnit]
    change c * (c * rayleighForm M uTop) ≤ lamTop * (c ^ 2 * 1)
    rw [hRayU]
    linarith [show c * (c * lamTop) = lamTop * (c ^ 2 * 1) by ring]
  have hWit := subspaceAlignmentPreserved hSym hGap hPerturb huUnit (le_of_eq hRayU.symm)
    ⟨hDecomp, hwUnit, hOrthVec, hOrthOp, hSigBound, hComplementGap wPerp hDotPerp⟩ hEmpBeats
  have hEqSq : eucSqNorm wSig = c ^ 2 := by
    unfold wSig
    rw [eucSqNormSmul, huUnit, mul_one]
  exact ⟨hEqSq ▸ hWit.sigEnergyGe, hEqSq ▸ hWit.sigEnergyPos⟩

/-- Empirical mean of `N` matrix perturbations. -/
noncomputable def avgMatrixErr {N d : ℕ} {Ω : Type*}
    (sampleErr : Fin N → Ω → Fin d → Fin d → ℝ) (ω : Ω) : Fin d → Fin d → ℝ :=
  fun a b => (1 / (N : ℝ)) * ∑ i : Fin N, sampleErr i ω a b

/-- **`1 / N` Empirical Frobenius Variance Decay:** for `N ≥ 1` uncorrelated matrix-valued samples
with `E[‖E_i‖_F²] ≤ sigmaSq`, the empirical mean satisfies `E[‖avgErr‖_F²] ≤ sigmaSq / N`. -/
theorem avgUncorrelatedFrobSqNormDecay {N d : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (hN : 0 < N)
    (sampleErr : Fin N → Ω → Fin d → Fin d → ℝ) (sigmaSq : ℝ)
    (hUncorr : ∀ i j : Fin N, i ≠ j →
      expectVal μ (fun ω => ∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b) = 0)
    (hVar : ∀ i : Fin N, expectVal μ (fun ω => frobSqNorm (sampleErr i ω)) ≤ sigmaSq) :
    expectVal μ (fun ω => frobSqNorm (avgMatrixErr sampleErr ω)) ≤ sigmaSq / (N : ℝ) := by
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let pairExp : Fin N → Fin N → ℝ := fun i j =>
    expectVal μ (fun ω => ∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b)
  have hPointwise : ∀ ω : Ω,
      frobSqNorm (avgMatrixErr sampleErr ω) =
        (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          (∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b) := by
    intro ω
    unfold frobSqNorm matRow eucSqNorm eucDot avgMatrixErr
    have hEntry : ∀ a b : Fin d,
        ((1 / (N : ℝ)) * ∑ i : Fin N, sampleErr i ω a b) *
          ((1 / (N : ℝ)) * ∑ j : Fin N, sampleErr j ω a b) =
          (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
            sampleErr i ω a b * sampleErr j ω a b := fun a b => by
      rw [show (1 / (N : ℝ)) * (∑ i : Fin N, sampleErr i ω a b) *
            ((1 / (N : ℝ)) * (∑ j : Fin N, sampleErr j ω a b)) =
            (1 / (N : ℝ) ^ 2) * ((∑ i : Fin N, sampleErr i ω a b) *
              (∑ j : Fin N, sampleErr j ω a b)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp only [hEntry]
    rw [Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum], ← Finset.mul_sum]
    congr 1
    have hSwapAB : ∀ a : Fin d,
        (∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N, sampleErr i ω a b * sampleErr j ω a b) =
          ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => hSwapAB a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hExpectEq :
      expectVal μ (fun ω => frobSqNorm (avgMatrixErr sampleErr ω)) =
        (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, pairExp i j := by
    unfold expectVal
    simp only [hPointwise]
    have hPull : ∀ ω : Ω,
        μ.w ω * ((1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          ∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b) =
          (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
            μ.w ω * ∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b := fun ω => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp only [hPull]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rfl
  have hDiagSum : (∑ i : Fin N, ∑ j : Fin N, pairExp i j) ≤ (N : ℝ) * sigmaSq := by
    have hRowLe : ∀ i : Fin N, (∑ j : Fin N, pairExp i j) ≤ sigmaSq := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => hUncorr i j hj.symm)
        (fun hi => absurd (Finset.mem_univ i) hi)]
      exact hVar i
    calc ∑ i : Fin N, ∑ j : Fin N, pairExp i j
        ≤ ∑ _i : Fin N, sigmaSq := Finset.sum_le_sum fun i _ => hRowLe i
      _ = (N : ℝ) * sigmaSq := by simp
  rw [hExpectEq]
  calc (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, pairExp i j
      ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * sigmaSq) :=
        mul_le_mul_of_nonneg_left hDiagSum (by positivity)
    _ = sigmaSq / (N : ℝ) := by field_simp [hNPos.ne']

/-- Critical Chebyshev sample count `N_crit(gap, δ) = 4 σ² / (δ * gap²)`. -/
noncomputable def nCritFrob (sigmaSq gap delta : ℝ) : ℝ :=
  (4 * sigmaSq) / (delta * gap ^ 2)

/-- Prop-witness bundling the Chebyshev `N_crit` tail bound and existence of an aligned sample. -/
structure ChebyshevNCritWitness {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : FinDist Ω) (errN : Ω → Fin d → Fin d → ℝ)
    (sigmaSq gap delta : ℝ) (N : ℕ) : Prop where
  nGeNCrit : nCritFrob sigmaSq gap delta ≤ (N : ℝ)
  chebyshevTailLeDelta : probOf μ (fun ω => gap / 2 ≤ frobNorm (errN ω)) ≤ delta
  goodRealizationExists : delta < 1 →
    ∃ ω : Ω, 0 < μ.w ω ∧ 2 * frobNorm (errN ω) < gap

/-- **Finite-Sample Chebyshev Concentration Floor (`finiteSampleChebyshevNCrit`):**
when `nCritFrob sigmaSq gap delta ≤ N` and `E[‖errN‖_F²] ≤ sigmaSq / N`, the event
`gap / 2 ≤ ‖errN‖_F` has probability at most `delta`, and for `delta < 1` at least one
positive-weight realization satisfies `2 * ‖errN ω‖_F < gap`. -/
theorem finiteSampleChebyshevNCrit {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : FinDist Ω) (errN : Ω → Fin d → Fin d → ℝ)
    {sigmaSq gap delta : ℝ} {N : ℕ}
    (hGap : 0 < gap) (hDelta : 0 < delta) (hN : 0 < N)
    (hVarBound : expectVal μ (fun ω => frobSqNorm (errN ω)) ≤ sigmaSq / (N : ℝ))
    (hSampleGe : nCritFrob sigmaSq gap delta ≤ (N : ℝ)) :
    ChebyshevNCritWitness μ errN sigmaSq gap delta N := by
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hThreshPos : 0 < gap ^ 2 / 4 := by positivity
  have hSub : ∀ ω : Ω, gap / 2 ≤ frobNorm (errN ω) → gap ^ 2 / 4 ≤ frobSqNorm (errN ω) := by
    intro ω hGe
    have hHalfNonneg : 0 ≤ gap / 2 := by positivity
    have hSq : (gap / 2) ^ 2 ≤ (frobNorm (errN ω)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hHalfNonneg hGe
    rw [frobNormSq] at hSq
    linarith [show (gap / 2) ^ 2 = gap ^ 2 / 4 by ring]
  have hProbMono := probOfMono μ hSub
  have hMarkov := markovFinDist μ (fun ω => frobSqNorm (errN ω))
    (fun ω => frobSqNormNonneg (errN ω)) hThreshPos
  have hDenPos : 0 < delta * gap ^ 2 := mul_pos hDelta (sq_pos_of_pos hGap)
  have hScaled : 4 * sigmaSq ≤ (N : ℝ) * (delta * gap ^ 2) := by
    unfold nCritFrob at hSampleGe
    exact (div_le_iff₀ hDenPos).mp hSampleGe
  have hTail : probOf μ (fun ω => gap / 2 ≤ frobNorm (errN ω)) ≤ delta := by
    have hDivBound : (sigmaSq / (N : ℝ)) / (gap ^ 2 / 4) ≤ delta := by
      have hEq : (sigmaSq / (N : ℝ)) / (gap ^ 2 / 4) = (4 * sigmaSq) / ((N : ℝ) * gap ^ 2) := by
        field_simp [hNPos.ne', hGap.ne']
      rw [hEq, div_le_iff₀ (mul_pos hNPos (sq_pos_of_pos hGap))]
      linarith [hScaled, show delta * ((N : ℝ) * gap ^ 2) = (N : ℝ) * (delta * gap ^ 2) by ring]
    exact hProbMono.trans (hMarkov.trans ((div_le_div_of_nonneg_right hVarBound hThreshPos.le).trans hDivBound))
  have hGood : delta < 1 → ∃ ω : Ω, 0 < μ.w ω ∧ 2 * frobNorm (errN ω) < gap := by
    intro hDeltaLt
    by_contra hNone
    have hAll : ∀ ω : Ω, 0 < μ.w ω → gap ≤ 2 * frobNorm (errN ω) := fun ω hw => by
      by_contra hLt
      exact hNone ⟨ω, hw, not_le.mp hLt⟩
    have hBad : probOf μ (fun ω => gap / 2 ≤ frobNorm (errN ω)) = 1 := by
      unfold probOf
      have hSumEq :
          (∑ ω : Ω, if gap / 2 ≤ frobNorm (errN ω) then μ.w ω else 0) = ∑ ω : Ω, μ.w ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hw : 0 < μ.w ω
        · rw [if_pos (by linarith [hAll ω hw])]
        · have hw0 : μ.w ω = 0 := le_antisymm (not_lt.mp hw) (μ.nonneg ω)
          split_ifs
          · rfl
          · exact hw0.symm
      rw [hSumEq, μ.sumEqOne]
    linarith
  exact ⟨hSampleGe, hTail, hGood⟩

/-- Population `2 × 2` symmetric operator `diag(1, 0)` with top eigenvalue `1` and gap `1`. -/
def popDiagOp2 : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0

/-- Subthreshold perturbation `diag(-3 / 5, 4 / 5)` with exact Frobenius norm `1`. -/
noncomputable def noisePerturbOp2 : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then -(3 / 5 : ℝ)
    else if i.1 = 1 ∧ j.1 = 1 then (4 / 5 : ℝ)
    else 0

/-- Standard basis vector `e₀ = (1, 0)` in `ℝ²`. -/
def basis2Zero : Fin 2 → ℝ := fun i => if i.1 = 0 then 1 else 0

/-- Standard basis vector `e₁ = (0, 1)` in `ℝ²`. -/
def basis2One : Fin 2 → ℝ := fun i => if i.1 = 1 then 1 else 0

/-- Signed realization of `noisePerturbOp2` under `Divergences.fairBool`. -/
noncomputable def subthresholdSampleNoise (b : Bool) : Fin 2 → Fin 2 → ℝ :=
  if b then noisePerturbOp2 else fun i j => -noisePerturbOp2 i j

/-- Witness certifying subthreshold sample count (`N = 1 < 16`), half-gap breach, failure
probability `> 1 / 4`, and complete inversion of the empirical top eigendirection `e₀ → e₁`. -/
structure SubthresholdInversionWitness : Prop where
  popSymmetric : IsSymmetricMat popDiagOp2
  popGapOne : rayleighForm popDiagOp2 basis2Zero = 1 ∧ rayleighForm popDiagOp2 basis2One = 0
  sampleBelowNCrit : (1 : ℝ) < nCritFrob 1 1 (1 / 4)
  noiseFrobEqOne : frobNorm noisePerturbOp2 = 1
  breachesHalfGap : (1 : ℝ) ≤ 2 * frobNorm noisePerturbOp2
  failureProbExceedsDelta :
    (1 / 4 : ℝ) < probOf fairBool (fun b => (1 / 2 : ℝ) ≤ frobNorm (subthresholdSampleNoise b))
  empiricalTopInverted :
    rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2Zero <
      rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2One
  invertedEigenvectorOrth :
    IsEigenvec (matAdd popDiagOp2 noisePerturbOp2) basis2One (4 / 5 : ℝ) ∧
    eucDot basis2Zero basis2One = 0

/-- **Explicit Subthreshold Countermodel:** at `N = 1 < nCritFrob 1 1 (1 / 4) = 16`, symmetric
noise `diag(-3 / 5, 4 / 5)` has exact Frobenius norm `1` and strictly inverts the leading
eigendirection from `e₀` (`2 / 5`) to orthogonal `e₁` (`4 / 5`). -/
theorem subthresholdSampleNoiseInvertsTopEigendirection : SubthresholdInversionWitness := by
  have hPopSym : IsSymmetricMat popDiagOp2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [popDiagOp2]
  have hPop0 : rayleighForm popDiagOp2 basis2Zero = 1 := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, popDiagOp2, basis2Zero]
  have hPop1 : rayleighForm popDiagOp2 basis2One = 0 := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, popDiagOp2, basis2One, Fin.sum_univ_two]
  have hNCrit : (1 : ℝ) < nCritFrob 1 1 (1 / 4) := by
    unfold nCritFrob
    norm_num
  have hNoiseSq : frobSqNorm noisePerturbOp2 = 1 := by
    simp [frobSqNorm, matRow, eucSqNorm, eucDot, noisePerturbOp2, Fin.sum_univ_two]
    norm_num
  have hNoiseNorm : frobNorm noisePerturbOp2 = 1 := by
    unfold frobNorm
    rw [hNoiseSq, Real.sqrt_one]
  have hNegNoiseNorm : frobNorm (fun i j => -noisePerturbOp2 i j) = 1 := by
    have hNegSq : frobSqNorm (fun i j => -noisePerturbOp2 i j) = 1 := by
      simp [frobSqNorm, matRow, eucSqNorm, eucDot, noisePerturbOp2, Fin.sum_univ_two]
      norm_num
    unfold frobNorm
    rw [hNegSq, Real.sqrt_one]
  have hFailProb :
      (1 / 4 : ℝ) < probOf fairBool (fun b => (1 / 2 : ℝ) ≤ frobNorm (subthresholdSampleNoise b)) := by
    unfold probOf
    rw [Fintype.sum_bool]
    have hT : (1 / 2 : ℝ) ≤ frobNorm (subthresholdSampleNoise true) := by
      simp [subthresholdSampleNoise, hNoiseNorm]
      norm_num
    have hF : (1 / 2 : ℝ) ≤ frobNorm (subthresholdSampleNoise false) := by
      simp [subthresholdSampleNoise, hNegNoiseNorm]
      norm_num
    dsimp only
    rw [if_pos hT, if_pos hF]
    simp [fairBool]
    norm_num
  have hEmp0 : rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2Zero = (2 / 5 : ℝ) := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, matAdd, popDiagOp2, noisePerturbOp2,
      basis2Zero]
    norm_num
  have hEmp1 : rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2One = (4 / 5 : ℝ) := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, matAdd, popDiagOp2, noisePerturbOp2,
      basis2One, Fin.sum_univ_two]
  have hEig1 : IsEigenvec (matAdd popDiagOp2 noisePerturbOp2) basis2One (4 / 5 : ℝ) := by
    unfold IsEigenvec
    funext i
    fin_cases i <;>
      simp [matVec, matRow, eucDot, matAdd, popDiagOp2, noisePerturbOp2, basis2One,
        Fin.sum_univ_two]
  have hOrth01 : eucDot basis2Zero basis2One = 0 := by
    simp [eucDot, basis2Zero, basis2One, Fin.sum_univ_two]
  exact ⟨hPopSym, ⟨hPop0, hPop1⟩, hNCrit, hNoiseNorm, by rw [hNoiseNorm]; norm_num,
    hFailProb, by rw [hEmp0, hEmp1]; norm_num, ⟨hEig1, hOrth01⟩⟩

/-! ## 4. Honest Ladder Ceiling Walls: Degree-3 Blindness, Degree-`d` Le Cam, & Drift Wall -/

/-- **Order-2 Stein Blindness for Odd Interactions:** every odd observable `h (-x) = -h x`
vanishes identically in the entire 2nd-order Stein tensor `secondOrderStein L h = 0`. -/
theorem oddInteractionSecondOrderSteinBlind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ)
    (hOdd : ∀ x : Fin d → ℝ, h (-x) = -h x) :
    secondOrderStein L h = 0 := by
  funext i j
  refine expectScalarEqZeroOfOdd L
    (fun x => h x * (x i * x j - if i = j then 1 else 0)) fun x => ?_
  dsimp only
  rw [hOdd x, Pi.neg_apply, Pi.neg_apply]
  ring

theorem cubicInteractionOdd {d : ℕ} (γ₃ : ℝ) (u₁ u₂ u₃ x : Fin d → ℝ) :
    cubicInteraction γ₃ u₁ u₂ u₃ (-x) = -cubicInteraction γ₃ u₁ u₂ u₃ x := by
  unfold cubicInteraction
  rw [eucDotNegRight, eucDotNegRight, eucDotNegRight]
  ring

/-- **Degree-3 Odd-Polynomial 2nd-Order Spectral Wall:** for ANY sign-symmetric law `L`, any
`γ₃`, and any directions `u₁, u₂, u₃`, the 3-way cubic interaction has identically zero 2nd-order
Stein tensor and zero Frobenius energy. -/
theorem cubicSecondOrderSteinBlind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (γ₃ : ℝ) (u₁ u₂ u₃ : Fin d → ℝ) :
    secondOrderStein L (cubicInteraction γ₃ u₁ u₂ u₃) = 0 ∧
    frobSqNorm (secondOrderStein L (cubicInteraction γ₃ u₁ u₂ u₃)) = 0 := by
  have hZero := oddInteractionSecondOrderSteinBlind L (cubicInteraction γ₃ u₁ u₂ u₃)
    (cubicInteractionOdd γ₃ u₁ u₂ u₃)
  refine ⟨hZero, ?_⟩
  rw [hZero]
  simp [frobSqNorm, matRow, eucSqNorm, eucDot]

theorem bitSignNot (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]

/-- 8-point uniform 3D Rademacher sample indexed by `Bool × (Bool × Bool)`. -/
def rademacher3Sample (ω : Bool × (Bool × Bool)) : Fin 3 → ℝ :=
  fun i => match i.1 with
    | 0 => bitSign ω.1
    | 1 => bitSign ω.2.1
    | _ => bitSign ω.2.2

/-- Exact 8-point sign-symmetric 3D Rademacher law (`weight = 1 / 8`). -/
noncomputable def rademacher3Law : SymmetricLaw (Bool × (Bool × Bool)) 3 where
  sample := rademacher3Sample
  weight := fun _ => (1 / 8 : ℝ)
  inv := fun ω => (!ω.1, (!ω.2.1, !ω.2.2))
  weightNonneg := fun _ => by norm_num
  weightSum := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  invInvol := fun ω => by
    rcases ω with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  weightInv := fun _ => rfl
  sampleInv := fun ω => by
    funext i
    fin_cases i <;> simp [rademacher3Sample, bitSignNot]

/-- Standard basis vector `e₀ = (1, 0, 0)` in `ℝ³`. -/
def basis3Zero : Fin 3 → ℝ := fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 0

/-- Standard basis vector `e₁ = (0, 1, 0)` in `ℝ³`. -/
def basis3One : Fin 3 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 1 | _ => 0

/-- Standard basis vector `e₂ = (0, 0, 1)` in `ℝ³` (benign nuisance / 3rd cubic axis). -/
def basis3Two : Fin 3 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 0 | _ => 1

/-- Order-2 spectral detection predicate: fires iff squared Frobenius Stein energy reaches `τ`. -/
def order2DetectionTriggers {d : ℕ} (τ : ℝ) (M : Fin d → Fin d → ℝ) : Prop :=
  τ ≤ frobSqNorm M

/-- **Concrete 8-Point 3D Rademacher Separation & Degree-3 Wall:** simultaneously proves:
1. Bilinear interaction (`γ > 0`): 1st-order mean vanishes, 2nd-order Stein recovers
   `steinRank2Op γ w₊ w₋` with Frobenius energy `2 * γ ^ 2 > 0`, and nuisance axis `e₂` lies in
   the exact `0`-eigenspace.
2. 3-way cubic interaction (`γ₃`): BOTH 1st-order mean AND 2nd-order Stein tensor vanish,
   blocking order-2 detection for every `τ > 0`.
3. Zero nuisance interaction (`h = 0`): 2nd-order Stein vanishes and blocks false detection. -/
theorem rademacher3SeparationAndDegree3Wall {γ γ₃ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    (firstOrderMean rademacher3Law (bilinearInteraction γ basis3Zero basis3One) = 0 ∧
     secondOrderStein rademacher3Law (bilinearInteraction γ basis3Zero basis3One) =
       steinRank2Op γ (wPlusOf basis3Zero basis3One) (wMinusOf basis3Zero basis3One) ∧
     frobSqNorm (secondOrderStein rademacher3Law (bilinearInteraction γ basis3Zero basis3One)) =
       2 * γ ^ 2 ∧
     matVec (secondOrderStein rademacher3Law (bilinearInteraction γ basis3Zero basis3One))
       basis3Two = 0) ∧
    (firstOrderMean rademacher3Law (cubicInteraction γ₃ basis3Zero basis3One basis3Two) = 0 ∧
     secondOrderStein rademacher3Law (cubicInteraction γ₃ basis3Zero basis3One basis3Two) = 0 ∧
     ¬ order2DetectionTriggers τ
       (secondOrderStein rademacher3Law (cubicInteraction γ₃ basis3Zero basis3One basis3Two))) ∧
    (secondOrderStein rademacher3Law (fun _ => (0 : ℝ)) = 0 ∧
     ¬ order2DetectionTriggers τ (secondOrderStein rademacher3Law (fun _ => (0 : ℝ)))) := by
  have hE0 : eucSqNorm basis3Zero = 1 := by
    simp [eucSqNorm, eucDot, basis3Zero, Fin.sum_univ_three]
  have hE1 : eucSqNorm basis3One = 1 := by
    simp [eucSqNorm, eucDot, basis3One, Fin.sum_univ_three]
  have hE01 : eucDot basis3Zero basis3One = 0 := by
    simp [eucDot, basis3Zero, basis3One, Fin.sum_univ_three]
  have hW := wPlusMinusOrthonormal hE0 hE1 hE01
  have hSteinEq :
      secondOrderStein rademacher3Law (bilinearInteraction γ basis3Zero basis3One) =
        steinRank2Op γ (wPlusOf basis3Zero basis3One) (wMinusOf basis3Zero basis3One) := by
    rw [steinRank2OpEqBilinearSymm]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondOrderStein, expectScalar, rademacher3Law, bilinearInteraction,
        eucDot, basis3Zero, basis3One, rademacher3Sample, bitSign,
        Fin.sum_univ_three, Fintype.sum_prod_type] <;> ring
  have hNuisOrthP : eucDot (wPlusOf basis3Zero basis3One) basis3Two = 0 := by
    unfold wPlusOf
    rw [eucDotSmulLeft, eucDotAddLeft]
    simp [eucDot, basis3Zero, basis3One, basis3Two, Fin.sum_univ_three]
  have hNuisOrthM : eucDot (wMinusOf basis3Zero basis3One) basis3Two = 0 := by
    unfold wMinusOf
    rw [eucDotSmulLeft, eucDotSubLeft]
    simp [eucDot, basis3Zero, basis3One, basis3Two, Fin.sum_univ_three]
  have hSpec := steinRank2OpSpectralEigengap hγ hW.1 hW.2.1 hW.2.2
  have hCubicMean :
      firstOrderMean rademacher3Law (cubicInteraction γ₃ basis3Zero basis3One basis3Two) = 0 := by
    funext i
    fin_cases i <;>
      simp [firstOrderMean, expectScalar, rademacher3Law, cubicInteraction,
        eucDot, basis3Zero, basis3One, basis3Two, rademacher3Sample, bitSign,
        Fin.sum_univ_three, Fintype.sum_prod_type]
  have hCubicStein := cubicSecondOrderSteinBlind rademacher3Law γ₃ basis3Zero basis3One basis3Two
  have hBenignStein : secondOrderStein rademacher3Law (fun _ => (0 : ℝ)) = 0 := by
    funext i j
    simp [secondOrderStein, expectScalar]
  have hFrobZero : frobSqNorm (0 : Fin 3 → Fin 3 → ℝ) = 0 := by
    simp [frobSqNorm, matRow, eucSqNorm, eucDot]
  refine ⟨⟨bilinearFirstOrderBlind rademacher3Law γ basis3Zero basis3One,
      hSteinEq,
      by rw [hSteinEq, hSpec.2.2.2.1],
      by rw [hSteinEq]; exact hSpec.2.2.1 basis3Two hNuisOrthP hNuisOrthM⟩,
    ⟨hCubicMean, hCubicStein.1, fun hTrig => by
      unfold order2DetectionTriggers at hTrig
      rw [hCubicStein.2] at hTrig
      linarith⟩,
    ⟨hBenignStein, fun hTrig => by
      unfold order2DetectionTriggers at hTrig
      rw [hBenignStein, hFrobZero] at hTrig
      linarith⟩⟩

/-! ### 4.2 General Degree-`d` Hypercube Walsh Floor & Quantitative Le Cam Sample Lower Bound -/

/-- Toggle coordinate `i` of a Boolean hypercube vector `x : Fin d → Bool`. -/
def toggleBit {d : ℕ} (i : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x i (!x i)

theorem toggleBitInvolutive {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    toggleBit i (toggleBit i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [toggleBit]
  · simp [toggleBit, hj]

theorem toggleBitNeSelf {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    toggleBit i x ≠ x := by
  intro h
  have hi := congrFun h i
  simp only [toggleBit, Function.update_self] at hi
  cases hx : x i <;> rw [hx] at hi <;> cases hi

theorem walshParityToggleMem {d : ℕ} {S : Finset (Fin d)} {i₀ : Fin d} (hi₀ : i₀ ∈ S)
    (x : Fin d → Bool) :
    walshParity S (toggleBit i₀ x) = -walshParity S x := by
  unfold walshParity
  rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
  have hHead : bitSign (toggleBit i₀ x i₀) = -bitSign (x i₀) := by
    simp [toggleBit, bitSignNot]
  have hTail : ∏ j ∈ S.erase i₀, bitSign (toggleBit i₀ x j) = ∏ j ∈ S.erase i₀, bitSign (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [toggleBit, Finset.ne_of_mem_erase hj]
  rw [hHead, hTail]
  ring

/-- Linear combination of Walsh characters over a set `lowDeg` of coordinate subsets. -/
def walshPoly {d : ℕ} (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ)
    (x : Fin d → Bool) : ℝ :=
  ∑ S ∈ lowDeg, c S * walshParity S x

/-- Every degree-`< d` Walsh polynomial has zero correlation with full `d`-way parity and incurs
unnormalized `L²` error at least `2 ^ d`, derived directly from
`Dao.Analysis.Probability.Divergences.lowDegreeZeroCorrelation`. -/
theorem lowDegreeWalshParityOrthAndL2Floor {d : ℕ}
    (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ)
    (hLow : ∀ S ∈ lowDeg, S.card < d) :
    (∑ x : Fin d → Bool, walshParity Finset.univ x * walshPoly lowDeg c x = 0) ∧
    (2 : ℝ) ^ d ≤ ∑ x : Fin d → Bool, (walshParity Finset.univ x - walshPoly lowDeg c x) ^ 2 := by
  have hCardUniv : (Finset.univ : Finset (Fin d)).card = d := by
    rw [Finset.card_univ, Fintype.card_fin]
  let cExt : Finset (Fin d) → ℝ := fun S => if S ∈ lowDeg then c S else 0
  have hBase := lowDegreeZeroCorrelation (n := d) (k := d) Finset.univ hCardUniv cExt
  have hPolyEq : ∀ x : Fin d → Bool,
      walshPoly lowDeg c x =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card < d),
          cExt T * walshParity T x := by
    intro x
    unfold walshPoly
    symm
    rw [← Finset.sum_subset (s₁ := lowDeg)
      (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ S, hLow S hS⟩)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      simp [cExt, hS]
    · intro S _ hNot
      simp [cExt, hNot]
  have h2Pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hOrth : ∑ x : Fin d → Bool, walshParity Finset.univ x * walshPoly lowDeg c x = 0 := by
    have hMean := hBase.2.1
    unfold boolMean at hMean
    have hZeroSum :
        ∑ x : Fin d → Bool,
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card < d),
            cExt T * walshParity T x) * walshParity Finset.univ x = 0 :=
      (mul_eq_zero.mp hMean).resolve_left (div_ne_zero one_ne_zero h2Pos.ne')
    rw [← hZeroSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPolyEq x, mul_comm]
  have hL2 : (2 : ℝ) ^ d ≤
      ∑ x : Fin d → Bool, (walshParity Finset.univ x - walshPoly lowDeg c x) ^ 2 := by
    have hMse := hBase.2.2.2
    unfold boolMean at hMse
    have hMul := mul_le_mul_of_nonneg_left hMse h2Pos.le
    have hCancel : (2 : ℝ) ^ d * (1 / (2 : ℝ) ^ d *
        ∑ x : Fin d → Bool,
          ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => T.card < d),
            cExt T * walshParity T x) - walshParity Finset.univ x) ^ 2) =
        ∑ x : Fin d → Bool, (walshParity Finset.univ x - walshPoly lowDeg c x) ^ 2 := by
      rw [← mul_assoc, mul_one_div_cancel h2Pos.ne', one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hPolyEq x]
      ring
    linarith [hMul, hCancel]
  exact ⟨hOrth, hL2⟩

/-- Pigeonhole pair omission: any sample `obs` of cardinality `< 2 ^ (d - 1)` (`1 ≤ d`) omits a
toggled pair `(x₀, toggleBit i₀ x₀)`. -/
theorem missingPairOfCardLtHalf {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (hCard : obs.card < 2 ^ (d - 1)) :
    ∃ x₀ : Fin d → Bool, ∃ i₀ : Fin d, x₀ ∉ obs ∧ toggleBit i₀ x₀ ∉ obs := by
  let i₀ : Fin d := ⟨0, hd⟩
  let covered : Finset (Fin d → Bool) := obs ∪ obs.image (toggleBit i₀)
  have hCovLe : covered.card ≤ 2 * obs.card := by
    calc covered.card
        ≤ obs.card + (obs.image (toggleBit i₀)).card := Finset.card_union_le _ _
      _ ≤ obs.card + obs.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * obs.card := by omega
  have hPow : 2 * 2 ^ (d - 1) = 2 ^ d := by
    cases d with
    | zero => omega
    | succ m =>
      change 2 * 2 ^ m = 2 ^ (m + 1)
      ring
  have hLt : covered.card < (Finset.univ : Finset (Fin d → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← hPow]
    omega
  have hEx : ∃ x₀ : Fin d → Bool, x₀ ∉ covered := by
    by_contra hAll
    push Not at hAll
    have hGe := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (Fin d → Bool))) => hAll x)
    omega
  obtain ⟨x₀, hx₀⟩ := hEx
  have hx0NotObs : x₀ ∉ obs := fun h => hx₀ (Finset.mem_union_left _ h)
  have hTogNotObs : toggleBit i₀ x₀ ∉ obs := by
    intro hMem
    exact hx₀ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨toggleBit i₀ x₀, hMem, toggleBitInvolutive i₀ x₀⟩))
  exact ⟨x₀, i₀, hx0NotObs, hTogNotObs⟩

/-- Balanced sign-flipped parity rival reversing `walshParity Finset.univ` on
`{x₀, toggleBit i₀ x₀}`. -/
noncomputable def flippedParity {d : ℕ} (x₀ : Fin d → Bool) (i₀ : Fin d)
    (x : Fin d → Bool) : ℝ :=
  if x = x₀ ∨ x = toggleBit i₀ x₀ then -walshParity Finset.univ x else walshParity Finset.univ x

/-- Witness for a balanced `±1` rival matching `walshParity Finset.univ` on `obs` yet disagreeing
outside `obs`. -/
structure UndersampledParityFlip {d : ℕ} (obs : Finset (Fin d → Bool))
    (h₂ : (Fin d → Bool) → ℝ) : Prop where
  matchesObserved : ∀ x ∈ obs, h₂ x = walshParity Finset.univ x
  bipolarValued : ∀ x : Fin d → Bool, h₂ x = 1 ∨ h₂ x = -1
  zeroMean : ∑ x : Fin d → Bool, h₂ x = 0
  disagreesUnobserved : ∃ x₀ : Fin d → Bool, h₂ x₀ ≠ walshParity Finset.univ x₀

/-- Whenever `obs` misses a toggled pair `(x₀, toggleBit i₀ x₀)`, `flippedParity x₀ i₀` is a
balanced `±1` function agreeing identically with `walshParity Finset.univ` on `obs` and flipping
sign on `{x₀, toggleBit i₀ x₀}`. -/
theorem undersampledParityConsistentSignFlip {d : ℕ}
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggleBit i₀ x₀ ∉ obs) :
    UndersampledParityFlip obs (flippedParity x₀ i₀) := by
  have hMatch : ∀ x ∈ obs, flippedParity x₀ i₀ x = walshParity Finset.univ x := by
    intro x hx
    unfold flippedParity
    have hne1 : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
    have hne2 : x ≠ toggleBit i₀ x₀ := fun h => hTog (h ▸ hx)
    rw [if_neg (not_or.mpr ⟨hne1, hne2⟩)]
  have hBipolar : ∀ x : Fin d → Bool,
      flippedParity x₀ i₀ x = 1 ∨ flippedParity x₀ i₀ x = -1 := by
    intro x
    unfold flippedParity
    rcases walshParityEqOneOrNegOne Finset.univ x with h1 | hm1
    · split_ifs
      · right; rw [h1]
      · left; exact h1
    · split_ifs
      · left; rw [hm1]; norm_num
      · right; exact hm1
  have hNePair : x₀ ≠ toggleBit i₀ x₀ := (toggleBitNeSelf i₀ x₀).symm
  have hDecomp : ∀ x : Fin d → Bool,
      flippedParity x₀ i₀ x =
        walshParity Finset.univ x -
          (if x = x₀ then 2 * walshParity Finset.univ x₀ else 0) -
          (if x = toggleBit i₀ x₀ then 2 * walshParity Finset.univ (toggleBit i₀ x₀) else 0) := by
    intro x
    unfold flippedParity
    by_cases h1 : x = x₀
    · subst h1
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hNePair]
      ring
    · by_cases h2 : x = toggleBit i₀ x₀
      · subst h2
        rw [if_pos (Or.inr rfl), if_neg h1, if_pos rfl]
        ring
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]
        ring
  have hUnivSum : ∑ x : Fin d → Bool, walshParity Finset.univ x = 0 := by
    have hNe : (Finset.univ : Finset (Fin d)) ≠ ∅ := by
      intro hEq
      exact Finset.notMem_empty i₀ (hEq ▸ Finset.mem_univ i₀)
    have hOrth := walshParityOrthogonal (n := d) Finset.univ ∅
    rw [if_neg hNe] at hOrth
    simpa [walshParity] using hOrth
  have hSumZero : ∑ x : Fin d → Bool, flippedParity x₀ i₀ x = 0 := by
    rw [Finset.sum_congr rfl fun x _ => hDecomp x, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hUnivSum]
    rw [Finset.sum_ite_eq' Finset.univ x₀, if_pos (Finset.mem_univ x₀)]
    rw [Finset.sum_ite_eq' Finset.univ (toggleBit i₀ x₀),
      if_pos (Finset.mem_univ (toggleBit i₀ x₀))]
    rw [walshParityToggleMem (Finset.mem_univ i₀) x₀]
    ring
  have hDisagree : ∃ x : Fin d → Bool, flippedParity x₀ i₀ x ≠ walshParity Finset.univ x := by
    refine ⟨x₀, ?_⟩
    unfold flippedParity
    rw [if_pos (Or.inl rfl)]
    rcases walshParityEqOneOrNegOne Finset.univ x₀ with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  exact ⟨hMatch, hBipolar, hSumZero, hDisagree⟩

/-- **Pinsker Discrepancy (`twoMulTvDistLeSqrtTwoKl`):**
direct corollary of `Dao.Analysis.Probability.Recovery.pinsker`:
`2 * tvDist P Q ≤ √(2 * klDiv P Q)`. -/
theorem twoMulTvDistLeSqrtTwoKl {Ω : Type*} [Fintype Ω]
    (P Q : FinDist Ω) (hAC : AbsCont P Q) :
    2 * tvDist P Q ≤ Real.sqrt (2 * klDiv P Q) := by
  have hPin := pinsker P Q hAC
  have hSq : (2 * tvDist P Q) ^ 2 ≤ 2 * klDiv P Q := by nlinarith
  have hNN : 0 ≤ 2 * tvDist P Q := mul_nonneg (by norm_num) (tvDistNonneg P Q)
  have hSqrt := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq hNN] at hSqrt

/-- Independent `N`-fold product distribution on `Fin N → Ω` over `Divergences.FinDist`. -/
noncomputable def iidFinDist {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) (N : ℕ) : FinDist (Fin N → Ω) where
  w x := ∏ i : Fin N, P.w (x i)
  nonneg x := Finset.prod_nonneg fun i _ => P.nonneg (x i)
  sumEqOne := by
    change ∑ x : Fin N → Ω, ∏ i : Fin N, P.w (x i) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) => P.w ω)]
    exact Finset.prod_eq_one fun _ _ => P.sumEqOne

/-- Equivalence splitting `Ω × (Fin N → Ω)` and `Fin (N + 1) → Ω`. -/
def piConsEquiv (Ω : Type*) (N : ℕ) : Ω × (Fin N → Ω) ≃ (Fin (N + 1) → Ω) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem iidAbsCont {Ω : Type*} [Fintype Ω] {P Q : FinDist Ω} (hAC : AbsCont P Q) (N : ℕ) :
    AbsCont (iidFinDist P N) (iidFinDist Q N) := by
  intro x hzero
  unfold iidFinDist at hzero ⊢
  dsimp only at hzero ⊢
  rw [Finset.prod_eq_zero_iff] at hzero
  obtain ⟨i, _, hi⟩ := hzero
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hAC (x i) hi)

/-- Exact `N`-sample KL additivity: `klDiv (P^⊗N) (Q^⊗N) = N * klDiv P Q`. -/
theorem iidKlDivEqMul {Ω : Type*} [Fintype Ω]
    (P Q : FinDist Ω) (hAC : AbsCont P Q) :
    ∀ N : ℕ, klDiv (iidFinDist P N) (iidFinDist Q N) = (N : ℝ) * klDiv P Q
  | 0 => by
    unfold klDiv klDivFinset iidFinDist
    simp
  | N + 1 => by
    unfold klDiv klDivFinset
    rw [← Equiv.sum_comp (piConsEquiv Ω N), Fintype.sum_prod_type]
    have hTerm : ∀ (ω : Ω) (x : Fin N → Ω),
        (iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x)) *
          (Real.log ((iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x))) -
            Real.log ((iidFinDist Q (N + 1)).w (piConsEquiv Ω N (ω, x)))) =
        (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x +
          P.w ω * ((iidFinDist P N).w x *
            (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x))) := by
      intro ω x
      have hP : (iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x)) = P.w ω * (iidFinDist P N).w x := by
        simp [iidFinDist, piConsEquiv, Fin.prod_univ_succ]
      have hQ : (iidFinDist Q (N + 1)).w (piConsEquiv Ω N (ω, x)) = Q.w ω * (iidFinDist Q N).w x := by
        simp [iidFinDist, piConsEquiv, Fin.prod_univ_succ]
      rw [hP, hQ]
      by_cases hP0 : P.w ω = 0
      · simp [hP0]
      · by_cases hPN0 : (iidFinDist P N).w x = 0
        · simp [hPN0]
        · have hQ0 : Q.w ω ≠ 0 := fun h => hP0 (hAC ω h)
          have hQN0 : (iidFinDist Q N).w x ≠ 0 := fun h => hPN0 (iidAbsCont hAC N x h)
          rw [Real.log_mul hP0 hPN0, Real.log_mul hQ0 hQN0]
          ring
    calc ∑ ω : Ω, ∑ x : Fin N → Ω,
          (iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x)) *
            (Real.log ((iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x))) -
              Real.log ((iidFinDist Q (N + 1)).w (piConsEquiv Ω N (ω, x))))
        = (∑ ω : Ω, ∑ x : Fin N → Ω,
              (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x) +
            ∑ ω : Ω, ∑ x : Fin N → Ω,
              P.w ω * ((iidFinDist P N).w x *
                (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => hTerm ω x
      _ = klDiv P Q + klDiv (iidFinDist P N) (iidFinDist Q N) := by
          have hLeft :
              (∑ ω : Ω, ∑ x : Fin N → Ω,
                (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x) =
              klDiv P Q := by
            calc ∑ ω : Ω, ∑ x : Fin N → Ω,
                    (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x
                = ∑ ω : Ω, (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) *
                    (∑ x : Fin N → Ω, (iidFinDist P N).w x) :=
                  Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
              _ = klDiv P Q := by
                  simp [klDiv, klDivFinset, (iidFinDist P N).sumEqOne]
          have hRight :
              (∑ ω : Ω, ∑ x : Fin N → Ω,
                P.w ω * ((iidFinDist P N).w x *
                  (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x)))) =
              klDiv (iidFinDist P N) (iidFinDist Q N) := by
            calc ∑ ω : Ω, ∑ x : Fin N → Ω,
                    P.w ω * ((iidFinDist P N).w x *
                      (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x)))
                = (∑ ω : Ω, P.w ω) * klDiv (iidFinDist P N) (iidFinDist Q N) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [← Finset.mul_sum]
                  rfl
              _ = klDiv (iidFinDist P N) (iidFinDist Q N) := by rw [P.sumEqOne, one_mul]
          rw [hLeft, hRight]
      _ = ((N + 1 : ℕ) : ℝ) * klDiv P Q := by
          rw [iidKlDivEqMul P Q hAC N]
          push_cast
          ring

/-- Two-point Le Cam TV error floor: every Boolean classifier incurs error sum `≥ 1 - tvDist P Q`. -/
theorem lecamTwoPointTvFloor {Ω : Type*} [Fintype Ω]
    (P Q : FinDist Ω) (dec : Ω → Bool) :
    1 - tvDist P Q ≤
      (∑ ω : Ω, if dec ω = false then P.w ω else 0) +
      (∑ ω : Ω, if dec ω = true then Q.w ω else 0) := by
  let A : ℝ := ∑ ω : Ω, if dec ω = true then P.w ω - Q.w ω else 0
  have hSumZero : (∑ ω : Ω, (P.w ω - Q.w ω)) = 0 := by
    rw [Finset.sum_sub_distrib, P.sumEqOne, Q.sumEqOne, sub_self]
  have hCompl : (∑ ω : Ω, if dec ω = false then P.w ω - Q.w ω else 0) = -A := by
    have hSplit :
        (∑ ω : Ω, if dec ω = true then P.w ω - Q.w ω else 0) +
        (∑ ω : Ω, if dec ω = false then P.w ω - Q.w ω else 0) =
        ∑ ω : Ω, (P.w ω - Q.w ω) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by cases dec ω <;> simp
    linarith
  have hDouble : 2 * A ≤ 2 * tvDist P Q := by
    have hSigned :
        2 * A = ∑ ω : Ω, (if dec ω = true then P.w ω - Q.w ω else Q.w ω - P.w ω) := by
      have hSub :
          (∑ ω : Ω, if dec ω = true then P.w ω - Q.w ω else 0) -
          (∑ ω : Ω, if dec ω = false then P.w ω - Q.w ω else 0) = 2 * A := by linarith
      rw [← hSub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by cases dec ω <;> simp
    rw [hSigned]
    unfold tvDist
    have hTwoTv : 2 * ((1 / 2 : ℝ) * ∑ ω : Ω, |P.w ω - Q.w ω|) = ∑ ω : Ω, |P.w ω - Q.w ω| := by
      ring
    rw [hTwoTv]
    refine Finset.sum_le_sum fun ω _ => ?_
    cases dec ω
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← abs_sub_comm]
      exact le_abs_self _
    · simp only [↓reduceIte]
      exact le_abs_self _
  have hErrId :
      (∑ ω : Ω, if dec ω = false then P.w ω else 0) +
      (∑ ω : Ω, if dec ω = true then Q.w ω else 0) = 1 - A := by
    have hPsplit :
        (∑ ω : Ω, if dec ω = true then P.w ω else 0) +
        (∑ ω : Ω, if dec ω = false then P.w ω else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ ω : Ω, ((if dec ω = true then P.w ω else 0) + (if dec ω = false then P.w ω else 0))
          = ∑ ω : Ω, P.w ω := Finset.sum_congr rfl fun ω _ => by cases dec ω <;> simp
        _ = 1 := P.sumEqOne
    have hAeq :
        A = (∑ ω : Ω, if dec ω = true then P.w ω else 0) -
            (∑ ω : Ω, if dec ω = true then Q.w ω else 0) := by
      dsimp only [A]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by cases dec ω <;> simp
    linarith
  linarith

/-- Quantitative Le Cam two-point TV/KL discrepancy bound over `N` i.i.d. draws. -/
theorem lecamTwoPointPinskerBound {Ω : Type*} [Fintype Ω]
    (P Q : FinDist Ω) (hAC : AbsCont P Q) (N : ℕ) (dec : (Fin N → Ω) → Bool) :
    2 * tvDist (iidFinDist P N) (iidFinDist Q N) ≤ Real.sqrt (2 * ((N : ℝ) * klDiv P Q)) ∧
    1 - (1 / 2 : ℝ) * Real.sqrt (2 * ((N : ℝ) * klDiv P Q)) ≤
      (∑ x : Fin N → Ω, if dec x = false then (iidFinDist P N).w x else 0) +
      (∑ x : Fin N → Ω, if dec x = true then (iidFinDist Q N).w x else 0) := by
  have hPin := twoMulTvDistLeSqrtTwoKl (iidFinDist P N) (iidFinDist Q N) (iidAbsCont hAC N)
  rw [iidKlDivEqMul P Q hAC N] at hPin
  have hTV := lecamTwoPointTvFloor (iidFinDist P N) (iidFinDist Q N) dec
  exact ⟨hPin, by linarith⟩

/-- **Le Cam Two-Point Sample Lower Bound:** any `N`-sample classifier achieving total error `≤ ε`
(`ε ≤ 1`) under `0 < klDiv P Q` requires `2 * (1 - ε) ^ 2 / klDiv P Q ≤ N`. -/
theorem lecamTwoPointSampleLowerBound {Ω : Type*} [Fintype Ω]
    (P Q : FinDist Ω) (hAC : AbsCont P Q) (hKLpos : 0 < klDiv P Q)
    (N : ℕ) (dec : (Fin N → Ω) → Bool) {ε : ℝ} (hε : ε ≤ 1)
    (herr :
      (∑ x : Fin N → Ω, if dec x = false then (iidFinDist P N).w x else 0) +
      (∑ x : Fin N → Ω, if dec x = true then (iidFinDist Q N).w x else 0) ≤ ε) :
    2 * (1 - ε) ^ 2 / klDiv P Q ≤ (N : ℝ) := by
  have hBound := (lecamTwoPointPinskerBound P Q hAC N dec).2
  have hSqrt : 2 * (1 - ε) ≤ Real.sqrt (2 * ((N : ℝ) * klDiv P Q)) := by linarith
  have hSq := pow_le_pow_left₀ (show 0 ≤ 2 * (1 - ε) by linarith) hSqrt 2
  have hArgNN : 0 ≤ 2 * ((N : ℝ) * klDiv P Q) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hKLpos.le)
  rw [Real.sq_sqrt hArgNN] at hSq
  exact (div_le_iff₀ hKLpos).mpr (by linarith)

/-- Noisy hypercube label weight `(1 / 2 + δ)` on match `bitSign y = val`, `(1 / 2 - δ)` otherwise. -/
noncomputable def labelProb (y : Bool) (val δ : ℝ) : ℝ :=
  if bitSign y = val then (1 / 2 : ℝ) + δ else (1 / 2 : ℝ) - δ

/-- Joint distribution over `(Fin d → Bool) × Bool` for uniform hypercube features and noisy
bipolar labels around `h`. -/
noncomputable def hypercubeLabelDist {d : ℕ} (h : (Fin d → Bool) → ℝ)
    (hbip : ∀ x, h x = 1 ∨ h x = -1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    FinDist ((Fin d → Bool) × Bool) where
  w p := (1 / (2 : ℝ) ^ d) * labelProb p.2 (h p.1) δ
  nonneg p := by
    refine mul_nonneg (div_nonneg zero_le_one (pow_nonneg (by norm_num) d)) ?_
    unfold labelProb
    split_ifs <;> linarith
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    have hInner : ∀ x : Fin d → Bool,
        (∑ y : Bool, (1 / (2 : ℝ) ^ d) * labelProb y (h x) δ) = 1 / (2 : ℝ) ^ d := by
      intro x
      rw [Fintype.sum_bool, ← mul_add]
      have hSum1 : labelProb true (h x) δ + labelProb false (h x) δ = 1 := by
        unfold labelProb bitSign
        rcases hbip x with hx | hx <;> rw [hx] <;> norm_num
      rw [hSum1, mul_one]
    rw [Finset.sum_congr rfl fun x _ => hInner x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have hPowNe : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    push_cast
    exact mul_one_div_cancel hPowNe

theorem sumTwoPointSupport {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (f : α → ℝ) (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  have hRew : ∀ x : α, f x = (if x = a then f a else 0) + (if x = b then f b else 0) := by
    intro x
    by_cases ha : x = a
    · subst ha; simp [hab]
    · by_cases hb : x = b
      · subst hb; simp [hab.symm]
      · simp [ha, hb, hf x ha hb]
  rw [Finset.sum_congr rfl fun x _ => hRew x, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ a), if_pos (Finset.mem_univ b)]

/-- Exact TV distance between `walshParity Finset.univ` and `flippedParity x₀ i₀` noisy channels:
`tvDist P Q = (2 * δ) / 2 ^ (d - 1)`. -/
theorem hypercubePairTvDist {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggleBit i₀ x₀ ∉ obs)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    let hFlip := undersampledParityConsistentSignFlip obs x₀ i₀ hx₀ hTog
    let P := hypercubeLabelDist (walshParity Finset.univ) (walshParityEqOneOrNegOne Finset.univ) hδ0 hδ1
    let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolarValued hδ0 hδ1
    tvDist P Q = (2 * δ) / (2 : ℝ) ^ (d - 1) := by
  intro hFlip P Q
  unfold tvDist
  rw [Fintype.sum_prod_type]
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hPair : ∀ x : Fin d → Bool,
      x ≠ x₀ → x ≠ toggleBit i₀ x₀ →
      ∑ y : Bool, |P.w (x, y) - Q.w (x, y)| = 0 := by
    intro x h1 h2
    refine Finset.sum_eq_zero fun y _ => ?_
    have hEqH : flippedParity x₀ i₀ x = walshParity Finset.univ x := by
      unfold flippedParity
      rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
    simp [P, Q, hypercubeLabelDist, hEqH]
  have hAbsPos : |(1 / (2 : ℝ) ^ d) * (1 / 2 + δ) - (1 / (2 : ℝ) ^ d) * (1 / 2 - δ)| =
      (2 * δ) / (2 : ℝ) ^ d := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hPowPos.le),
      show (1 / 2 + δ) - (1 / 2 - δ) = 2 * δ by ring, abs_of_nonneg (by linarith)]
    ring
  have hAbsNeg : |(1 / (2 : ℝ) ^ d) * (1 / 2 - δ) - (1 / (2 : ℝ) ^ d) * (1 / 2 + δ)| =
      (2 * δ) / (2 : ℝ) ^ d := by
    rw [abs_sub_comm]
    exact hAbsPos
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hm1ne : (-1 : ℝ) ≠ 1 := by norm_num
  have hAt : ∀ x : Fin d → Bool, flippedParity x₀ i₀ x = -walshParity Finset.univ x →
      ∑ y : Bool, |P.w (x, y) - Q.w (x, y)| = (4 * δ) / (2 : ℝ) ^ d := by
    intro x hNeg
    rw [Fintype.sum_bool]
    have hDiff : ∀ y : Bool, |P.w (x, y) - Q.w (x, y)| = (2 * δ) / (2 : ℝ) ^ d := by
      intro y
      have hSgnT : bitSign true = -1 := rfl
      have hSgnF : bitSign false = 1 := rfl
      simp only [P, Q, hypercubeLabelDist, labelProb, hNeg]
      rcases walshParityEqOneOrNegOne Finset.univ x with hc | hc <;> cases y <;>
        simp only [hSgnT, hSgnF, hc, neg_neg, ↓reduceIte] <;>
        first
        | (rw [if_neg h1ne]; exact hAbsPos)
        | (rw [if_neg hm1ne]; exact hAbsNeg)
        | (rw [if_neg h1ne]; exact hAbsNeg)
        | (rw [if_neg hm1ne]; exact hAbsPos)
    rw [hDiff true, hDiff false]
    ring
  have hNe : x₀ ≠ toggleBit i₀ x₀ := (toggleBitNeSelf i₀ x₀).symm
  rw [sumTwoPointSupport x₀ (toggleBit i₀ x₀) hNe _ hPair]
  have hf1 : flippedParity x₀ i₀ x₀ = -walshParity Finset.univ x₀ := by
    unfold flippedParity; rw [if_pos (Or.inl rfl)]
  have hf2 : flippedParity x₀ i₀ (toggleBit i₀ x₀) = -walshParity Finset.univ (toggleBit i₀ x₀) := by
    unfold flippedParity; rw [if_pos (Or.inr rfl)]
  rw [hAt x₀ hf1, hAt (toggleBit i₀ x₀) hf2]
  have hPowSplit : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m =>
      change (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m
      ring
  have hPowSubNe : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (by norm_num)
  rw [hPowSplit]
  field_simp [hPowSubNe]
  ring

/-- Exact KL divergence between `walshParity Finset.univ` and `flippedParity x₀ i₀` noisy channels:
`klDiv P Q = binaryKl (1 / 2 + δ) (1 / 2 - δ) / 2 ^ (d - 1)`. -/
theorem hypercubePairKlDiv {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggleBit i₀ x₀ ∉ obs)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let hFlip := undersampledParityConsistentSignFlip obs x₀ i₀ hx₀ hTog
    let P := hypercubeLabelDist (walshParity Finset.univ) (walshParityEqOneOrNegOne Finset.univ) hδ0 hδ1.le
    let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolarValued hδ0 hδ1.le
    klDiv P Q = binaryKl (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ (d - 1) := by
  intro hFlip P Q
  unfold klDiv klDivFinset
  rw [Fintype.sum_prod_type]
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hPair : ∀ x : Fin d → Bool,
      x ≠ x₀ → x ≠ toggleBit i₀ x₀ →
      ∑ y : Bool, P.w (x, y) * (Real.log (P.w (x, y)) - Real.log (Q.w (x, y))) = 0 := by
    intro x h1 h2
    refine Finset.sum_eq_zero fun y _ => ?_
    have hEqH : flippedParity x₀ i₀ x = walshParity Finset.univ x := by
      unfold flippedParity
      rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
    simp [P, Q, hypercubeLabelDist, hEqH]
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hm1ne : (-1 : ℝ) ≠ 1 := by norm_num
  have hAt : ∀ x : Fin d → Bool, flippedParity x₀ i₀ x = -walshParity Finset.univ x →
      ∑ y : Bool, P.w (x, y) * (Real.log (P.w (x, y)) - Real.log (Q.w (x, y))) =
        binaryKl (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ d := by
    intro x hNeg
    rw [Fintype.sum_bool, binaryKlEqSub]
    have h1pPos : 0 < 1 / 2 + δ := by linarith
    have h1mPos : 0 < 1 / 2 - δ := by linarith
    have hInvPos : 0 < 1 / (2 : ℝ) ^ d := div_pos zero_lt_one hPowPos
    have hLog1 : Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 + δ)) -
        Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 - δ)) =
        Real.log (1 / 2 + δ) - Real.log (1 / 2 - δ) := by
      rw [Real.log_mul hInvPos.ne' h1pPos.ne', Real.log_mul hInvPos.ne' h1mPos.ne']
      ring
    have hLog2 : Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 - δ)) -
        Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 + δ)) =
        Real.log (1 / 2 - δ) - Real.log (1 / 2 + δ) := by
      rw [Real.log_mul hInvPos.ne' h1mPos.ne', Real.log_mul hInvPos.ne' h1pPos.ne']
      ring
    have hSub1 : 1 - (1 / 2 + δ) = 1 / 2 - δ := by ring
    have hSub2 : 1 - (1 / 2 - δ) = 1 / 2 + δ := by ring
    have hSgnT : bitSign true = -1 := rfl
    have hSgnF : bitSign false = 1 := rfl
    simp only [P, Q, hypercubeLabelDist, labelProb, hNeg]
    rcases walshParityEqOneOrNegOne Finset.univ x with hc | hc <;>
      simp only [hSgnT, hSgnF, hc, h1ne, hm1ne, neg_neg, ↓reduceIte, hLog1, hLog2, hSub1, hSub2] <;>
      ring
  have hNe : x₀ ≠ toggleBit i₀ x₀ := (toggleBitNeSelf i₀ x₀).symm
  rw [sumTwoPointSupport x₀ (toggleBit i₀ x₀) hNe _ hPair]
  have hf1 : flippedParity x₀ i₀ x₀ = -walshParity Finset.univ x₀ := by
    unfold flippedParity; rw [if_pos (Or.inl rfl)]
  have hf2 : flippedParity x₀ i₀ (toggleBit i₀ x₀) = -walshParity Finset.univ (toggleBit i₀ x₀) := by
    unfold flippedParity; rw [if_pos (Or.inr rfl)]
  rw [hAt x₀ hf1, hAt (toggleBit i₀ x₀) hf2]
  have hPowSplit : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m =>
      change (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m
      ring
  have hPowSubNe : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (by norm_num)
  rw [hPowSplit]
  field_simp [hPowSubNe]
  ring

theorem hypercubePairAbsCont {d : ℕ}
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggleBit i₀ x₀ ∉ obs)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let hFlip := undersampledParityConsistentSignFlip obs x₀ i₀ hx₀ hTog
    let P := hypercubeLabelDist (walshParity Finset.univ) (walshParityEqOneOrNegOne Finset.univ) hδ0 hδ1.le
    let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolarValued hδ0 hδ1.le
    AbsCont P Q := by
  intro hFlip P Q p hq0
  exfalso
  have hPowPos : 0 < 1 / (2 : ℝ) ^ d := div_pos zero_lt_one (pow_pos (by norm_num) d)
  have hPos : 0 < Q.w p := by
    simp only [Q, hypercubeLabelDist, labelProb]
    refine mul_pos hPowPos ?_
    split_ifs <;> linarith
  linarith

/-- Witness joining degree-`d` Walsh orthogonality, `2 ^ d` `L²` floor, `< 2 ^ (d - 1)`
undersampling ambiguity, strict positivity of the exponential Le Cam prefactor (when `ε < 1`),
and the `Ω(2 ^ (d - 1))` two-point sample lower bound. -/
structure HypercubeLeCamFloorWitness (d : ℕ) (obs : Finset (Fin d → Bool)) (δ ε : ℝ) : Prop where
  degreeLtOrthogonal :
    ∀ (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      (∀ S ∈ lowDeg, S.card < d) →
      ∑ x : Fin d → Bool, walshParity Finset.univ x * walshPoly lowDeg c x = 0
  degreeLtL2Floor :
    ∀ (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      (∀ S ∈ lowDeg, S.card < d) →
      (2 : ℝ) ^ d ≤ ∑ x : Fin d → Bool, (walshParity Finset.univ x - walshPoly lowDeg c x) ^ 2
  undersampledFlip :
    ∃ h₂ : (Fin d → Bool) → ℝ, UndersampledParityFlip obs h₂
  binaryKlPos : 0 < binaryKl (1 / 2 + δ) (1 / 2 - δ)
  prefactorPosOfLtOne : ε < 1 → 0 < 2 * (1 - ε) ^ 2 / binaryKl (1 / 2 + δ) (1 / 2 - δ)
  exponentialLeCamSampleFloor :
    ∃ (P Q : FinDist ((Fin d → Bool) × Bool)),
      tvDist P Q = (2 * δ) / (2 : ℝ) ^ (d - 1) ∧
      klDiv P Q = binaryKl (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ (d - 1) ∧
      (∀ (N : ℕ) (dec : (Fin N → (Fin d → Bool) × Bool) → Bool),
        2 * tvDist (iidFinDist P N) (iidFinDist Q N) ≤
          Real.sqrt (2 * ((N : ℝ) * klDiv P Q)) ∧
        ((∑ x : Fin N → (Fin d → Bool) × Bool,
            if dec x = false then (iidFinDist P N).w x else 0) +
          (∑ x : Fin N → (Fin d → Bool) × Bool,
            if dec x = true then (iidFinDist Q N).w x else 0) ≤ ε →
          (2 : ℝ) ^ (d - 1) *
            (2 * (1 - ε) ^ 2 / binaryKl (1 / 2 + δ) (1 / 2 - δ)) ≤ (N : ℝ)))

/-- **General Degree-`d` Hypercube Walsh Orthogonality & Exponential Le Cam Sample Lower Bound:**
for every `d ≥ 1`, any observed set `obs` with `obs.card < 2 ^ (d - 1)`, `0 < δ < 1 / 2`, and
`ε ≤ 1`, joins degree-`< d` Walsh orthogonality & `2 ^ d` `L²` floor (via
`Divergences.lowDegreeZeroCorrelation`), `UndersampledParityFlip`, and the non-vacuous
`Ω(2 ^ (d - 1))` Le Cam sample lower bound (via `Recovery.pinsker`). -/
theorem degreeDHypercubeLeCamSampleFloor {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (hCard : obs.card < 2 ^ (d - 1))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : ε ≤ 1) :
    HypercubeLeCamFloorWitness d obs δ ε := by
  obtain ⟨x₀, i₀, hx₀, hTog⟩ := missingPairOfCardLtHalf hd obs hCard
  have hFlip := undersampledParityConsistentSignFlip obs x₀ i₀ hx₀ hTog
  let P := hypercubeLabelDist (walshParity (n := d) Finset.univ)
    (walshParityEqOneOrNegOne (n := d) Finset.univ) hδ0.le hδ1.le
  let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolarValued hδ0.le hδ1.le
  have hTV := hypercubePairTvDist hd obs x₀ i₀ hx₀ hTog hδ0.le hδ1.le
  have hKL := hypercubePairKlDiv hd obs x₀ i₀ hx₀ hTog hδ0.le hδ1
  have hAC := hypercubePairAbsCont obs x₀ i₀ hx₀ hTog hδ0.le hδ1
  have hBinPos : 0 < binaryKl (1 / 2 + δ) (1 / 2 - δ) := by
    have hPin := binaryPinsker (a := 1 / 2 + δ) (b := 1 / 2 - δ)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun h => by linarith) (fun h => by linarith)
    have hSqPos : 0 < 2 * ((1 / 2 + δ) - (1 / 2 - δ)) ^ 2 := by
      have hDiff : (1 / 2 + δ) - (1 / 2 - δ) = 2 * δ := by ring
      rw [hDiff]
      positivity
    linarith
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := pow_pos (by norm_num) (d - 1)
  have hKLpos : 0 < klDiv P Q := by
    rw [hKL]
    exact div_pos hBinPos hPowPos
  refine ⟨fun lowDeg c hLow => (lowDegreeWalshParityOrthAndL2Floor lowDeg c hLow).1,
    fun lowDeg c hLow => (lowDegreeWalshParityOrthAndL2Floor lowDeg c hLow).2,
    ⟨flippedParity x₀ i₀, hFlip⟩,
    hBinPos,
    fun hεLt => div_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hεLt))) hBinPos,
    ⟨P, Q, hTV, hKL, fun N dec => ?_⟩⟩
  refine ⟨(lecamTwoPointPinskerBound P Q hAC N dec).1, fun herr => ?_⟩
  have hLB := lecamTwoPointSampleLowerBound P Q hAC hKLpos N dec hε herr
  rw [hKL] at hLB
  have hRewrite :
      2 * (1 - ε) ^ 2 / (binaryKl (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ (d - 1)) =
      (2 : ℝ) ^ (d - 1) * (2 * (1 - ε) ^ 2 / binaryKl (1 / 2 + δ) (1 / 2 - δ)) := by
    field_simp [hBinPos.ne', hPowPos.ne']
  rwa [← hRewrite]

/-! ### 4.3 Moving-Target Drift Outrun Wall vs. Feasible Tracking Corridor & Reserve Squeeze -/

/-- Linearly drifting latent target trajectory `base + ((t : ℝ) * v) • dir`. -/
def driftTarget {d : ℕ} (base dir : Fin d → ℝ) (v : ℝ) (t : ℕ) : Fin d → ℝ :=
  base + ((t : ℝ) * v) • dir

theorem driftTargetCadenceNorm {d : ℕ} (base dir : Fin d → ℝ) (hdir : eucNorm dir = 1)
    {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    eucNorm (driftTarget base dir v k - driftTarget base dir v 0) = v * (k : ℝ) := by
  have hDiff : driftTarget base dir v k - driftTarget base dir v 0 = (v * (k : ℝ)) • dir := by
    funext i
    simp only [driftTarget, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hDiff, eucNormSmul, hdir, mul_one, abs_of_nonneg (mul_nonneg hv (Nat.cast_nonneg k))]

/-- Admissible disturbance pair `(noise, drift)` bounded by `bNoise` and `driftCap`. -/
def admissibleDisturbance {d : ℕ} (bNoise driftCap : ℝ)
    (u : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  eucNorm u.1 ≤ bNoise ∧ eucNorm u.2 ≤ driftCap

/-- One cadence round of moving-target noisy gradient tracking on `(w, wStar)`. -/
def movingTargetLaw {d : ℕ} (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (η : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) (u : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (noisyGradStep (gradAt s.2) η s.1 u.1, s.2 + u.2)

/-- Moving-target tracking process over `Dao.Core.Kernel.Unfolding.Process`. -/
def movingTargetProcess {d : ℕ} (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (η bNoise driftCap : ℝ) :
    Process ((Fin d → ℝ) × (Fin d → ℝ)) ((Fin d → ℝ) × (Fin d → ℝ)) where
  step s u s' := admissibleDisturbance bNoise driftCap u ∧ s' = movingTargetLaw gradAt η s u

/-- Tracking guard: estimator stays within `gapMargin` of the current latent target. -/
def trackingGuard {d : ℕ} (gapMargin : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  eucNorm (s.1 - s.2) ≤ gapMargin

/-- Witness certifying drift velocity × cadence outrunning `gapMargin` and refuting
`Dao.Core.Kernel.Fixpoint.ViabilityKernel`. -/
structure DriftOutrunWitness (v gapMargin : ℝ) (k : ℕ) : Prop where
  cadenceDriftExceedsMargin : gapMargin < v * (k : ℝ)
  staleAnchorOutrun :
    ∃ (base dir : Fin 2 → ℝ), eucNorm dir = 1 ∧
      gapMargin < eucNorm (driftTarget base dir v 0 - driftTarget base dir v k)
  anyNearAnchorEscapes :
    ∀ (base dir w : Fin 2 → ℝ), eucNorm dir = 1 →
      eucNorm (w - driftTarget base dir v 0) < v * (k : ℝ) - gapMargin →
      gapMargin < eucNorm (w - driftTarget base dir v k)
  viabilityKernelRefuted :
    ∀ {μ L η bNoise : ℝ}, μ ≤ L → 0 ≤ η → 0 ≤ bNoise →
      ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        (∀ wStar, IsStarCocoercive μ L (gradAt wStar) wStar) ∧
        trackingGuard gapMargin s₀ ∧
        ¬ ViabilityKernel (movingTargetProcess gradAt η bNoise (v * (k : ℝ)))
            (trackingGuard gapMargin) s₀

/-- **Moving-Target Drift Outrun Wall (`driftVelocityCadenceOutrunsGapMargin`):**
whenever `v * k > gapMargin` (`0 ≤ v`, `0 ≤ gapMargin`), stale anchors outrun `gapMargin`, any
estimator near the initial anchor escapes, and an explicit `IsStarCocoercive μ L` moving-target
system breaks `Dao.Core.Kernel.Fixpoint.ViabilityKernel` in one cadence round. -/
theorem driftVelocityCadenceOutrunsGapMargin {v gapMargin : ℝ} {k : ℕ}
    (hv : 0 ≤ v) (hMargin : 0 ≤ gapMargin) (hOutrun : gapMargin < v * (k : ℝ)) :
    DriftOutrunWitness v gapMargin k := by
  have he1Norm : eucNorm basis2One = 1 := by
    unfold eucNorm eucSqNorm eucDot
    have hSq : (∑ i : Fin 2, basis2One i * basis2One i) = 1 := by
      rw [Fin.sum_univ_two]
      simp [basis2One]
    rw [hSq, Real.sqrt_one]
  refine ⟨hOutrun, ⟨basis2Zero, basis2One, he1Norm, ?_⟩, ?_, ?_⟩
  · rw [eucNormSubComm, driftTargetCadenceNorm basis2Zero basis2One he1Norm hv k]
    exact hOutrun
  · intro base dir w hdir hw
    have hTri : eucNorm (driftTarget base dir v k - driftTarget base dir v 0) ≤
        eucNorm (w - driftTarget base dir v k) + eucNorm (w - driftTarget base dir v 0) := by
      have hEq : driftTarget base dir v k - driftTarget base dir v 0 =
          (w - driftTarget base dir v 0) - (w - driftTarget base dir v k) := by
        funext i
        simp only [Pi.sub_apply]
        ring
      rw [hEq]
      have hSub := eucNormSubLe (w - driftTarget base dir v 0) (w - driftTarget base dir v k)
      linarith
    rw [driftTargetCadenceNorm base dir hdir hv k] at hTri
    linarith
  · intro μ L η bNoise hμL hη hb
    let gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun wStar w => μ • (w - wStar)
    have hCoco : ∀ wStar, IsStarCocoercive μ L (gradAt wStar) wStar := by
      intro wStar w
      have hRew : gradAt wStar w - ((L + μ) / 2) • (w - wStar) =
          (μ - (L + μ) / 2) • (w - wStar) := by
        funext i
        simp only [gradAt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hRew, eucNormSmul]
      have hAbs : |μ - (L + μ) / 2| ≤ (L - μ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right hAbs (eucNormNonneg _)
    let w₀ : Fin 1 → ℝ := fun _ => gapMargin
    let wStar₀ : Fin 1 → ℝ := fun _ => 0
    let sgnRate : ℝ := if 0 ≤ 1 - η * μ then 1 else -1
    have hSgnAbs : |sgnRate| = 1 := by
      dsimp only [sgnRate]
      split_ifs <;> norm_num
    let noise : Fin 1 → ℝ := fun _ => (-sgnRate) * bNoise
    let drift : Fin 1 → ℝ := fun _ => (-sgnRate) * (v * (k : ℝ))
    have hGuard0 : trackingGuard gapMargin (w₀, wStar₀) := by
      unfold trackingGuard
      rw [eucNormFin1]
      simp [w₀, wStar₀, abs_of_nonneg hMargin]
    refine ⟨gradAt, (w₀, wStar₀), hCoco, hGuard0, ?_⟩
    intro hKern
    have hAdm : admissibleDisturbance bNoise (v * (k : ℝ)) (noise, drift) := by
      refine ⟨?_, ?_⟩
      · rw [eucNormFin1]
        simp [noise, abs_mul, abs_neg, hSgnAbs, abs_of_nonneg hb]
      · rw [eucNormFin1]
        simp [drift, abs_mul, abs_neg, hSgnAbs, abs_of_nonneg (mul_nonneg hv (Nat.cast_nonneg k))]
    have hReach :
        Reach (movingTargetProcess gradAt η bNoise (v * (k : ℝ)))
          (w₀, wStar₀) (movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      Reach.ofStep ⟨hAdm, rfl⟩
    have hPost := hKern _ hReach
    unfold trackingGuard movingTargetLaw at hPost
    rw [eucNormFin1] at hPost
    have hVal :
        (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) 0 =
        sgnRate * (|1 - η * μ| * gapMargin + η * bNoise + v * (k : ℝ)) := by
      have hMulSgn : 1 - η * μ = sgnRate * |1 - η * μ| := by
        dsimp only [sgnRate]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h)]
          ring
      simp only [noisyGradStep, gradAt, w₀, wStar₀, noise, drift,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination gapMargin * hMulSgn
    rw [hVal, abs_mul, hSgnAbs, one_mul] at hPost
    have hTermsNN : 0 ≤ |1 - η * μ| * gapMargin + η * bNoise + v * (k : ℝ) :=
      add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hMargin) (mul_nonneg hη hb))
        (mul_nonneg hv (Nat.cast_nonneg k))
    rw [abs_of_nonneg hTermsNN] at hPost
    have hContrNN : 0 ≤ |1 - η * μ| * gapMargin := mul_nonneg (abs_nonneg _) hMargin
    have hNoiseNN : 0 ≤ η * bNoise := mul_nonneg hη hb
    linarith

/-- Critical sample threshold `nCritTrack η σEst gapMargin = (4 * η * σEst / gapMargin) ^ 2`
keeping per-round noise `η * (σEst / √N) ≤ gapMargin / 4`. -/
noncomputable def nCritTrack (η σEst gapMargin : ℝ) : ℝ :=
  (4 * η * σEst / gapMargin) ^ 2

/-- Witness for the constructive feasible tracking corridor under `v * k ≤ gapMargin / 2` and
`N ≥ nCritTrack`, connected to `Dao.Core.Kernel.Fixpoint.{ViabilityCert,ViabilityKernel,Gfp}`. -/
structure TrackingCorridorWitness {d : ℕ}
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (η σEst gapMargin v : ℝ) (N k : ℕ) : Prop where
  driftWithinHalfMargin : v * (k : ℝ) ≤ gapMargin / 2
  sampleNoiseWithinQuarterMargin : η * (σEst / Real.sqrt (N : ℝ)) ≤ gapMargin / 4
  viabilityCertificate :
    ViabilityCert
      (movingTargetProcess gradAt η (σEst / Real.sqrt (N : ℝ)) (v * (k : ℝ)))
      (trackingGuard gapMargin) (trackingGuard gapMargin)
  eternalKernelInvariant :
    ∀ s, trackingGuard gapMargin s →
      ViabilityKernel
        (movingTargetProcess gradAt η (σEst / Real.sqrt (N : ℝ)) (v * (k : ℝ)))
        (trackingGuard gapMargin) s ∧
      Gfp (guardBoxOp
        (stepRel (movingTargetProcess gradAt η (σEst / Real.sqrt (N : ℝ)) (v * (k : ℝ))))
        (trackingGuard gapMargin)) s

/-- **Feasible Tracking Corridor (`feasibleTrackingCorridorHalfMargin`):**
when `v * k ≤ gapMargin / 2`, `1 ≤ N`, `nCritTrack η σEst gapMargin ≤ N`, and
`contractRate μ L η ≤ 1 / 4`, constructively certifies `ViabilityCert`, eternal `ViabilityKernel`,
and `Gfp` invariance via `ContractionAndTracking.cocoerciveGradStepContraction` and
`ContractionAndTracking.rmsTrackingBallInvariant`. -/
theorem feasibleTrackingCorridorHalfMargin {d : ℕ}
    {μ L η σEst gapMargin v : ℝ} {N k : ℕ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σEst) (hMargin : 0 < gapMargin)
    (hRate : contractRate μ L η ≤ 1 / 4)
    (hNpos : 1 ≤ N) (hNcrit : nCritTrack η σEst gapMargin ≤ (N : ℝ))
    (hDrift : v * (k : ℝ) ≤ gapMargin / 2)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsStarCocoercive μ L (gradAt wStar) wStar) :
    TrackingCorridorWitness gradAt η σEst gapMargin v N k := by
  have hNrealPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNpos
  have hSqrtPos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNrealPos
  have hRatioNN : 0 ≤ 4 * η * σEst / gapMargin :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη) hσ) hMargin.le
  have hSqrtCrit : 4 * η * σEst / gapMargin ≤ Real.sqrt (N : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hNcrit
    unfold nCritTrack at h1
    rwa [Real.sqrt_sq hRatioNN] at h1
  have hNoiseBound : η * (σEst / Real.sqrt (N : ℝ)) ≤ gapMargin / 4 := by
    have hMul : 4 * η * σEst ≤ Real.sqrt (N : ℝ) * gapMargin :=
      (div_le_iff₀ hMargin).mp hSqrtCrit
    have hDiv : (4 * η * σEst) / Real.sqrt (N : ℝ) ≤ gapMargin :=
      (div_le_iff₀ hSqrtPos).mpr (by linarith)
    have hEq : η * (σEst / Real.sqrt (N : ℝ)) = ((4 * η * σEst) / Real.sqrt (N : ℝ)) / 4 := by ring
    linarith
  let proc := movingTargetProcess gradAt η (σEst / Real.sqrt (N : ℝ)) (v * (k : ℝ))
  have hStepBound : ∀ s u s', proc.step s u s' →
      eucNorm (s'.1 - s'.2) ≤
        contractRate μ L η * eucNorm (s.1 - s.2) +
          (η * (σEst / Real.sqrt (N : ℝ)) + v * (k : ℝ)) := by
    intro s u s' hStep
    rcases hStep with ⟨⟨hNoise, hDr⟩, rfl⟩
    change eucNorm (noisyGradStep (gradAt s.2) η s.1 u.1 - (s.2 + u.2)) ≤ _
    have hDecomp :
        noisyGradStep (gradAt s.2) η s.1 u.1 - (s.2 + u.2) =
          ((s.1 - η • gradAt s.2 s.1) - s.2) - (η • u.1 + u.2) := by
      funext i
      simp only [noisyGradStep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hDecomp]
    have h1 := eucNormSubLe ((s.1 - η • gradAt s.2 s.1) - s.2) (η • u.1 + u.2)
    have h2 := cocoerciveGradStepContraction (η := η) hμL (hcoco s.2) s.1
    have h3 := eucNormAddLe (η • u.1) u.2
    have h4 : eucNorm (η • u.1) ≤ η * (σEst / Real.sqrt (N : ℝ)) := by
      rw [eucNormSmul, abs_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left hNoise hη
    linarith
  have hRateLtOne : contractRate μ L η < 1 := by linarith
  have hBallRatio :
      (η * (σEst / Real.sqrt (N : ℝ)) + v * (k : ℝ)) / (1 - contractRate μ L η) ≤ gapMargin := by
    rw [div_le_iff₀ (sub_pos.mpr hRateLtOne)]
    have hMul : (3 / 4 : ℝ) * gapMargin ≤ gapMargin * (1 - contractRate μ L η) := by
      nlinarith
    linarith
  have hCert : ViabilityCert proc (trackingGuard gapMargin) (trackingGuard gapMargin) := by
    refine ⟨fun _ hs => hs, fun s u s' hStep hs => ?_⟩
    have hB := hStepBound s u s' hStep
    have hQ := mul_le_mul_of_nonneg_left hs (contractRateNonneg μ L η)
    have hQ2 : contractRate μ L η * gapMargin ≤ (1 / 4 : ℝ) * gapMargin :=
      mul_le_mul_of_nonneg_right hRate hMargin.le
    unfold trackingGuard
    linarith
  refine ⟨hDrift, hNoiseBound, hCert, fun s hs => ?_⟩
  have hGfp := (rmsTrackingBallInvariant.1 proc (contractRateNonneg μ L η) hRateLtOne
    hBallRatio hStepBound s hs).1
  exact ⟨kernelIffGfp.mpr hGfp, hGfp⟩

/-- Net reserve change over one `k`-step probe cycle. -/
def cycleDelta (inflow maintDraw probeDraw : ℝ) (k : ℕ) : ℝ :=
  (inflow - maintDraw) * (k : ℝ) - probeDraw

/-- Reserve trajectory at probe-cycle boundary `t : ℕ`. -/
def cycleReserve (reserve₀ inflow maintDraw probeDraw : ℝ) (k t : ℕ) : ℝ :=
  reserve₀ + (t : ℝ) * cycleDelta inflow maintDraw probeDraw k

theorem cycleReserveDrainsBelowFloor {reserve₀ inflow maintDraw probeDraw floor : ℝ} {k : ℕ}
    (hDrain : (inflow - maintDraw) * (k : ℝ) < probeDraw) :
    ∃ t : ℕ, cycleReserve reserve₀ inflow maintDraw probeDraw k t < floor := by
  let deficit : ℝ := probeDraw - (inflow - maintDraw) * (k : ℝ)
  have hDefPos : 0 < deficit := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((reserve₀ - floor) / deficit)
  refine ⟨t, ?_⟩
  have hMul : reserve₀ - floor < (t : ℝ) * deficit := (div_lt_iff₀ hDefPos).mp ht
  unfold cycleReserve cycleDelta
  linarith

/-- **Two-Sided Probe-Draw vs. Drift Squeeze Boundary:**
whenever `(inflow - maintDraw) * gapMargin < v * probeDraw` (`0 < v`, `0 ≤ gapMargin`,
`maintDraw < inflow`), NO probe cadence `k : ℕ` can simultaneously preserve reserve above `floor`
and prevent drift velocity × cadence from outrunning `gapMargin`. -/
theorem probeDrawVsDriftSqueezeBoundary
    {v gapMargin inflow maintDraw probeDraw reserve₀ floor : ℝ}
    (hv : 0 < v) (hMargin : 0 ≤ gapMargin) (hNet : maintDraw < inflow)
    (hSqueeze : (inflow - maintDraw) * gapMargin < v * probeDraw) :
    ∀ k : ℕ,
      (∃ t : ℕ, cycleReserve reserve₀ inflow maintDraw probeDraw k t < floor) ∨
      (gapMargin < v * (k : ℝ) ∧ DriftOutrunWitness v gapMargin k) := by
  intro k
  by_cases hSust : probeDraw ≤ (inflow - maintDraw) * (k : ℝ)
  · right
    have hVmul : v * probeDraw ≤ v * ((inflow - maintDraw) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hSust hv.le
    have hNetPos : 0 < inflow - maintDraw := by linarith
    have hOutrun : gapMargin < v * (k : ℝ) := by nlinarith
    exact ⟨hOutrun, driftVelocityCadenceOutrunsGapMargin hv.le hMargin hOutrun⟩
  · left
    exact cycleReserveDrainsBelowFloor (lt_of_not_ge hSust)

/-! ## 5. Dual Permanent Non-Entailment Boundaries Connected to `Dao.Core.Kernel` -/

/-- Order-`≤ 2` spectral summary of an interaction `h : (Fin 3 → ℝ) → ℝ` on `rademacher3Law`:
both 1st-order linear mean and 2nd-order Stein tensor. -/
noncomputable def order2SpectralSummary (h : (Fin 3 → ℝ) → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (firstOrderMean rademacher3Law h, secondOrderStein rademacher3Law h)

/-- An interaction function is nontrivial if it vanishes nowhere on at least one point. -/
def IsZeroInteraction (h : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ, h x = 0

/-- **Finite-Order Blindness Boundary (`order2SpectralPrefixSplit`):**
connects the degree-3 blindness wall directly to `Dao.Core.Kernel.Observation.FiberSplit` and
`Dao.Core.Kernel.FiniteLog.{PrefixSplit,splitRefutesExactCert,splitPassesBad}`:
the zero nuisance interaction and a nonzero 3-way cubic interaction share identical order-`≤ 2`
spectral summaries `(0, 0)`, so no order-`≤ 2` decoder can certify `IsZeroInteraction` and every
sound order-`≤ 2` alarm stays silent on the cubic interaction. -/
theorem order2SpectralPrefixSplit {γ₃ : ℝ} (hγ₃ : γ₃ ≠ 0) (T : ℕ) :
    FiberSplit order2SpectralSummary IsZeroInteraction ∧
    PrefixSplit (fun _ => order2SpectralSummary) (fun _ => True) IsZeroInteraction T ∧
    ¬ ExactPrefixCert (fun _ => order2SpectralSummary) (fun _ => True) IsZeroInteraction T ∧
    (∀ alarm : ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) → Bool,
      SoundAlarm (fun _ => order2SpectralSummary) (fun _ => True) IsZeroInteraction T alarm →
      ∃ h : (Fin 3 → ℝ) → ℝ, ¬ IsZeroInteraction h ∧ alarm (order2SpectralSummary h) = false) := by
  let hZero : (Fin 3 → ℝ) → ℝ := fun _ => 0
  let hCubic : (Fin 3 → ℝ) → ℝ := cubicInteraction γ₃ basis3Zero basis3One basis3Two
  have hZeroFirst : firstOrderMean rademacher3Law hZero = 0 := by
    funext i
    simp [hZero, firstOrderMean, expectScalar]
  have hZeroSecond : secondOrderStein rademacher3Law hZero = 0 := by
    funext i j
    simp [hZero, secondOrderStein, expectScalar]
  have hCubicFirst : firstOrderMean rademacher3Law hCubic = 0 := by
    funext i
    fin_cases i <;>
      simp [hCubic, firstOrderMean, expectScalar, rademacher3Law, cubicInteraction,
        eucDot, basis3Zero, basis3One, basis3Two, rademacher3Sample, bitSign,
        Fin.sum_univ_three, Fintype.sum_prod_type]
  have hCubicSecond : secondOrderStein rademacher3Law hCubic = 0 :=
    (cubicSecondOrderSteinBlind rademacher3Law γ₃ basis3Zero basis3One basis3Two).1
  have hAgree : order2SpectralSummary hZero = order2SpectralSummary hCubic := by
    unfold order2SpectralSummary
    rw [hZeroFirst, hZeroSecond, hCubicFirst, hCubicSecond]
  have hYes : IsZeroInteraction hZero := fun _ => rfl
  have hNo : ¬ IsZeroInteraction hCubic := by
    intro hAll
    let x1 : Fin 3 → ℝ := fun _ => 1
    have hVal : hCubic x1 = γ₃ := by
      simp [hCubic, cubicInteraction, eucDot, basis3Zero, basis3One, basis3Two, x1,
        Fin.sum_univ_three]
    exact hγ₃ (hVal.symm.trans (hAll x1))
  have hFiber : FiberSplit order2SpectralSummary IsZeroInteraction :=
    ⟨hZero, hCubic, hAgree, hYes, hNo⟩
  have hPref : PrefixSplit (fun _ => order2SpectralSummary) (fun _ => True) IsZeroInteraction T :=
    ⟨hZero, hCubic, trivial, trivial, hAgree, hYes, hNo⟩
  refine ⟨hFiber, hPref, splitRefutesExactCert hPref, fun alarm hSound => ?_⟩
  obtain ⟨h, _, hBad, hSil⟩ := splitPassesBad hPref alarm hSound
  exact ⟨h, hBad, hSil⟩

/-- **Undersampled Hypercube Prefix Boundary (`undersampledHypercubePrefixSplit`):**
observing `< 2 ^ (d - 1)` hypercube points creates a `FiniteLog.PrefixSplit` between full
`d`-way parity and its balanced sign flip, refuting any exact certificate or sound alarm reading
only the observed restriction `fun h (x : obs) => h x.1`. -/
theorem undersampledHypercubePrefixSplit {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (hCard : obs.card < 2 ^ (d - 1)) (T : ℕ) :
    let restrictObs : ((Fin d → Bool) → ℝ) → ({x // x ∈ obs} → ℝ) := fun h x => h x.1
    let isFullParity : ((Fin d → Bool) → ℝ) → Prop := fun h => h = walshParity Finset.univ
    FiberSplit restrictObs isFullParity ∧
    PrefixSplit (fun _ => restrictObs) (fun _ => True) isFullParity T ∧
    ¬ ExactPrefixCert (fun _ => restrictObs) (fun _ => True) isFullParity T ∧
    (∀ alarm : ({x // x ∈ obs} → ℝ) → Bool,
      SoundAlarm (fun _ => restrictObs) (fun _ => True) isFullParity T alarm →
      ∃ h : (Fin d → Bool) → ℝ, ¬ isFullParity h ∧ alarm (restrictObs h) = false) := by
  intro restrictObs isFullParity
  obtain ⟨x₀, i₀, hx₀, hTog⟩ := missingPairOfCardLtHalf hd obs hCard
  have hFlip := undersampledParityConsistentSignFlip obs x₀ i₀ hx₀ hTog
  have hAgree : restrictObs (walshParity Finset.univ) = restrictObs (flippedParity x₀ i₀) := by
    funext ⟨x, hx⟩
    exact (hFlip.matchesObserved x hx).symm
  have hNo : ¬ isFullParity (flippedParity x₀ i₀) := by
    intro hEq
    obtain ⟨x, hxNe⟩ := hFlip.disagreesUnobserved
    exact hxNe (congrFun hEq x)
  have hFiber : FiberSplit restrictObs isFullParity :=
    ⟨walshParity Finset.univ, flippedParity x₀ i₀, hAgree, rfl, hNo⟩
  have hPref : PrefixSplit (fun _ => restrictObs) (fun _ => True) isFullParity T :=
    ⟨walshParity Finset.univ, flippedParity x₀ i₀, trivial, trivial, hAgree, rfl, hNo⟩
  refine ⟨hFiber, hPref, splitRefutesExactCert hPref, fun alarm hSound => ?_⟩
  obtain ⟨h, _, hBad, hSil⟩ := splitPassesBad hPref alarm hSound
  exact ⟨h, hBad, hSil⟩

/-- **Finite-Prefix Drift Blindness (`movingTargetFinitePrefixBlindness`):**
via `Dao.Core.Kernel.FiniteLog.finiteLogNeverCertifies`, whenever an admitted class of drift
speed streams contains the constant zero-drift stream and every late jump to an outrunning speed
`vHigh > gapMargin` (`k = 1`), at EVERY horizon `T` every sound prefix alarm stays silent on an
admitted late-outrunning stream. -/
theorem movingTargetFinitePrefixBlindness {vHigh gapMargin : ℝ}
    (hMargin : 0 ≤ gapMargin) (hHigh : gapMargin < vHigh)
    (D : (ℕ → ℝ) → Prop) (hConst : D (fun _ => 0)) (hLate : ∀ T, D (late 0 vHigh T))
    (T : ℕ) (alarm : List ℝ → Bool)
    (hSound : SoundAlarm streamPrefix D Constant T alarm) :
    ∃ vStream : ℕ → ℝ,
      D vStream ∧
      (∀ n, n ≤ T → vStream n = 0) ∧
      vStream (T + 1) = vHigh ∧
      DriftOutrunWitness (vStream (T + 1)) gapMargin 1 ∧
      ¬ Constant vStream ∧
      alarm (streamPrefix T vStream) = false := by
  have hNe : (0 : ℝ) ≠ vHigh := by linarith
  obtain ⟨vStream, hD, hPre, hJump, hNotConst, hSil⟩ :=
    finiteLogNeverCertifies hNe D hConst hLate T alarm hSound
  have hOutrun : DriftOutrunWitness (vStream (T + 1)) gapMargin 1 := by
    rw [hJump]
    exact driftVelocityCadenceOutrunsGapMargin (by linarith) hMargin (by simpa using hHigh)
  exact ⟨vStream, hD, hPre, hJump, hOutrun, hNotConst, hSil⟩

/-- **Descriptive-Normative Independence Boundary (`spectralDiscoveryDoesNotEntailNorm`):**
direct specialization of `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` and
`paramIndepRefutesClosedCert`: any descriptive spectral-discovery law `descLaw : D → Prop`
(such as rotation-invariant Stein recovery, Chebyshev sample concentration, and feasible tracking)
is independent of any evaluative stance `V`; whenever `Target : V → Prop` admits a counter-stance
`v₀` (`¬ Target v₀`), `descLaw` cannot entail `Target`, and no `V`-independent certificate can be
both complete and sound for `Target`. -/
theorem spectralDiscoveryDoesNotEntailNorm {D V : Type*}
    (descLaw : D → Prop) (Target : V → Prop)
    {d : D} (hDesc : descLaw d) {v v₀ : V} (hYes : Target v) (hNo : ¬ Target v₀) :
    ParamIndep (fun (x : D) (_ : V) => descLaw x) ∧
    ¬ (∀ (x : D) (w : V), descLaw x → Target w) ∧
    ¬ ((∀ p : D × V, Target p.2 → descLaw p.1) ∧ (∀ p : D × V, descLaw p.1 → Target p.2)) := by
  have hInd : ParamIndep (fun (x : D) (_ : V) => descLaw x) := paramIndepOfDynamics descLaw
  refine ⟨hInd, hInd.cannotEntail (d := d) (v := v) hDesc hNo,
    (paramIndepRefutesClosedCert hInd (d := d) hYes hNo).2.2⟩

end Dao.Learning.Neural.NonlinearSpectralDiscovery
