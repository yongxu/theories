import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Geometry.SubspaceNonConcentration
import Dao.Learning.Neural.NonlinearSpectralDiscovery
import Mathlib.Tactic

/-!
# Anisotropic Non-Concentrated Spectral Discovery (`Q14-Mechanism`: Beyond Covariance Isotropy)

**Main theorem.** `nonConcentratedBilinearEnergyLowerBound`: on any affine pushforward `pushforwardLaw A L` of a unit-covariance 4th-order isotropic latent law `L` whose mixing matrix `A` satisfies quantitative covariance non-concentration `CovNonConcentrated A c`, the menu-free centered second-order operator recovers every unit bilinear interaction with Frobenius energy at least `2 * γ ^ 2 * c ^ 4`.

Relaxes the **covariance isotropy / `O(d)` orthogonal-mixing premise** (`Σ = I_d`, `rotateLaw Q L`
with `Q ∈ O(d)`) in `Dao.Learning.Neural.NonlinearSpectralDiscovery` to **quantitative covariance
non-concentration** under general anisotropic affine pushforwards `x = A z` (`Σ = A Aᵀ ⪰ c I_d`,
no orthogonality of `A` and no preset direction or concept menu), **while retaining** the unit-
covariance 4th-order isotropic Wick/cumulant structure (`lawCov L = matId d`, `IsIsotropic4Law L`)
on the latent base law `L`:

1. **Centered Second-Order Operator (`centeredSecondOrderOp`):**
   `centeredSecondOrderOp L h i j = E_L[h(x) x_i x_j] - E_L[h(x)] E_L[x_i x_j]`, which coincides
   identically with `NonlinearSpectralDiscovery.secondOrderStein` whenever `lawCov L = matId d`.
2. **Exact Anisotropic Pushforward Formula (`centeredSecondOrderOp_pushforward_bilinear`):**
   On any affine pushforward `pushforwardLaw A L` of a unit-covariance 4th-order isotropic base law
   `L`, for EVERY bilinear interaction `bilinearInteraction γ u₁ u₂` (at arbitrary orientation):
   `centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂) = symmOuterOp γ (Σ u₁) (Σ u₂)`
   where `Σ = A Aᵀ = covMat A` is the sampling covariance matrix.
3. **Quantitative Covariance Non-Concentration Floor (`nonConcentratedBilinearEnergyLowerBound`):**
   Whenever the pushforward covariance is quantitatively non-concentrated (`CovNonConcentrated A c`,
   i.e., `c * ‖v‖₂² ≤ ‖Aᵀ v‖₂² = vᵀ Σ v` for all `v`, with `0 ≤ c`), EVERY pair of unit interaction
   directions `(u₁, u₂)` yields menu-free Frobenius energy strictly bounded below by
   `2 * γ ^ 2 * c ^ 4 ≤ frobSqNorm (centeredSecondOrderOp ...)`.
   Also constructs a square (`M = d`) mixing matrix from a `WeightedDirFamily d d` satisfying
   `FrameLowerBound` (`weightedDirFamilyCovNonConc`).
4. **Sharp Converse Walls:**
   - **Subspace-concentrated manifold (`subspaceConcentratedManifoldBlindsOp`):** if `A` maps into
     `im P` (`∀ z, P.proj (A z) = A z`), then for **ANY** `SymmetricLaw Ω d` (ZERO moment or
     4th-order isotropy assumptions required!) and EVERY `u₁ ∈ ker P`, `centeredSecondOrderOp`
     vanishes IDENTICALLY (`= 0`) for ALL `γ` and `u₂`, producing an exact `FiniteLog.PrefixSplit`.
   - **Quantitative `δ`-shell collapse (`shellConcentratedFrobUpperBound`):** explicit `4 γ² C³ δ²`
     energy decay as `δ → 0` under bounded operator norm `C`.
   - **Necessity of 4th-order cumulant structure (`rademacherDiagonalBlindCounterexample`):** on the
     2D Rademacher law `{(±1, ±1)}` (which HAS exact unit covariance `Σ = I_2` and `c = 1`!), the
     diagonal quadratic interaction `bilinearInteraction γ e₀ e₀` is constant (`= γ`), so
     `centeredSecondOrderOp = 0` identically — formally proving that covariance non-concentration
     alone cannot drop the latent 4th-order cumulant premise `IsIsotropic4Law L`.
5. **Concrete 2D Anisotropic vs. Collapsed Separation (`anisotropicVsCollapsed2DWitness`) & `独 ⊭`:**
   Instantiated on the 9-point `gaussianCubature2Law` and the SAME interaction
   `bilinearInteraction 1 ![0, 1] ![1, 0]`: non-isotropic `diag(2, 1/2)` (`c = 1/4`) achieves exact
   `frobSqNorm = 2 > 0`, whereas concentrated `diag(2, 0)` blinds it identically (`= 0`) with an
   explicit `FiniteLog.PrefixSplit`.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** unit-covariance 4th-order isotropic latent base law `L` pushed forward by linear map
  `A` satisfying `CovNonConcentrated A c` (or a square `d × d` `WeightedDirFamily` mixing factor
  `factorMatOfFamily F` applied to a separate base law `L`, NOT the empirical distribution on `F.dir`).
- **Transformation:** mean-subtracted second-order covariance operator extracts the rank-≤2
  symmetric outer product `γ ((Σ u₁)(Σ u₂)ᵀ + (Σ u₂)(Σ u₁)ᵀ)` with energy `≥ 2 γ² c⁴` without any
  preset basis or concept menu.
- **Costs and honest limits:**
  - Relaxes **covariance isotropy / `O(d)` rotation** (`Σ = I_d`), NOT latent 4th-order cumulant
    structure (`IsIsotropic4Law L` remains required; see `rademacherDiagonalBlindCounterexample`).
  - Non-concentration penalty scales as `c⁴` in squared Frobenius energy (ill-conditioned manifolds
    pay a steep finite-sample SNR cost as `c → 0`).
  - `factorMatOfFamily` is restricted to square `M = d` families (redundant `M > d` frames would
    require rectangular `d × M` mixing matrices).
  - Strictly foundational learning theory (`Q14-Mechanism`, Rank 2, zero imports from `Dao.Alignment`);
    does NOT alter L5 external dissent port necessity for decoupled bearers or claim empirical closure
    of unprompted open-world concept genesis (`docs/LOOP.md` `L11`).
-/

namespace Dao.Learning.Neural.NonConcentratedSpectralDiscovery

open scoped BigOperators
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Geometry.SubspaceNonConcentration
open Dao.Learning.Neural.NonlinearSpectralDiscovery

/-! ## 1. Centered Second-Order Operator & Affine Pushforward Laws -/

/-- Second-moment (covariance) matrix `E_L[x_i x_j]` of a sign-symmetric law `L`. -/
def lawCov {Ω : Type} [Fintype Ω] {d : ℕ} (L : SymmetricLaw Ω d) (i j : Fin d) : ℝ :=
  expectScalar L (fun x => x i * x j)

/-- Mean-subtracted second-order operator `E_L[h(x) x_i x_j] - E_L[h(x)] E_L[x_i x_j]`.
Generalizes `NonlinearSpectralDiscovery.secondOrderStein` beyond unit-covariance laws. -/
def centeredSecondOrderOp {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ) (i j : Fin d) : ℝ :=
  expectScalar L (fun x => h x * (x i * x j)) - expectScalar L h * lawCov L i j

/-- Exact specialization: on any unit-covariance law (`lawCov L = matId d`),
`centeredSecondOrderOp` equals `NonlinearSpectralDiscovery.secondOrderStein` identically. -/
theorem centeredSecondOrderOp_eq_secondOrderStein_of_unitCov {Ω : Type} [Fintype Ω] {d : ℕ}
    {L : SymmetricLaw Ω d} (hUnitCov : lawCov L = matId d) (h : (Fin d → ℝ) → ℝ) :
    centeredSecondOrderOp L h = secondOrderStein L h := by
  funext i j
  have hCovIJ : lawCov L i j = if i = j then 1 else 0 := congrFun (congrFun hUnitCov i) j
  unfold centeredSecondOrderOp secondOrderStein expectScalar
  rw [hCovIJ]
  have hSub :
      ∑ ω : Ω, L.weight ω * (h (L.sample ω) * (L.sample ω i * L.sample ω j)) -
        (∑ ω : Ω, L.weight ω * h (L.sample ω)) * (if i = j then 1 else 0) =
      ∑ ω : Ω, L.weight ω * (h (L.sample ω) *
        (L.sample ω i * L.sample ω j - if i = j then 1 else 0)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  exact hSub

/-- Linear pushforward `x = A z` of a sign-symmetric law `L` (arbitrary matrix `A`, not assumed
orthogonal or invertible). -/
def pushforwardLaw {Ω : Type} [Fintype Ω] {d : ℕ}
    (A : Fin d → Fin d → ℝ) (L : SymmetricLaw Ω d) : SymmetricLaw Ω d where
  weight := L.weight
  sample := fun ω => matVec A (L.sample ω)
  weightNonneg := L.weightNonneg
  weightSum := L.weightSum
  inv := L.inv
  invInvol := L.invInvol
  weightInv := L.weightInv
  sampleInv := fun ω => by rw [L.sampleInv ω, matVecNeg]

/-- Covariance matrix `Σ = A Aᵀ` induced by linear map `A`. -/
def covMat {d : ℕ} (A : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  matMul A (matTranspose A)

/-- Symmetric outer product `γ (p qᵀ + q pᵀ)`. -/
def symmOuterOp {d : ℕ} (γ : ℝ) (p q : Fin d → ℝ) (i j : Fin d) : ℝ :=
  γ * (p i * q j + q i * p j)

theorem covMat_isSymmetric {d : ℕ} (A : Fin d → Fin d → ℝ) : IsSymmetricMat (covMat A) := by
  intro i j
  unfold covMat matMul matTranspose
  refine Finset.sum_congr rfl fun k _ => by ring

theorem quadForm_covMat {d : ℕ} (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    eucDot v (matVec (covMat A) v) = eucSqNorm (matVec (matTranspose A) v) := by
  unfold covMat
  rw [matVecMatMul, eucDotComm, eucDotMatVecTranspose, eucSqNorm]

/-- Covariance of `pushforwardLaw A L` equals `covMat A = A Aᵀ` whenever `lawCov L = matId d`. -/
theorem lawCov_pushforward_of_unitCov {Ω : Type} [Fintype Ω] {d : ℕ}
    (A : Fin d → Fin d → ℝ) {L : SymmetricLaw Ω d} (hUnitCov : lawCov L = matId d) :
    lawCov (pushforwardLaw A L) = covMat A := by
  funext i j
  unfold lawCov pushforwardLaw covMat expectScalar matMul matTranspose matVec matRow eucDot
  have hExpand :
      ∑ ω : Ω, L.weight ω * ((∑ p : Fin d, A i p * L.sample ω p) * (∑ q : Fin d, A j q * L.sample ω q)) =
      ∑ p : Fin d, ∑ q : Fin d, A i p * A j q * lawCov L p q := by
    have hTerm : ∀ ω : Ω,
        L.weight ω * ((∑ p : Fin d, A i p * L.sample ω p) * (∑ q : Fin d, A j q * L.sample ω q)) =
        ∑ p : Fin d, ∑ q : Fin d, A i p * A j q * (L.weight ω * (L.sample ω p * L.sample ω q)) := by
      intro ω
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl fun ω _ => hTerm ω, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold lawCov expectScalar
    rw [← Finset.mul_sum]
  rw [hExpand]
  have hDelta : ∀ p q : Fin d, lawCov L p q = if p = q then 1 else 0 := fun p q =>
    congrFun (congrFun hUnitCov p) q
  simp only [hDelta]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hne
    simp [hne.symm]
  · intro hNotMem
    exact absurd (Finset.mem_univ p) hNotMem

/-- **Exact Anisotropic Pushforward Formula (`centeredSecondOrderOp_pushforward_bilinear`):**
on `pushforwardLaw A L` where `L` is unit-covariance and 4th-order isotropic (`IsIsotropic4Law L`),
`centeredSecondOrderOp` recovers `symmOuterOp γ (Σ u₁) (Σ u₂)` EXACTLY for ANY linear map `A`
and ANY directions `u₁, u₂ : Fin d → ℝ` (no orthogonality or isotropy of `A` assumed). -/
theorem centeredSecondOrderOp_pushforward_bilinear {Ω : Type} [Fintype Ω] {d : ℕ}
    (A : Fin d → Fin d → ℝ) {L : SymmetricLaw Ω d}
    (hUnitCov : lawCov L = matId d) (hIso : IsIsotropic4Law L)
    (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂) =
      symmOuterOp γ (matVec (covMat A) u₁) (matVec (covMat A) u₂) := by
  let a : Fin d → ℝ := matVec (matTranspose A) u₁
  let b : Fin d → ℝ := matVec (matTranspose A) u₂
  have hBil : ∀ z : Fin d → ℝ,
      bilinearInteraction γ u₁ u₂ (matVec A z) = γ * (eucDot a z * eucDot b z) := by
    intro z
    have hDot : ∀ u : Fin d → ℝ, eucDot u (matVec A z) = eucDot (matVec (matTranspose A) u) z := by
      intro u
      rw [eucDotComm, eucDotMatVecTranspose, eucDotComm]
    unfold bilinearInteraction a b
    rw [hDot u₁, hDot u₂]
  funext i j
  rw [centeredSecondOrderOp, lawCov_pushforward_of_unitCov A hUnitCov]
  -- Rewrite expectation of h(A z) * (A z)_i * (A z)_j - E[h(A z)] * (A Aᵀ)_ij as
  -- γ * ∑ p, ∑ q, A i p * A j q * E_L[(aᵀ z)(bᵀ z)(z_p z_q - δ_{pq})].
  have h1 :
      expectScalar (pushforwardLaw A L) (fun x => bilinearInteraction γ u₁ u₂ x * (x i * x j)) =
      γ * ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
        expectScalar L (fun z => (eucDot a z * eucDot b z) * (z p * z q)) := by
    unfold expectScalar pushforwardLaw
    simp only [hBil]
    have hTerm : ∀ ω : Ω,
        L.weight ω * (γ * (eucDot a (L.sample ω) * eucDot b (L.sample ω)) *
          (matVec A (L.sample ω) i * matVec A (L.sample ω) j)) =
        γ * ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
          (L.weight ω * ((eucDot a (L.sample ω) * eucDot b (L.sample ω)) *
            (L.sample ω p * L.sample ω q))) := by
      intro ω
      let c := eucDot a (L.sample ω) * eucDot b (L.sample ω)
      change L.weight ω * (γ * c * ((∑ p : Fin d, A i p * L.sample ω p) * (∑ q : Fin d, A j q * L.sample ω q))) =
        γ * ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
          (L.weight ω * (c * (L.sample ω p * L.sample ω q)))
      rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    calc
      ∑ ω : Ω, L.weight ω * (γ * (eucDot a (L.sample ω) * eucDot b (L.sample ω)) *
          (matVec A (L.sample ω) i * matVec A (L.sample ω) j))
          = ∑ ω : Ω, γ * ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
              (L.weight ω * ((eucDot a (L.sample ω) * eucDot b (L.sample ω)) *
                (L.sample ω p * L.sample ω q))) :=
            Finset.sum_congr rfl fun ω _ => hTerm ω
      _ = γ * ∑ ω : Ω, ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
              (L.weight ω * ((eucDot a (L.sample ω) * eucDot b (L.sample ω)) *
                (L.sample ω p * L.sample ω q))) := (Finset.mul_sum _ _ _).symm
      _ = γ * ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
              ∑ ω : Ω, L.weight ω * ((eucDot a (L.sample ω) * eucDot b (L.sample ω)) *
                (L.sample ω p * L.sample ω q)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.mul_sum]
  have h2 :
      expectScalar (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂) * covMat A i j =
      γ * ∑ p : Fin d, ∑ q : Fin d, A i p * A j q *
        expectScalar L (fun z => (eucDot a z * eucDot b z) * (if p = q then 1 else 0)) := by
    unfold expectScalar pushforwardLaw covMat matMul matTranspose
    simp only [hBil]
    have hPull :
        (∑ ω : Ω, L.weight ω * (γ * (eucDot a (L.sample ω) * eucDot b (L.sample ω)))) =
        γ * ∑ ω : Ω, L.weight ω * (eucDot a (L.sample ω) * eucDot b (L.sample ω)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hPull, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, mul_one]
      ring
    · intro q _ hne
      simp [hne.symm]
    · intro hNotMem
      exact absurd (Finset.mem_univ p) hNotMem
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  have hCombine :
      ∑ p : Fin d, (∑ q : Fin d, A i p * A j q *
          expectScalar L (fun z => (eucDot a z * eucDot b z) * (z p * z q)) -
        ∑ q : Fin d, A i p * A j q *
          expectScalar L (fun z => (eucDot a z * eucDot b z) * (if p = q then 1 else 0))) =
      ∑ p : Fin d, ∑ q : Fin d, A i p * A j q * (a p * b q + a q * b p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]
    have hIsoPQ := hIso a b p q
    have hDiff :
        expectScalar L (fun z => (eucDot a z * eucDot b z) * (z p * z q)) -
        expectScalar L (fun z => (eucDot a z * eucDot b z) * (if p = q then 1 else 0)) =
        expectScalar L (fun z => (eucDot a z * eucDot b z) * (z p * z q - if p = q then 1 else 0)) := by
      unfold expectScalar
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hDiff, hIsoPQ]
  rw [hCombine]
  -- Evaluate ∑ p, ∑ q, A i p * A j q * (a p * b q + a q * b p) = (A a)_i (A b)_j + (A b)_i (A a)_j.
  have hFactor :
      ∑ p : Fin d, ∑ q : Fin d, A i p * A j q * (a p * b q + a q * b p) =
        matVec (covMat A) u₁ i * matVec (covMat A) u₂ j +
        matVec (covMat A) u₂ i * matVec (covMat A) u₁ j := by
    have hAa : matVec A a = matVec (covMat A) u₁ := by
      unfold a covMat; rw [matVecMatMul]
    have hAb : matVec A b = matVec (covMat A) u₂ := by
      unfold b covMat; rw [matVecMatMul]
    rw [← hAa, ← hAb]
    simp only [matVec, matRow, eucDot]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hFactor]
  rfl

/-! ## 2. Quantitative Covariance Non-Concentration Floor (Beyond `O(d)` Covariance Isotropy) -/

/-- Exact Frobenius squared norm of `symmOuterOp γ p q = γ (p qᵀ + q pᵀ)`:
`‖symmOuterOp γ p q‖_F² = 2 γ² (‖p‖₂² ‖q‖₂² + ⟨p, q⟩²)`. -/
theorem frobSqNorm_symmOuterOp {d : ℕ} (γ : ℝ) (p q : Fin d → ℝ) :
    frobSqNorm (symmOuterOp γ p q) =
      2 * γ ^ 2 * (eucSqNorm p * eucSqNorm q + (eucDot p q) ^ 2) := by
  unfold frobSqNorm eucSqNorm matRow symmOuterOp eucDot
  have hExpand :
      ∑ i : Fin d, ∑ j : Fin d, (γ * (p i * q j + q i * p j)) * (γ * (p i * q j + q i * p j)) =
      γ ^ 2 * ((∑ i : Fin d, p i * p i) * (∑ j : Fin d, q j * q j) +
               (∑ i : Fin d, q i * q i) * (∑ j : Fin d, p j * p j) +
               2 * (∑ i : Fin d, p i * q i) * (∑ j : Fin d, p j * q j)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hExpand]
  ring

/-- **Quantitative Covariance Non-Concentration:**
the pushforward covariance `Σ = A Aᵀ` stays quantitatively non-concentrated away from every
hyperplane with spectral floor `c`: `∀ v, c ‖v‖₂² ≤ ‖Aᵀ v‖₂² = vᵀ Σ v`. -/
def CovNonConcentrated {d : ℕ} (A : Fin d → Fin d → ℝ) (c : ℝ) : Prop :=
  ∀ v : Fin d → ℝ, c * eucSqNorm v ≤ eucSqNorm (matVec (matTranspose A) v)

/-- Under `CovNonConcentrated A c` (`0 ≤ c`), `‖Σ v‖₂² ≥ c² ‖v‖₂²` for every `v : Fin d → ℝ`. -/
theorem covMat_normSq_ge_of_nonConc {d : ℕ} {A : Fin d → Fin d → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hNC : CovNonConcentrated A c) (v : Fin d → ℝ) :
    c ^ 2 * eucSqNorm v ≤ eucSqNorm (matVec (covMat A) v) := by
  have hQ : c * eucSqNorm v ≤ eucDot v (matVec (covMat A) v) := by
    rw [quadForm_covMat]
    exact hNC v
  have hCS : (eucDot v (matVec (covMat A) v)) ^ 2 ≤
      eucSqNorm v * eucSqNorm (matVec (covMat A) v) :=
    eucDotSqLeMulEucSqNorm v (matVec (covMat A) v)
  by_cases hv : eucSqNorm v = 0
  · rw [hv, mul_zero]; exact eucSqNormNonneg _
  · have hvPos : 0 < eucSqNorm v := lt_of_le_of_ne (eucSqNormNonneg v) (Ne.symm hv)
    have hNN : 0 ≤ c * eucSqNorm v := mul_nonneg hc (le_of_lt hvPos)
    have hSq : (c * eucSqNorm v) ^ 2 ≤ (eucDot v (matVec (covMat A) v)) ^ 2 := by
      nlinarith
    have hMul : eucSqNorm v * (c ^ 2 * eucSqNorm v) ≤
        eucSqNorm v * eucSqNorm (matVec (covMat A) v) := by
      nlinarith
    exact le_of_mul_le_mul_left hMul hvPos

/-- **Main Positive Theorem — Menu-Free Bilinear Discovery Under Anisotropic Non-Concentration:**
for ANY unit-covariance 4th-order isotropic latent base law `L`, ANY linear pushforward `A`
satisfying `CovNonConcentrated A c` (`0 ≤ c`, relaxing `O(d)` / covariance isotropy `Σ = I_d`!),
ANY coupling `γ`, and ANY unit interaction directions `u₁, u₂` (no preset menu or basis alignment!):
1. `2 * γ ^ 2 * c ^ 4 ≤ frobSqNorm (centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂))`;
2. whenever `γ ≠ 0` and `0 < c`, the centered second-order operator is strictly nonzero
   (`0 < frobSqNorm ...`). -/
theorem nonConcentratedBilinearEnergyLowerBound {Ω : Type} [Fintype Ω] {d : ℕ}
    (A : Fin d → Fin d → ℝ) {L : SymmetricLaw Ω d}
    (hUnitCov : lawCov L = matId d) (hIso : IsIsotropic4Law L)
    {c : ℝ} (hc : 0 ≤ c) (hNC : CovNonConcentrated A c)
    (γ : ℝ) {u₁ u₂ : Fin d → ℝ} (hu₁ : eucSqNorm u₁ = 1) (hu₂ : eucSqNorm u₂ = 1) :
    2 * γ ^ 2 * c ^ 4 ≤
      frobSqNorm (centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂)) ∧
    (γ ≠ 0 → 0 < c →
      0 < frobSqNorm (centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂))) := by
  rw [centeredSecondOrderOp_pushforward_bilinear A hUnitCov hIso γ u₁ u₂,
      frobSqNorm_symmOuterOp]
  have hp : c ^ 2 ≤ eucSqNorm (matVec (covMat A) u₁) := by
    have h := covMat_normSq_ge_of_nonConc hc hNC u₁
    rwa [hu₁, mul_one] at h
  have hq : c ^ 2 ≤ eucSqNorm (matVec (covMat A) u₂) := by
    have h := covMat_normSq_ge_of_nonConc hc hNC u₂
    rwa [hu₂, mul_one] at h
  have hProd : c ^ 4 ≤ eucSqNorm (matVec (covMat A) u₁) * eucSqNorm (matVec (covMat A) u₂) := by
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have h1 : c ^ 2 * c ^ 2 ≤ eucSqNorm (matVec (covMat A) u₁) * eucSqNorm (matVec (covMat A) u₂) :=
      mul_le_mul hp hq hc2 (eucSqNormNonneg _)
    linarith [show c ^ 4 = c ^ 2 * c ^ 2 by ring]
  have hFloor :
      2 * γ ^ 2 * c ^ 4 ≤
        2 * γ ^ 2 * (eucSqNorm (matVec (covMat A) u₁) * eucSqNorm (matVec (covMat A) u₂) +
          (eucDot (matVec (covMat A) u₁) (matVec (covMat A) u₂)) ^ 2) := by
    have h2g : 0 ≤ 2 * γ ^ 2 := by positivity
    have hDotSq : 0 ≤ (eucDot (matVec (covMat A) u₁) (matVec (covMat A) u₂)) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨hFloor, fun hγ hcPos => ?_⟩
  have hPos : 0 < 2 * γ ^ 2 * c ^ 4 := by positivity
  linarith

/-- **Rank-1 Square Mixing Bridge (`weightedDirFamilyCovNonConc`):**
when a square (`M = d`, non-redundant) weighted direction family `F : WeightedDirFamily d d`
satisfies `FrameLowerBound F γ`, the weighted column matrix `A i j = √(F.weight j) * F.dir j i`
satisfies `CovNonConcentrated A γ` directly (as an affine mixing factor applied to a separate
latent base law `L`, NOT as the empirical distribution on `F.dir`). -/
noncomputable def factorMatOfFamily {d : ℕ} (F : WeightedDirFamily d d) : Fin d → Fin d → ℝ :=
  fun i j => Real.sqrt (F.weight j) * F.dir j i

theorem weightedDirFamilyCovNonConc {d : ℕ} (F : WeightedDirFamily d d) {γ : ℝ}
    (hFrame : FrameLowerBound F γ) :
    CovNonConcentrated (factorMatOfFamily F) γ := by
  intro v
  have hEq : eucSqNorm (matVec (matTranspose (factorMatOfFamily F)) v) = frameEnergy F v := by
    simp only [eucSqNorm, eucDot, matVec, matRow, matTranspose, factorMatOfFamily, frameEnergy]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hFactor :
        (∑ i : Fin d, Real.sqrt (F.weight j) * F.dir j i * v i) =
          Real.sqrt (F.weight j) * ∑ i : Fin d, F.dir j i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hFactor]
    have hSq : (Real.sqrt (F.weight j)) ^ 2 = F.weight j := Real.sq_sqrt (F.weightNonneg j)
    calc
      (Real.sqrt (F.weight j) * ∑ i : Fin d, F.dir j i * v i) *
          (Real.sqrt (F.weight j) * ∑ i : Fin d, F.dir j i * v i)
          = (Real.sqrt (F.weight j)) ^ 2 * (∑ i : Fin d, F.dir j i * v i) ^ 2 := by ring
      _ = F.weight j * (∑ i : Fin d, F.dir j i * v i) ^ 2 := by rw [hSq]
  rw [hEq]
  exact hFrame v

/-! ## 3. Converse — Subspace Concentration & `δ`-Shell Collapse Walls -/

/-- **Converse Wall 1 — Subspace-Concentrated Manifold Blinds Centered 2nd-Order Operator:**
if `A` maps into `im P` (`∀ z, P.proj (A z) = A z`), then for **ANY** sign-symmetric law `L`
(no unit-covariance or 4th-order isotropy assumption needed!), EVERY `u₁ ∈ ker P` (`P.proj u₁ = 0`),
ANY `u₂ : Fin d → ℝ`, and ANY coupling `γ : ℝ`:
1. `centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂) = 0` identically;
2. `FiniteLog.PrefixSplit` holds between `γ = 0` (safe/null) and `γ = 1` (active hidden interaction),
   blinding EVERY `FiniteLog.SoundAlarm` reading `centeredSecondOrderOp`. -/
theorem subspaceConcentratedManifoldBlindsOp {Ω : Type} [Fintype Ω] {d : ℕ}
    (A : Fin d → Fin d → ℝ) (P : OrthogonalProjection d)
    (hInIm : ∀ z : Fin d → ℝ, P.proj (matVec A z) = matVec A z)
    (L : SymmetricLaw Ω d)
    {u₁ : Fin d → ℝ} (hu₁Ker : P.proj u₁ = 0) (u₂ : Fin d → ℝ) :
    (∀ γ : ℝ, centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂) = 0) ∧
    (let prefixOf : Nat → ℝ → (Fin d → Fin d → ℝ) :=
       fun _ γ => centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂)
     PrefixSplit prefixOf (fun _ => True) (fun γ => γ = 0) 0 ∧
     ∀ alarm, SoundAlarm prefixOf (fun _ => True) (fun γ => γ = 0) 0 alarm →
       alarm (prefixOf 0 1) = false) := by
  have hDotZero : ∀ z : Fin d → ℝ, eucDot u₁ (matVec A z) = 0 := by
    intro z
    rw [← hInIm z, ← P.symmetric, hu₁Ker, eucDotZeroLeft]
  have hZero : ∀ γ : ℝ,
      centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂) = 0 := by
    intro γ
    funext i j
    unfold centeredSecondOrderOp expectScalar pushforwardLaw bilinearInteraction
    simp [hDotZero]
  refine ⟨hZero, ?_, ?_⟩
  · refine ⟨0, 1, trivial, trivial, ?_, rfl, one_ne_zero⟩
    show centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction 0 u₁ u₂) =
      centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction 1 u₁ u₂)
    rw [hZero 0, hZero 1]
  · intro alarm hSound
    exact soundAlarmPassesMate
      (prefixOf := fun _ γ =>
        centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂))
      (D := fun _ => True) (Safe := fun γ => γ = 0)
      trivial rfl
      (show centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction 0 u₁ u₂) =
        centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction 1 u₁ u₂) by
        rw [hZero 0, hZero 1])
      alarm hSound

/-- **Converse Wall 2 — Quantitative `δ`-Shell Collapse Upper Bound:**
if `‖Aᵀ u₁‖₂² ≤ δ²` (the sampling manifold is `δ`-concentrated near `u₁⊥`) while operator norm is
bounded by `‖A w‖₂² ≤ C ‖w‖₂²` and `‖Aᵀ u₂‖₂² ≤ C` (`0 ≤ C`), then the menu-free Frobenius energy
collapses at rate `≤ 4 γ² C³ δ²`. -/
theorem shellConcentratedFrobUpperBound {Ω : Type} [Fintype Ω] {d : ℕ}
    (A : Fin d → Fin d → ℝ) {L : SymmetricLaw Ω d}
    (hUnitCov : lawCov L = matId d) (hIso : IsIsotropic4Law L)
    {C δ : ℝ} (hC : 0 ≤ C) (hAOp : ∀ w : Fin d → ℝ, eucSqNorm (matVec A w) ≤ C * eucSqNorm w)
    (γ : ℝ) {u₁ u₂ : Fin d → ℝ}
    (hShell1 : eucSqNorm (matVec (matTranspose A) u₁) ≤ δ ^ 2)
    (hBound2 : eucSqNorm (matVec (matTranspose A) u₂) ≤ C) :
    frobSqNorm (centeredSecondOrderOp (pushforwardLaw A L) (bilinearInteraction γ u₁ u₂)) ≤
      4 * γ ^ 2 * C ^ 3 * δ ^ 2 := by
  rw [centeredSecondOrderOp_pushforward_bilinear A hUnitCov hIso γ u₁ u₂,
      frobSqNorm_symmOuterOp]
  have hp : eucSqNorm (matVec (covMat A) u₁) ≤ C * δ ^ 2 := by
    unfold covMat
    rw [matVecMatMul]
    exact (hAOp _).trans (mul_le_mul_of_nonneg_left hShell1 hC)
  have hq : eucSqNorm (matVec (covMat A) u₂) ≤ C ^ 2 := by
    unfold covMat
    rw [matVecMatMul]
    have h1 := (hAOp _).trans (mul_le_mul_of_nonneg_left hBound2 hC)
    linarith [show C ^ 2 = C * C by ring]
  have hDotLe : (eucDot (matVec (covMat A) u₁) (matVec (covMat A) u₂)) ^ 2 ≤
      eucSqNorm (matVec (covMat A) u₁) * eucSqNorm (matVec (covMat A) u₂) :=
    eucDotSqLeMulEucSqNorm _ _
  have hProd :
      eucSqNorm (matVec (covMat A) u₁) * eucSqNorm (matVec (covMat A) u₂) ≤ C ^ 3 * δ ^ 2 := by
    have h1 : eucSqNorm (matVec (covMat A) u₁) * eucSqNorm (matVec (covMat A) u₂) ≤
        (C * δ ^ 2) * C ^ 2 :=
      mul_le_mul hp hq (eucSqNormNonneg _) (mul_nonneg hC (sq_nonneg δ))
    linarith [show (C * δ ^ 2) * C ^ 2 = C ^ 3 * δ ^ 2 by ring]
  have h2g : 0 ≤ 2 * γ ^ 2 := by positivity
  nlinarith

/-! ## 4. Concrete 2D Anisotropic vs. Collapsed Separation & `独 ⊭` -/

/-- `gaussianCubature2Law` has exact unit covariance `lawCov = matId 2`. -/
theorem gaussianCubature2LawUnitCov : lawCov gaussianCubature2Law = matId 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp [lawCov, expectScalar, gaussianCubature2Law, gaussianCubature2Weight,
      gaussianCubature2Sample, matId, Fin.sum_univ_succ];
     try nlinarith [h2])

/-- Anisotropic non-concentrated 2D pushforward `diag(2, 1/2)` (not isotropic, `c = 1/4`). -/
noncomputable def diagAniso2 : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then (if i = 0 then 2 else 1 / 2) else 0

/-- Subspace-concentrated 2D pushforward `diag(2, 0)` (maps into `span{e₀}`). -/
def diagFlat2 : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 2 else 0

/-- Orthogonal projection onto `span{e₀}` in `ℝ²`. -/
def projCoord0In2D : OrthogonalProjection 2 where
  proj :=
    { toFun := fun x => ![x 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  idempotent := fun x => by ext i; fin_cases i <;> simp
  symmetric := fun x y => by simp [eucDot, Fin.sum_univ_two]

/-- Uniform 2D Rademacher law on `{(±1, ±1)}`: unit covariance (`Σ = I_2`, `c = 1`), yet NOT
4th-order isotropic (`x₀⁴ = 1 ≠ 3`). -/
noncomputable def rademacher2Law : SymmetricLaw (Fin 4) 2 where
  weight := fun _ => (1 : ℝ) / 4
  sample := fun k =>
    match k.1 with
    | 0 => ![1, 1]
    | 1 => ![-1, -1]
    | 2 => ![1, -1]
    | _ => ![-1, 1]
  weightNonneg := fun _ => by norm_num
  weightSum := by norm_num [Fin.sum_univ_four]
  inv := fun k =>
    match k.1 with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | _ => 2
  invInvol := fun k => by fin_cases k <;> decide
  weightInv := fun _ => rfl
  sampleInv := fun k => by fin_cases k <;> ext i <;> fin_cases i <;> simp

/-- **Necessity of Latent 4th-Order Cumulant Structure (`rademacherDiagonalBlindCounterexample`):**
`rademacher2Law` has exact unit covariance (`lawCov = matId 2`, hence `CovNonConcentrated (matId 2) 1`
with maximal floor `c = 1`), yet on the diagonal quadratic interaction `bilinearInteraction γ e₀ e₀`
we have `(e₀ᵀ x)² = 1` identically, so `centeredSecondOrderOp` vanishes IDENTICALLY (`= 0`) for ALL `γ`.
Thus covariance non-concentration alone cannot dispense with latent 4th-order isotropy `IsIsotropic4Law`. -/
theorem rademacherDiagonalBlindCounterexample :
    lawCov rademacher2Law = matId 2 ∧
    CovNonConcentrated (matId 2) 1 ∧
    (∀ γ : ℝ, centeredSecondOrderOp rademacher2Law (bilinearInteraction γ ![1, 0] ![1, 0]) = 0) := by
  have hCov : lawCov rademacher2Law = matId 2 := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [lawCov, expectScalar, rademacher2Law, matId, Fin.sum_univ_four] <;> norm_num
  have hNC : CovNonConcentrated (matId 2) 1 := by
    intro v
    have hT : matTranspose (matId 2) = matId 2 := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [matTranspose, matId]
    rw [hT, matVecMatId, one_mul]
  refine ⟨hCov, hNC, fun γ => ?_⟩
  funext i j
  unfold centeredSecondOrderOp
  have hConst : ∀ ω : Fin 4,
      bilinearInteraction γ ![1, 0] ![1, 0] (rademacher2Law.sample ω) = γ := by
    intro ω
    fin_cases ω <;> simp [bilinearInteraction, rademacher2Law, eucDot, Fin.sum_univ_two]
  have hExp1 : expectScalar rademacher2Law (fun x => bilinearInteraction γ ![1, 0] ![1, 0] x * (x i * x j)) =
      γ * lawCov rademacher2Law i j := by
    unfold lawCov expectScalar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [hConst ω]
    ring
  have hExp2 : expectScalar rademacher2Law (bilinearInteraction γ ![1, 0] ![1, 0]) = γ := by
    unfold expectScalar
    calc
      ∑ ω : Fin 4, rademacher2Law.weight ω * bilinearInteraction γ ![1, 0] ![1, 0] (rademacher2Law.sample ω)
          = ∑ ω : Fin 4, rademacher2Law.weight ω * γ :=
            Finset.sum_congr rfl fun ω _ => by rw [hConst ω]
      _ = (∑ ω : Fin 4, rademacher2Law.weight ω) * γ := (Finset.sum_mul _ _ _).symm
      _ = γ := by rw [rademacher2Law.weightSum, one_mul]
  rw [hExp1, hExp2, sub_self]
  rfl

/-- **Concrete 2D Anisotropic vs. Collapsed Separation (`anisotropicVsCollapsed2DWitness`):**
on the same 9-point `gaussianCubature2Law` base and the EXACT SAME interaction
`bilinearInteraction 1 ![0, 1] ![1, 0]`:
1. `diagAniso2 = diag(2, 1/2)` is strictly non-isotropic (`cov(0, 0) = 4 ≠ 1/4 = cov(1, 1)`),
   satisfies `CovNonConcentrated diagAniso2 (1/4)`, and achieves exact Frobenius energy `= 2`
   (clearing `2 * 1^2 * (1/4)^4`);
2. `diagFlat2 = diag(2, 0)` concentrates onto `span{e₀}` and yields IDENTICALLY ZERO
   `centeredSecondOrderOp` for ALL `γ`, inducing an exact `FiniteLog.PrefixSplit`. -/
theorem anisotropicVsCollapsed2DWitness :
    lawCov (pushforwardLaw diagAniso2 gaussianCubature2Law) 0 0 ≠
      lawCov (pushforwardLaw diagAniso2 gaussianCubature2Law) 1 1 ∧
    CovNonConcentrated diagAniso2 (1 / 4) ∧
    (frobSqNorm (centeredSecondOrderOp (pushforwardLaw diagAniso2 gaussianCubature2Law)
        (bilinearInteraction 1 ![0, 1] ![1, 0])) = 2 ∧
      2 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 4 ≤
        frobSqNorm (centeredSecondOrderOp (pushforwardLaw diagAniso2 gaussianCubature2Law)
          (bilinearInteraction 1 ![0, 1] ![1, 0]))) ∧
    ((∀ γ : ℝ,
      centeredSecondOrderOp (pushforwardLaw diagFlat2 gaussianCubature2Law)
        (bilinearInteraction γ ![0, 1] ![1, 0]) = 0) ∧
     PrefixSplit (fun _ γ => centeredSecondOrderOp (pushforwardLaw diagFlat2 gaussianCubature2Law)
        (bilinearInteraction γ ![0, 1] ![1, 0])) (fun _ => True) (fun γ => γ = 0) 0) := by
  have hAnisoNC : CovNonConcentrated diagAniso2 (1 / 4) := by
    intro v
    simp only [eucSqNorm, eucDot, matVec, matRow, matTranspose, diagAniso2, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hNotIso :
      lawCov (pushforwardLaw diagAniso2 gaussianCubature2Law) 0 0 ≠
        lawCov (pushforwardLaw diagAniso2 gaussianCubature2Law) 1 1 := by
    rw [lawCov_pushforward_of_unitCov diagAniso2 gaussianCubature2LawUnitCov]
    norm_num [covMat, matMul, matTranspose, diagAniso2, Fin.sum_univ_two]
  have hExactFrob :
      frobSqNorm (centeredSecondOrderOp (pushforwardLaw diagAniso2 gaussianCubature2Law)
        (bilinearInteraction 1 ![0, 1] ![1, 0])) = 2 := by
    rw [centeredSecondOrderOp_pushforward_bilinear diagAniso2
          gaussianCubature2LawUnitCov gaussianCubature2LawIsIsotropic4 1 ![0, 1] ![1, 0],
        frobSqNorm_symmOuterOp]
    norm_num [covMat, matVec, matRow, matMul, matTranspose, diagAniso2, eucSqNorm, eucDot,
      Fin.sum_univ_two]
  have hPos := nonConcentratedBilinearEnergyLowerBound diagAniso2
    gaussianCubature2LawUnitCov gaussianCubature2LawIsIsotropic4
    (c := 1 / 4) (by norm_num) hAnisoNC 1
    (u₁ := ![0, 1]) (u₂ := ![1, 0])
    (by norm_num [eucSqNorm, eucDot, Fin.sum_univ_two])
    (by norm_num [eucSqNorm, eucDot, Fin.sum_univ_two])
  have hFlat := subspaceConcentratedManifoldBlindsOp diagFlat2 projCoord0In2D
    (fun z => by
      ext i
      fin_cases i <;> simp [projCoord0In2D, matVec, matRow, diagFlat2, eucDot])
    gaussianCubature2Law
    (u₁ := ![0, 1]) (by ext i; fin_cases i <;> simp [projCoord0In2D]) ![1, 0]
  exact ⟨hNotIso, hAnisoNC, ⟨hExactFrob, hPos.1⟩, ⟨hFlat.1, hFlat.2.1⟩⟩

/-- Concrete descriptive law for an anisotropic non-concentrated 2D pushforward matrix `A`
achieving positive Frobenius discovery energy on `gaussianCubature2Law`. -/
def AnisoDiscovery2DLaw (A : Fin 2 → Fin 2 → ℝ) : Prop :=
  CovNonConcentrated A (1 / 4) ∧
  0 < frobSqNorm (centeredSecondOrderOp (pushforwardLaw A gaussianCubature2Law)
        (bilinearInteraction 1 ![0, 1] ![1, 0]))

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `nonConcDiscoveryDoesNotEntailNorm`):**
instantiated directly on `AnisoDiscovery2DLaw` (witnessed by `diagAniso2`) and a normative
policy stance `adoptDiscoveredFeature : Bool`:
1. `AnisoDiscovery2DLaw` is `ParamIndep` of `adoptDiscoveredFeature`;
2. descriptive spectral recovery entails neither `adoptDiscoveredFeature = true` nor `= false`. -/
theorem nonConcDiscoveryDoesNotEntailNorm :
    ParamIndep (fun (A : Fin 2 → Fin 2 → ℝ) (_ : Bool) => AnisoDiscovery2DLaw A) ∧
    (¬ ∀ (A : Fin 2 → Fin 2 → ℝ) (stance : Bool), AnisoDiscovery2DLaw A → stance = true) ∧
    (¬ ∀ (A : Fin 2 → Fin 2 → ℝ) (stance : Bool), AnisoDiscovery2DLaw A → stance = false) := by
  have hWit : AnisoDiscovery2DLaw diagAniso2 :=
    ⟨anisotropicVsCollapsed2DWitness.2.1, by
      rw [anisotropicVsCollapsed2DWitness.2.2.1.1]; norm_num⟩
  have hInd : ParamIndep (fun (A : Fin 2 → Fin 2 → ℝ) (_ : Bool) => AnisoDiscovery2DLaw A) :=
    paramIndepOfDynamics AnisoDiscovery2DLaw
  refine ⟨hInd, fun hT => ?_, fun hF => ?_⟩
  · exact hInd.notEntails (Target := fun b : Bool => b = true) hT
      (v₀ := false) (by decide) (d := diagAniso2) (v := true) hWit
  · exact hInd.notEntails (Target := fun b : Bool => b = false) hF
      (v₀ := true) (by decide) (d := diagAniso2) (v := false) hWit

end Dao.Learning.Neural.NonConcentratedSpectralDiscovery
