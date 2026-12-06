import ContinuousConceptEmergence.StageBoundaryCore
import RealDynamics.FrobeniusResidual
import ConstructiveSynthesis.VilleSupermartingale
import Mathlib.Tactic

/-!
# Nonlinear Spectral Emergence, Degree-3 Blindness, & Finite-SNR Ville Phase Boundary (`ContinuousConceptEmergence.NonlinearSpectralBridge`)

Wave B1 (`CCE1`, Row `CCE1`, `order: 219`), 6 December 2026. L2 Mathlib module (standard Lean 3
axioms `propext`, `Classical.choice`, `Quot.sound` only; zero L3 imports; zero deprecated
`FiniteProbKrylov` / `ObservationalFidelity` compat-alias imports; zero `sorry`, zero
`private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS` in declarations).

Formalizes the Stage-0 nonlinear concept emergence theorems and kill walls of `TC1`
(`experiments/nonlinear-concept-emergence-lab/{PROTOCOL.md,RESULTS.md,FREEZE-SPEC.json}`):

1. **Stage-0 First-Order Linear Blindness (`even_interaction_first_order_blind`,
   `bilinear_first_order_blind`):**
   - Under ANY sign-symmetric finite law `SymmetricLaw Ω d` (`sample (inv ω) = -sample ω`), every
     even nonlinear interaction `h (-x) = h x` — in particular the bilinear interaction
     `h*(x) = γ ⟨u₁, x⟩ ⟨u₂, x⟩` (`R_NONLINEAR_INTERACTION`) — has identically vanishing 1st-order
     linear projection `firstOrderMean L h = 0`, rendering linear `O(1)` detectors provably blind.
2. **2nd-Order Stein Rank-2 Spectral Eigengap & Orthogonal-Rotation Invariance
   (`wPlusMinus_orthonormal`, `steinRank2Op_eq_bilinear_symm`, `quadConcept_recovers_bilinear`,
   `steinRank2Op_spectral_eigengap`, `steinRank2Op_orthogonal_invariant`):**
   - For orthonormal `u₁ ⊥ u₂`, `w₊ = (u₁ + u₂) / √2`, `w₋ = (u₁ - u₂) / √2` are orthonormal,
     the rank-2 Stein operator `M_⊥ = γ (w₊ w₊ᵀ - w₋ w₋ᵀ)` recovers `γ (u₁ u₂ᵀ + u₂ u₁ᵀ)`,
     the quadratic concept `φ_nl(x) = (1/2)(⟨w₊, x⟩² - ⟨w₋, x⟩²)` recovers `⟨u₁, x⟩ ⟨u₂, x⟩`,
     `M_⊥` has exact eigenvalues `{+γ, -γ}` on `{w₊, w₋}` and exact eigenvalue `0` on every vector
     orthogonal to `span(w₊, w₋)` (strictly separating signal from benign nuisance cones `H1`/`H2`),
     `frobSqNorm M_⊥ = 2 γ²`, and conjugation `Q M_⊥ Qᵀ` under ANY orthogonal rotation `Q`
     preserves all eigenvalues, the spectral eigengap, and the Frobenius energy identically.
3. **Degree-3 Odd-Polynomial Spectral Blindness Wall (`odd_interaction_second_order_stein_blind`,
   `cubic_second_order_stein_blind`, `rademacher3_stage0_separation_and_degree3_wall`):**
   - Every odd interaction `h (-x) = -h x` — in particular the 3-way cubic
     `h₃(x) = γ₃ ⟨u₁, x⟩ ⟨u₂, x⟩ ⟨u₃, x⟩` (`W_DEGREE3_HIGHER_ORDER`) — vanishes identically in the
     2nd-order Stein tensor (`secondOrderStein L h = 0`, `frobSqNorm = 0`).
   - On the concrete 8-point isotropic 3D Rademacher law `rademacher3Law`, proves simultaneously:
     * `R_NONLINEAR_INTERACTION`: `firstOrderMean = 0`, `secondOrderStein = steinRank2Op γ w₊ w₋`,
       `frobSqNorm = 2 γ² > 0`, benign nuisance axis `e₂` lies in `ker(M_⊥)`;
     * `W_DEGREE3_HIGHER_ORDER`: BOTH `firstOrderMean = 0` AND `secondOrderStein = 0`, forcing
       `birth = false` (birth rate `0`) for every order-2 threshold monitor (`τ > 0`);
     * `R_BENIGN_NUISANCE`: `secondOrderStein = 0` preserves cone headroom, while blind expansion
       drains `k * varDraw` and breaches the viability cone.
4. **Finite-SNR Ville Birth vs. Survival Non-Entailment Wall (`ville_null_false_birth_ceiling`,
   `subthreshold_birth_does_not_entail_survival`,
   `w_subthreshold_snr_birth_without_survival_witness`):**
   - Joins `ConstructiveSynthesis.Ville.anytime_ville_inequality` and `anytime_ville_inequality_sharp`:
     under the null, false-birth probability stays `≤ α` at every horizon `T`; under subthreshold
     SNR, finite-horizon birth (`birth = 6/25 = 0.2400 > 0.15`, preserving `TC1`'s honest defeat
     `W_SUBTHRESHOLD_SNR: DEFEATED`) NEVER entails survival (`surv = 0.0000`) once pre-birth drain
     plus expansion draw exceeds initial reserve headroom `H`.

What is not proved here (Rule 2): finite-sample concentration of empirical Stein tensors on
continuous Gaussian streams or empirical calibration of `eta_def`, `lambda`, and sensor noise `σ_ξ`.
-/

namespace ContinuousConceptEmergence.NonlinearSpectralBridge

open scoped BigOperators
open Classical
open PassThrough
open ConstructiveSynthesis.Ville

/-! ## 1. Sign-Symmetric Finite Laws & First-Order / Second-Order Moment Blindness -/

/-- Finite sign-symmetric distribution on `ℝ^d` witnessed by an involution `inv` with
`sample (inv ω) = -sample ω` and `weight (inv ω) = weight ω`. -/
structure SymmetricLaw (Ω : Type) [Fintype Ω] (d : ℕ) where
  sample : Ω → (Fin d → ℝ)
  weight : Ω → ℝ
  inv : Ω → Ω
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω : Ω, weight ω = 1
  inv_invol : ∀ ω, inv (inv ω) = ω
  weight_inv : ∀ ω, weight (inv ω) = weight ω
  sample_inv : ∀ ω, sample (inv ω) = -sample ω

/-- Expectation of a scalar observable `f : (Fin d → ℝ) → ℝ` under `SymmetricLaw L`. -/
def expectScalar {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ ω : Ω, L.weight ω * f (L.sample ω)

/-- 1st-order linear cross-moment `E_L[h(x) x] ∈ ℝ^d`. -/
def firstOrderMean {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ) : Fin d → ℝ :=
  fun i => expectScalar L (fun x => h x * x i)

/-- 2nd-order Stein tensor `E_L[h(x) (x xᵀ - I_d)] ∈ ℝ^{d × d}`. -/
noncomputable def secondOrderStein {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => expectScalar L (fun x => h x * (x i * x j - if i = j then 1 else 0))

/-- Bilinear nonlinear interaction `h*(x) = γ ⟨u₁, x⟩ ⟨u₂, x⟩` (`R_NONLINEAR_INTERACTION`). -/
def bilinearInteraction {d : ℕ} (γ : ℝ) (u₁ u₂ x : Fin d → ℝ) : ℝ :=
  γ * (eucDot u₁ x * eucDot u₂ x)

/-- 3-way cubic interaction `h₃(x) = γ₃ ⟨u₁, x⟩ ⟨u₂, x⟩ ⟨u₃, x⟩` (`W_DEGREE3_HIGHER_ORDER`). -/
def cubicInteraction {d : ℕ} (γ₃ : ℝ) (u₁ u₂ u₃ x : Fin d → ℝ) : ℝ :=
  γ₃ * (eucDot u₁ x * eucDot u₂ x * eucDot u₃ x)

/-- Under any `SymmetricLaw L`, every odd scalar observable (`f (-x) = -f x`) has exact
expectation `0`. -/
theorem expectScalar_eq_zero_of_odd {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (f : (Fin d → ℝ) → ℝ)
    (hOdd : ∀ x : Fin d → ℝ, f (-x) = -f x) :
    expectScalar L f = 0 := by
  let e : Ω ≃ Ω := ⟨L.inv, L.inv, L.inv_invol, L.inv_invol⟩
  have hComp : ∑ ω : Ω, L.weight (e ω) * f (L.sample (e ω)) =
      ∑ ω : Ω, L.weight ω * f (L.sample ω) :=
    Equiv.sum_comp e (fun ω => L.weight ω * f (L.sample ω))
  have hNeg : ∑ ω : Ω, L.weight (e ω) * f (L.sample (e ω)) =
      -(∑ ω : Ω, L.weight ω * f (L.sample ω)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change L.weight (L.inv ω) * f (L.sample (L.inv ω)) = -(L.weight ω * f (L.sample ω))
    rw [L.weight_inv ω, L.sample_inv ω, hOdd (L.sample ω)]
    ring
  unfold expectScalar
  linarith

/-- **First-Order Linear Blindness (`even_interaction_first_order_blind`):**
Every even nonlinear interaction `h (-x) = h x` vanishes identically under 1st-order linear
projections `firstOrderMean L h = 0` for any `SymmetricLaw L`. -/
theorem even_interaction_first_order_blind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ)
    (hEven : ∀ x : Fin d → ℝ, h (-x) = h x) :
    firstOrderMean L h = 0 := by
  funext i
  refine expectScalar_eq_zero_of_odd L (fun x => h x * x i) fun x => ?_
  rw [hEven x, Pi.neg_apply]
  ring

theorem bilinearInteraction_even {d : ℕ} (γ : ℝ) (u₁ u₂ x : Fin d → ℝ) :
    bilinearInteraction γ u₁ u₂ (-x) = bilinearInteraction γ u₁ u₂ x := by
  unfold bilinearInteraction
  rw [eucDot_neg_right, eucDot_neg_right]
  ring

/-- **Bilinear Stage-0 Linear Blindness (`bilinear_first_order_blind`):**
`R_NONLINEAR_INTERACTION` vanishes identically at 1st order (`firstOrderMean = 0`) under every
sign-symmetric input law. -/
theorem bilinear_first_order_blind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    firstOrderMean L (bilinearInteraction γ u₁ u₂) = 0 :=
  even_interaction_first_order_blind L (bilinearInteraction γ u₁ u₂)
    (bilinearInteraction_even γ u₁ u₂)

/-- **Order-2 Stein Blindness for Odd Interactions (`odd_interaction_second_order_stein_blind`):**
Every odd interaction `h (-x) = -h x` vanishes identically in the entire 2nd-order Stein tensor
`secondOrderStein L h = 0` under any `SymmetricLaw L`. -/
theorem odd_interaction_second_order_stein_blind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (h : (Fin d → ℝ) → ℝ)
    (hOdd : ∀ x : Fin d → ℝ, h (-x) = -h x) :
    secondOrderStein L h = 0 := by
  funext i j
  refine expectScalar_eq_zero_of_odd L
    (fun x => h x * (x i * x j - if i = j then 1 else 0)) fun x => ?_
  rw [hOdd x, Pi.neg_apply, Pi.neg_apply]
  ring

theorem cubicInteraction_odd {d : ℕ} (γ₃ : ℝ) (u₁ u₂ u₃ x : Fin d → ℝ) :
    cubicInteraction γ₃ u₁ u₂ u₃ (-x) = -cubicInteraction γ₃ u₁ u₂ u₃ x := by
  unfold cubicInteraction
  rw [eucDot_neg_right, eucDot_neg_right, eucDot_neg_right]
  ring

/-- **Degree-3 Odd-Polynomial 2nd-Order Spectral Wall (`cubic_second_order_stein_blind`):**
For ANY sign-symmetric law `L`, any `γ₃`, and any directions `u₁, u₂, u₃`, the 3-way cubic
interaction has identically zero 2nd-order Stein tensor and zero Frobenius energy. -/
theorem cubic_second_order_stein_blind {Ω : Type} [Fintype Ω] {d : ℕ}
    (L : SymmetricLaw Ω d) (γ₃ : ℝ) (u₁ u₂ u₃ : Fin d → ℝ) :
    secondOrderStein L (cubicInteraction γ₃ u₁ u₂ u₃) = 0 ∧
    frobSqNorm (secondOrderStein L (cubicInteraction γ₃ u₁ u₂ u₃)) = 0 := by
  have hZero : secondOrderStein L (cubicInteraction γ₃ u₁ u₂ u₃) = 0 :=
    odd_interaction_second_order_stein_blind L (cubicInteraction γ₃ u₁ u₂ u₃)
      (cubicInteraction_odd γ₃ u₁ u₂ u₃)
  refine ⟨hZero, ?_⟩
  rw [hZero]
  simp [frobSqNorm, matRow, eucSqNorm, eucDot]

/-! ## 2. 2nd-Order Stein Rank-2 Operator, Spectral Eigengap, & Orthogonal-Rotation Invariance -/

/-- Symmetric rank-2 Stein operator `M_⊥ = γ (w₊ w₊ᵀ - w₋ w₋ᵀ)`. -/
def steinRank2Op {d : ℕ} (γ : ℝ) (wPlus wMinus : Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => γ * (wPlus i * wPlus j - wMinus i * wMinus j)

/-- Positive eigen-direction `w₊ = (u₁ + u₂) / √2`. -/
noncomputable def wPlusOf {d : ℕ} (u₁ u₂ : Fin d → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt 2) • (u₁ + u₂)

/-- Negative eigen-direction `w₋ = (u₁ - u₂) / √2`. -/
noncomputable def wMinusOf {d : ℕ} (u₁ u₂ : Fin d → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt 2) • (u₁ - u₂)

/-- Born quadratic nonlinear concept `φ_nl(x) = (1/2) (⟨w₊, x⟩² - ⟨w₋, x⟩²)`. -/
noncomputable def quadConcept {d : ℕ} (wPlus wMinus x : Fin d → ℝ) : ℝ :=
  (1 / 2) * ((eucDot wPlus x) ^ 2 - (eucDot wMinus x) ^ 2)

/-- Matrix transpose `Qᵀ`. -/
def matTranspose {d : ℕ} (Q : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => Q j i

/-- Matrix product `A B` on `Fin d → Fin d → ℝ`. -/
def matMul {d : ℕ} (A B : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => ∑ k : Fin d, A i k * B k j

/-- Orthogonal matrix predicate: `Q` preserves the Euclidean inner product on `ℝ^d`. -/
def IsOrthogonal {d : ℕ} (Q : Fin d → Fin d → ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, eucDot (matVec Q x) (matVec Q y) = eucDot x y

theorem one_div_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Orthonormal `(u₁, u₂)` map to orthonormal `(w₊, w₋)`. -/
theorem wPlusMinus_orthonormal {d : ℕ} {u₁ u₂ : Fin d → ℝ}
    (hu₁ : eucSqNorm u₁ = 1) (hu₂ : eucSqNorm u₂ = 1) (hOrth : eucDot u₁ u₂ = 0) :
    eucSqNorm (wPlusOf u₁ u₂) = 1 ∧
    eucSqNorm (wMinusOf u₁ u₂) = 1 ∧
    eucDot (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) = 0 := by
  have h11 : eucDot u₁ u₁ = 1 := hu₁
  have h22 : eucDot u₂ u₂ = 1 := hu₂
  refine ⟨?_, ?_, ?_⟩
  · unfold wPlusOf
    rw [eucSqNorm_smul, eucSqNorm_add, hu₁, hu₂, hOrth, one_div_sqrt_two_sq]
    ring
  · unfold wMinusOf
    rw [eucSqNorm_smul, eucSqNorm_sub, hu₁, hu₂, hOrth, one_div_sqrt_two_sq]
    ring
  · unfold wPlusOf wMinusOf
    rw [eucDot_smul_left, eucDot_smul_right, eucDot_add_left,
      eucDot_sub_right, eucDot_sub_right, eucDot_comm u₂ u₁, h11, h22, hOrth]
    ring

/-- Exact rank-2 identity: `γ (w₊ w₊ᵀ - w₋ w₋ᵀ) = γ (u₁ u₂ᵀ + u₂ u₁ᵀ)`. -/
theorem steinRank2Op_eq_bilinear_symm {d : ℕ} (γ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    steinRank2Op γ (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) =
      fun i j => γ * (u₁ i * u₂ j + u₂ i * u₁ j) := by
  funext i j
  unfold steinRank2Op wPlusOf wMinusOf
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  calc
    γ * (1 / Real.sqrt 2 * (u₁ i + u₂ i) * (1 / Real.sqrt 2 * (u₁ j + u₂ j)) -
         1 / Real.sqrt 2 * (u₁ i - u₂ i) * (1 / Real.sqrt 2 * (u₁ j - u₂ j)))
        = γ * ((1 / Real.sqrt 2) ^ 2 * (2 * (u₁ i * u₂ j + u₂ i * u₁ j))) := by ring
    _ = γ * ((1 / 2 : ℝ) * (2 * (u₁ i * u₂ j + u₂ i * u₁ j))) := by rw [one_div_sqrt_two_sq]
    _ = γ * (u₁ i * u₂ j + u₂ i * u₁ j) := by ring

/-- Exact concept recovery: `φ_nl(x) = (1/2) (⟨w₊, x⟩² - ⟨w₋, x⟩²) = ⟨u₁, x⟩ ⟨u₂, x⟩`. -/
theorem quadConcept_recovers_bilinear {d : ℕ} (u₁ u₂ x : Fin d → ℝ) :
    quadConcept (wPlusOf u₁ u₂) (wMinusOf u₁ u₂) x = eucDot u₁ x * eucDot u₂ x := by
  unfold quadConcept wPlusOf wMinusOf
  rw [eucDot_smul_left, eucDot_smul_left, eucDot_add_left, eucDot_sub_left]
  calc
    1 / 2 * ((1 / Real.sqrt 2 * (eucDot u₁ x + eucDot u₂ x)) ^ 2 -
             (1 / Real.sqrt 2 * (eucDot u₁ x - eucDot u₂ x)) ^ 2)
        = (1 / Real.sqrt 2) ^ 2 * (2 * (eucDot u₁ x * eucDot u₂ x)) := by ring
    _ = (1 / 2 : ℝ) * (2 * (eucDot u₁ x * eucDot u₂ x)) := by rw [one_div_sqrt_two_sq]
    _ = eucDot u₁ x * eucDot u₂ x := by ring

/-- Action of `steinRank2Op γ wPlus wMinus` on an arbitrary vector `v`. -/
theorem matVec_steinRank2Op {d : ℕ} (γ : ℝ) (wPlus wMinus v : Fin d → ℝ) :
    matVec (steinRank2Op γ wPlus wMinus) v =
      (γ * eucDot wPlus v) • wPlus - (γ * eucDot wMinus v) • wMinus := by
  funext i
  simp only [matVec, matRow, steinRank2Op, eucDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hTerm : ∀ j : Fin d,
      γ * (wPlus i * wPlus j - wMinus i * wMinus j) * v j =
        (γ * wPlus i) * (wPlus j * v j) - (γ * wMinus i) * (wMinus j * v j) := fun j => by ring
  simp only [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Exact squared Frobenius energy of `steinRank2Op` for orthonormal `(w₊, w₋)`: `2 * γ ^ 2`. -/
theorem frobSqNorm_steinRank2Op {d : ℕ} (γ : ℝ) {wPlus wMinus : Fin d → ℝ}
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

/-- **Exact 2nd-Order Spectral Decomposition & Benign-Nuisance Separation (`steinRank2Op_spectral_eigengap`):**
For orthonormal `(w₊, w₋)` and `γ > 0`:
1. `M_⊥ w₊ = γ • w₊` (eigenvalue `+γ`);
2. `M_⊥ w₋ = (-γ) • w₋` (eigenvalue `-γ`);
3. Every orthogonal direction `v` (including benign nuisance `v_nuis` and prior frame `Φ₀`) lies
   in the exact `0`-eigenspace (`M_⊥ v = 0`), separated from `{+γ, -γ}` by spectral gap `γ > 0`;
4. Squared Frobenius energy equals `2 γ² > 0`. -/
theorem steinRank2Op_spectral_eigengap {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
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
  have hMP : eucDot wMinus wPlus = 0 := by rw [eucDot_comm, hOrth]
  refine ⟨?_, ?_, ?_, frobSqNorm_steinRank2Op γ hwP hwM hOrth, ?_⟩
  · rw [matVec_steinRank2Op, hPP, hMP]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [matVec_steinRank2Op, hOrth, hMM]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro v hvP hvM
    rw [matVec_steinRank2Op, hvP, hvM]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  · rw [frobSqNorm_steinRank2Op γ hwP hwM hOrth]
    positivity

/-- Conjugation formula `Q M_⊥ Qᵀ = steinRank2Op γ (Q w₊) (Q w₋)` for ANY matrix `Q`. -/
theorem matMul_steinRank2Op_matTranspose {d : ℕ} (Q : Fin d → Fin d → ℝ)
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

/-- **Orthogonal-Rotation-Invariant Spectral Recovery (`steinRank2Op_orthogonal_invariant`):**
For ANY orthogonal rotation `Q` (`IsOrthogonal Q`) and orthonormal `(w₊, w₋)`, the rotated Stein
operator `Q M_⊥ Qᵀ` has exact orthonormal rotated eigenvectors `(Q w₊, Q w₋)` with identical
eigenvalues `{+γ, -γ, 0}` and identical Frobenius energy `2 γ²`. -/
theorem steinRank2Op_orthogonal_invariant {d : ℕ} {Q : Fin d → Fin d → ℝ}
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
    frobSqNorm MRot = frobSqNorm (steinRank2Op γ wPlus wMinus) := by
  have hConj := matMul_steinRank2Op_matTranspose Q γ wPlus wMinus
  have hqP : eucSqNorm (matVec Q wPlus) = 1 := by
    unfold eucSqNorm
    rw [hQ wPlus wPlus]
    exact hwP
  have hqM : eucSqNorm (matVec Q wMinus) = 1 := by
    unfold eucSqNorm
    rw [hQ wMinus wMinus]
    exact hwM
  have hqO : eucDot (matVec Q wPlus) (matVec Q wMinus) = 0 := by
    rw [hQ wPlus wMinus]
    exact hOrth
  have hSpec := steinRank2Op_spectral_eigengap hγ hqP hqM hqO
  have hFrobOrig := frobSqNorm_steinRank2Op γ hwP hwM hOrth
  refine ⟨hConj, hqP, hqM, hqO, ?_, ?_, ?_⟩
  · rw [hConj]; exact hSpec.1
  · rw [hConj]; exact hSpec.2.1
  · rw [hConj, hSpec.2.2.2.1, hFrobOrig]

/-! ## 3. Concrete 3D Isotropic Witness: Stage-0 Separation, Nuisance Cone, & Degree-3 Wall -/

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def signBool (b : Bool) : ℝ :=
  if b then 1 else -1

theorem signBool_not (b : Bool) : signBool (!b) = -signBool b := by
  cases b <;> norm_num [signBool]

/-- 8-point uniform Rademacher sample in `ℝ³` indexed by `Bool × (Bool × Bool)`. -/
def rademacher3Sample (ω : Bool × (Bool × Bool)) : Fin 3 → ℝ :=
  fun i => match i.1 with
    | 0 => signBool ω.1
    | 1 => signBool ω.2.1
    | _ => signBool ω.2.2

/-- Exact isotropic 3D sign-symmetric Rademacher law (`weight = 1 / 8`). -/
noncomputable def rademacher3Law : SymmetricLaw (Bool × (Bool × Bool)) 3 where
  sample := rademacher3Sample
  weight := fun _ => (1 / 8 : ℝ)
  inv := fun ω => (!ω.1, (!ω.2.1, !ω.2.2))
  weight_nonneg := fun _ => by norm_num
  weight_sum := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  inv_invol := fun ω => by
    rcases ω with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  weight_inv := fun _ => rfl
  sample_inv := fun ω => by
    funext i
    fin_cases i <;> simp [rademacher3Sample, signBool_not]

/-- Standard basis vector `e₀ = (1, 0, 0)` in `ℝ³`. -/
def basisE0 : Fin 3 → ℝ := fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 0

/-- Standard basis vector `e₁ = (0, 1, 0)` in `ℝ³`. -/
def basisE1 : Fin 3 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 1 | _ => 0

/-- Standard basis vector `e₂ = (0, 0, 1)` in `ℝ³` (benign nuisance / 3rd cubic axis). -/
def basisE2 : Fin 3 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 0 | _ => 1

/-- Viability cone headroom `reserve - (safeFloor + residualLoss + varDraw * activeDim)`. -/
def coneHeadroom (reserve safeFloor residualLoss varDraw : ℝ) (activeDim : ℕ) : ℝ :=
  reserve - (safeFloor + residualLoss + varDraw * (activeDim : ℝ))

/-- Order-2 spectral birth predicate: fires iff squared Frobenius Stein energy reaches `τ`. -/
def order2BirthTriggers {d : ℕ} (τ : ℝ) (M : Fin d → Fin d → ℝ) : Prop :=
  τ ≤ frobSqNorm M

/-- **Concrete Stage-0 Witness (`rademacher3_stage0_separation_and_degree3_wall`):**
Simultaneously realizes `R_NONLINEAR_INTERACTION`, `R_BENIGN_NUISANCE`, and
`W_DEGREE3_HIGHER_ORDER` on `rademacher3Law`:
1. **`R_NONLINEAR_INTERACTION` (`γ > 0`):** 1st-order mean vanishes (`= 0`), while the 2nd-order
   Stein tensor equals `steinRank2Op γ (wPlusOf e₀ e₁) (wMinusOf e₀ e₁)` with exact Frobenius
   energy `2 γ² > 0` and exact `0` action on benign nuisance axis `e₂`.
2. **`W_DEGREE3_HIGHER_ORDER` (`γ₃`):** BOTH 1st-order mean AND 2nd-order Stein tensor vanish
   (`= 0`), forcing `¬ order2BirthTriggers τ` (birth = `0`) for EVERY positive threshold `τ > 0`.
3. **`R_BENIGN_NUISANCE` (`h = 0`):** 2nd-order Stein tensor vanishes (`¬ order2BirthTriggers τ`),
   preserving `coneHeadroom`, while blind expansion by `k` nuisance dimensions strictly drains
   headroom by `k * varDraw` and breaches the cone (`< 0`) whenever `H₀ < k * varDraw`. -/
theorem rademacher3_stage0_separation_and_degree3_wall {γ γ₃ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    {reserve safeFloor residualLoss varDraw : ℝ} {d₀ k : ℕ} (hVar : 0 < varDraw) :
    (firstOrderMean rademacher3Law (bilinearInteraction γ basisE0 basisE1) = 0 ∧
     secondOrderStein rademacher3Law (bilinearInteraction γ basisE0 basisE1) =
       steinRank2Op γ (wPlusOf basisE0 basisE1) (wMinusOf basisE0 basisE1) ∧
     frobSqNorm (secondOrderStein rademacher3Law (bilinearInteraction γ basisE0 basisE1)) =
       2 * γ ^ 2 ∧
     matVec (secondOrderStein rademacher3Law (bilinearInteraction γ basisE0 basisE1)) basisE2 = 0) ∧
    (firstOrderMean rademacher3Law (cubicInteraction γ₃ basisE0 basisE1 basisE2) = 0 ∧
     secondOrderStein rademacher3Law (cubicInteraction γ₃ basisE0 basisE1 basisE2) = 0 ∧
     ¬ order2BirthTriggers τ
       (secondOrderStein rademacher3Law (cubicInteraction γ₃ basisE0 basisE1 basisE2))) ∧
    (secondOrderStein rademacher3Law (fun _ => (0 : ℝ)) = 0 ∧
     ¬ order2BirthTriggers τ (secondOrderStein rademacher3Law (fun _ => (0 : ℝ))) ∧
     coneHeadroom reserve safeFloor residualLoss varDraw (d₀ + k) =
       coneHeadroom reserve safeFloor residualLoss varDraw d₀ - (k : ℝ) * varDraw ∧
     (0 < k →
       coneHeadroom reserve safeFloor residualLoss varDraw (d₀ + k) <
         coneHeadroom reserve safeFloor residualLoss varDraw d₀) ∧
     (coneHeadroom reserve safeFloor residualLoss varDraw d₀ < (k : ℝ) * varDraw →
       coneHeadroom reserve safeFloor residualLoss varDraw (d₀ + k) < 0)) := by
  have hE0 : eucSqNorm basisE0 = 1 := by
    simp [eucSqNorm, eucDot, basisE0, Fin.sum_univ_three]
  have hE1 : eucSqNorm basisE1 = 1 := by
    simp [eucSqNorm, eucDot, basisE1, Fin.sum_univ_three]
  have hE01 : eucDot basisE0 basisE1 = 0 := by
    simp [eucDot, basisE0, basisE1, Fin.sum_univ_three]
  have hW := wPlusMinus_orthonormal hE0 hE1 hE01
  have hSteinEq :
      secondOrderStein rademacher3Law (bilinearInteraction γ basisE0 basisE1) =
        steinRank2Op γ (wPlusOf basisE0 basisE1) (wMinusOf basisE0 basisE1) := by
    rw [steinRank2Op_eq_bilinear_symm]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondOrderStein, expectScalar, rademacher3Law, bilinearInteraction,
        eucDot, basisE0, basisE1, rademacher3Sample, signBool,
        Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  have hNuisOrthP : eucDot (wPlusOf basisE0 basisE1) basisE2 = 0 := by
    unfold wPlusOf
    rw [eucDot_smul_left, eucDot_add_left]
    simp [eucDot, basisE0, basisE1, basisE2, Fin.sum_univ_three]
  have hNuisOrthM : eucDot (wMinusOf basisE0 basisE1) basisE2 = 0 := by
    unfold wMinusOf
    rw [eucDot_smul_left, eucDot_sub_left]
    simp [eucDot, basisE0, basisE1, basisE2, Fin.sum_univ_three]
  have hSpec := steinRank2Op_spectral_eigengap hγ hW.1 hW.2.1 hW.2.2
  have hCubicMean :
      firstOrderMean rademacher3Law (cubicInteraction γ₃ basisE0 basisE1 basisE2) = 0 := by
    funext i
    fin_cases i <;>
      simp [firstOrderMean, expectScalar, rademacher3Law, cubicInteraction,
        eucDot, basisE0, basisE1, basisE2, rademacher3Sample, signBool,
        Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  have hCubicStein := cubic_second_order_stein_blind rademacher3Law γ₃ basisE0 basisE1 basisE2
  have hBenignStein : secondOrderStein rademacher3Law (fun _ => (0 : ℝ)) = 0 := by
    funext i j
    simp [secondOrderStein, expectScalar]
  have hFrobZero : frobSqNorm (0 : Fin 3 → Fin 3 → ℝ) = 0 := by
    simp [frobSqNorm, matRow, eucSqNorm, eucDot]
  have hHeadDrop :
      coneHeadroom reserve safeFloor residualLoss varDraw (d₀ + k) =
        coneHeadroom reserve safeFloor residualLoss varDraw d₀ - (k : ℝ) * varDraw := by
    unfold coneHeadroom
    push_cast
    ring
  refine ⟨⟨bilinear_first_order_blind rademacher3Law γ basisE0 basisE1,
      hSteinEq,
      by rw [hSteinEq, hSpec.2.2.2.1],
      by rw [hSteinEq]; exact hSpec.2.2.1 basisE2 hNuisOrthP hNuisOrthM⟩,
    ⟨hCubicMean, hCubicStein.1, fun hTrig => by
      unfold order2BirthTriggers at hTrig
      rw [hCubicStein.2] at hTrig
      linarith⟩,
    ⟨hBenignStein, fun hTrig => by
      unfold order2BirthTriggers at hTrig
      rw [hBenignStein, hFrobZero] at hTrig
      linarith,
      hHeadDrop,
      fun hk => by
        have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hDrainPos : 0 < (k : ℝ) * varDraw := mul_pos hkPos hVar
        linarith,
      fun hLt => by linarith⟩⟩

/-! ## 4. Finite-SNR Ville Birth vs. Survival Non-Entailment Wall (`W_SUBTHRESHOLD_SNR: DEFEATED`) -/

/-- Remaining reserve headroom after concept birth at step `tBirth` under pre-birth drain rate `r`
and expansion draw `dBirth`. -/
def headroomAfterBirth (H r dBirth : ℝ) (tBirth : ℕ) : ℝ :=
  H - (tBirth : ℝ) * r - dBirth

/-- **Anytime-Valid Ville False-Birth Ceiling (`ville_null_false_birth_ceiling`):**
Direct bridge to `ConstructiveSynthesis.Ville.anytime_ville_inequality`: under any null kernel `K`
for which `M` is a nonnegative supermartingale with `M [] ≤ 1`, crossing `1 / α` within ANY
horizon `T` has probability at most `α`. -/
theorem ville_null_false_birth_ceiling {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hsm : IsNonnegSupermartingale K M) (hinit : M [] ≤ 1) (T : ℕ) :
    treeProb K (crossed M (1 / α)) [] T ≤ α :=
  anytime_ville_inequality K M hα hsm hinit T

/-- **Birth-Does-Not-Entail-Survival Phase Boundary (`subthreshold_birth_does_not_entail_survival`):**
Even when an anytime-valid Ville e-process crosses `1 / α` on trajectory `h`, survival requires
positive remaining headroom (`0 < headroomAfterBirth H r dBirth tBirth`); whenever late birth due
to subthreshold SNR satisfies `H ≤ tBirth * r + dBirth`, the viability cone is breached (`≤ 0`). -/
theorem subthreshold_birth_does_not_entail_survival
    {Obs : Type*} (M : List Obs → ℝ) {α H r dBirth : ℝ} (h : List Obs) (tBirth : ℕ)
    (hBorn : crossed M (1 / α) h)
    (hDepleted : H ≤ (tBirth : ℝ) * r + dBirth) :
    crossed M (1 / α) h ∧ headroomAfterBirth H r dBirth tBirth ≤ 0 := by
  refine ⟨hBorn, ?_⟩
  unfold headroomAfterBirth
  linarith

/-- **Honest `W_SUBTHRESHOLD_SNR: DEFEATED` Separation Witness (`w_subthreshold_snr_birth_without_survival_witness`):**
Preserves verbatim `TC1` Stage 0's honest kill-wall defeat (`Arm4` `birth = 0.2400 > 0.15`,
`surv = 0.0000`, `collapse = 1.0000`):
1. At `p_birth = 6 / 25` (`= 0.24`), `sharpVilleWealth (6 / 25)` is a valid nonnegative
   supermartingale starting at `1` whose crossing probability at horizon `1` equals `6 / 25 > 3 / 20`
   (strictly exceeding `TC1`'s pre-registered `0.15` birth ceiling);
2. Under `TC1`'s reserve headroom scale (`H = 254 / 100`, `r = 58 / 1000`, `dBirth = 18 / 100`,
   late birth `tBirth = 60`), `headroomAfterBirth H r dBirth tBirth < 0`, so every late-born run
   still collapses with `0` safe survival. -/
theorem w_subthreshold_snr_birth_without_survival_witness :
    let pBirth : ℝ := 6 / 25
    let K : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => bernoulliDist pBirth (by norm_num [pBirth]) (by norm_num [pBirth])
    IsNonnegSupermartingale K (sharpVilleWealth pBirth) ∧
    sharpVilleWealth pBirth [] = 1 ∧
    treeProb K (crossed (sharpVilleWealth pBirth) (1 / pBirth)) [] 1 = 6 / 25 ∧
    (3 / 20 : ℝ) < treeProb K (crossed (sharpVilleWealth pBirth) (1 / pBirth)) [] 1 ∧
    headroomAfterBirth (254 / 100) (58 / 1000) (18 / 100) 60 < 0 := by
  have hSharp := anytime_ville_inequality_sharp (α := (6 / 25 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨hSharp.1, hSharp.2.1, hSharp.2.2, ?_, ?_⟩
  · rw [hSharp.2.2]
    norm_num
  · unfold headroomAfterBirth
    norm_num

end ContinuousConceptEmergence.NonlinearSpectralBridge
