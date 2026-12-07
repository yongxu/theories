import FiniteSampleNonlinearDiscovery.SampleRankDriftCone
import RealDynamics.FrobeniusResidual
import ConstructiveSynthesis.VilleSupermartingale
import Mathlib.Tactic

/-!
# Finite-Sample Rayleigh Spectral-Gap Survival & Chebyshev Concentration Floor (`FiniteSampleNonlinearDiscovery.FiniteSampleSpectralGap`)

Layer-2 Mathlib module (`Std 3`: `propext`, `Classical.choice`, `Quot.sound` only; zero
`UniversalKernel` / `QuantumOperatorLayer` imports; zero `sorry`, zero `axiom`, zero `unsafe`,
zero `lemma` / `private` / `class` / `instance`, zero `MARKET_WORDS`, zero `firewall` names).

Reuses Euclidean inner-product, norm, and matrix Frobenius primitives (`eucDot`, `eucSqNorm`,
`eucNorm`, `frobSqNorm`, `frobNorm`, `matRow`, `matVec`, `abs_eucDot_le_mul_eucNorm`,
`matVec_eucNorm_le_frobNorm_mul`) from `RealDynamics.FrobeniusResidual`, finite distributions
and anytime-valid Ville bounds from `ConstructiveSynthesis.VilleSupermartingale`, and the discrete
four-way phase cone from `FiniteSampleNonlinearDiscovery.SampleRankDriftCone`.

## Main Results
1. **Bilinear Symmetric Quadratic Forms & Quantitative Rayleigh Spectral-Gap Survival
   (`quadForm_symm`, `rayleighForm_perturb_abs_le`, `rayleigh_gap_survives_of_two_mul_perturb_lt`,
   `subspace_alignment_preserved`, `top_eigenvector_alignment_preserved`):**
   - For any symmetric operator `M : Fin d → Fin d → ℝ` and perturbation `E`, unit-vector
     Rayleigh variation is bounded by `|rayleighForm (matAdd M E) x - rayleighForm M x| ≤ frobNorm E`.
   - Whenever `2 * frobNorm E < gap`, Rayleigh ordering between `u` and `v` (`gap ≤ R(u) - R(v)`)
     strictly survives perturbation, and any empirical maximizer `w` preserves quantitative signal
     subspace alignment `1 - 2 * frobNorm E / gap ≤ eucSqNorm wSig` (`0 < eucSqNorm wSig`).
2. **Finite-Sample Chebyshev / Empirical Concentration Floor `N_crit(gap, δ)`
   (`markov_finDist`, `avg_uncorrelated_frobSqNorm_decay`, `nCrit`,
   `finite_sample_chebyshev_nCrit`, `cone_and_nCrit_joint_certificate`):**
   - Proves `1 / N` expected squared Frobenius decay for uncorrelated centered sample averages,
     derives the critical sample floor `nCrit sigmaSq gap delta := (4 * sigmaSq) / (delta * gap ^ 2)`
     guaranteeing `probOf μ (fun ω => gap / 2 ≤ frobNorm (E_N ω)) ≤ delta` whenever `nCrit ≤ N`,
     and couples `FeasibleCone` with `ConstructiveSynthesis.Ville.anytime_ville_inequality`.
3. **Explicit Inhabited Countermodel (`subthreshold_sample_noise_inverts_top_eigendirection`):**
   - On `Fin 2 → Fin 2 → ℝ` with population `M_pop = diag(1, 0)` (`gap = 1`) and subthreshold
     sample count `N = 1 < nCrit 1 1 (1 / 4) = 16`, exhibits an explicit symmetric 2-point
     noise law (`prob = 1 / 2 > 1 / 4`) with `E_noise = diag(-3/5, 4/5)` (`frobNorm E_noise = 1`,
     breaching `2 * perturbNorm < gap`) that strictly inverts the top eigendirection from `e₀`
     to the orthogonal axis `e₁` (`rayleighForm M_hat e₀ = 2 / 5 < 4 / 5 = rayleighForm M_hat e₁`).

## Rule 2 Limitations (What Is Not Proved Here)
This module proves finite-dimensional Euclidean quadratic-form bounds and finite-support
Chebyshev concentration over `ObservationalFidelity.FinDist`. It does not assert sub-Gaussian
exponential matrix Bernstein concentration on continuous unbounded distributions or empirical
calibration on real neural activations outside these explicit model hypotheses.
-/

namespace FiniteSampleNonlinearDiscovery

open scoped BigOperators
open Classical
open PassThrough
open ConstructiveSynthesis.Ville

/-! ## 1. Matrix Algebra, Bilinear Symmetric Quadratic Forms, & Rayleigh Perturbation -/

/-- Entrywise matrix sum `A + B` on `Fin d → Fin d → ℝ`. -/
def matAdd {d : ℕ} (A B : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => A i j + B i j

/-- Entrywise matrix scalar product `c • A` on `Fin d → Fin d → ℝ`. -/
def matSmul {d : ℕ} (c : ℝ) (A : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => c * A i j

/-- Symmetry predicate for real `d × d` operators. -/
def IsSymmetricMat {d : ℕ} (M : Fin d → Fin d → ℝ) : Prop :=
  ∀ i j : Fin d, M i j = M j i

/-- Bilinear quadratic form `⟨x, M y⟩` on `Fin d → ℝ`. -/
def quadForm {d : ℕ} (M : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) : ℝ :=
  eucDot x (matVec M y)

/-- Rayleigh numerator `⟨x, M x⟩` on `Fin d → ℝ` (coinciding with Rayleigh quotient at unit norm). -/
def rayleighForm {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  quadForm M x x

/-- Eigenvector relation `M u = lam • u` on `Fin d → ℝ`. -/
def IsEigenvec {d : ℕ} (M : Fin d → Fin d → ℝ) (u : Fin d → ℝ) (lam : ℝ) : Prop :=
  matVec M u = lam • u

theorem matVec_add_vec {d : ℕ} (M : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    matVec M (x + y) = matVec M x + matVec M y := by
  funext i
  simp [matVec, eucDot_add_right]

theorem matVec_smul_vec {d : ℕ} (M : Fin d → Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    matVec M (c • x) = c • matVec M x := by
  funext i
  simp [matVec, eucDot_smul_right]

/-- Symmetry of the bilinear quadratic form `quadForm M x y = quadForm M y x` for symmetric `M`. -/
theorem quadForm_symm {d : ℕ} {M : Fin d → Fin d → ℝ} (hSym : IsSymmetricMat M)
    (x y : Fin d → ℝ) :
    quadForm M x y = quadForm M y x := by
  simp only [quadForm, eucDot, matVec, matRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hSym i j]
  ring

theorem quadForm_add_left {d : ℕ} (M : Fin d → Fin d → ℝ) (x₁ x₂ y : Fin d → ℝ) :
    quadForm M (x₁ + x₂) y = quadForm M x₁ y + quadForm M x₂ y := by
  unfold quadForm
  exact eucDot_add_left x₁ x₂ (matVec M y)

theorem quadForm_add_right {d : ℕ} (M : Fin d → Fin d → ℝ) (x y₁ y₂ : Fin d → ℝ) :
    quadForm M x (y₁ + y₂) = quadForm M x y₁ + quadForm M x y₂ := by
  unfold quadForm
  rw [matVec_add_vec, eucDot_add_right]

theorem quadForm_smul_left {d : ℕ} (M : Fin d → Fin d → ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    quadForm M (c • x) y = c * quadForm M x y := by
  unfold quadForm
  exact eucDot_smul_left c x (matVec M y)

theorem quadForm_smul_right {d : ℕ} (M : Fin d → Fin d → ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    quadForm M x (c • y) = c * quadForm M x y := by
  unfold quadForm
  rw [matVec_smul_vec, eucDot_smul_right]

theorem quadForm_matAdd {d : ℕ} (A B : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    quadForm (matAdd A B) x y = quadForm A x y + quadForm B x y := by
  simp only [quadForm, matAdd, eucDot, matVec, matRow]
  have hTerm : ∀ i : Fin d,
      x i * ∑ j : Fin d, (A i j + B i j) * y j =
        x i * (∑ j : Fin d, A i j * y j) + x i * (∑ j : Fin d, B i j * y j) := fun i => by
    have hIn : ∀ j : Fin d, (A i j + B i j) * y j = A i j * y j + B i j * y j :=
      fun j => by ring
    simp only [hIn, Finset.sum_add_distrib, mul_add]
  simp only [hTerm, Finset.sum_add_distrib]

theorem rayleighForm_add_vec {d : ℕ} {M : Fin d → Fin d → ℝ} (hSym : IsSymmetricMat M)
    {x y : Fin d → ℝ} (hOrth : quadForm M x y = 0) :
    rayleighForm M (x + y) = rayleighForm M x + rayleighForm M y := by
  unfold rayleighForm
  rw [quadForm_add_left, quadForm_add_right, quadForm_add_right, quadForm_symm hSym y x, hOrth]
  ring

/-- Bilinear Cauchy–Schwarz Frobenius bound: `|⟨x, M y⟩| ≤ ‖M‖_F ‖x‖ ‖y‖`. -/
theorem abs_quadForm_le_frobNorm {d : ℕ} (M : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    |quadForm M x y| ≤ frobNorm M * eucNorm x * eucNorm y := by
  unfold quadForm
  have h1 : |eucDot x (matVec M y)| ≤ eucNorm x * eucNorm (matVec M y) :=
    abs_eucDot_le_mul_eucNorm x (matVec M y)
  have h2 : eucNorm (matVec M y) ≤ frobNorm M * eucNorm y :=
    matVec_eucNorm_le_frobNorm_mul M y
  have h3 : eucNorm x * eucNorm (matVec M y) ≤ eucNorm x * (frobNorm M * eucNorm y) :=
    mul_le_mul_of_nonneg_left h2 (eucNorm_nonneg x)
  have hEq : eucNorm x * (frobNorm M * eucNorm y) = frobNorm M * eucNorm x * eucNorm y := by
    ring
  exact le_trans h1 (hEq ▸ h3)

/-- Rayleigh form Frobenius bound: `|⟨x, M x⟩| ≤ ‖M‖_F ‖x‖²`. -/
theorem abs_rayleighForm_le_frobNorm_mul_sq {d : ℕ} (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    |rayleighForm M x| ≤ frobNorm M * eucSqNorm x := by
  have h := abs_quadForm_le_frobNorm M x x
  have hSq : frobNorm M * eucNorm x * eucNorm x = frobNorm M * eucSqNorm x := by
    rw [mul_assoc, ← sq, eucNorm_sq]
  exact hSq ▸ h

/-- Unit-vector Rayleigh perturbation bound:
`|rayleighForm (matAdd M E) x - rayleighForm M x| ≤ frobNorm E` for any `x` with `‖x‖² = 1`. -/
theorem rayleighForm_perturb_abs_le {d : ℕ} (M E : Fin d → Fin d → ℝ)
    {x : Fin d → ℝ} (hx : eucSqNorm x = 1) :
    |rayleighForm (matAdd M E) x - rayleighForm M x| ≤ frobNorm E := by
  have hEq : rayleighForm (matAdd M E) x - rayleighForm M x = rayleighForm E x := by
    unfold rayleighForm
    rw [quadForm_matAdd]
    ring
  rw [hEq]
  have hB := abs_rayleighForm_le_frobNorm_mul_sq E x
  simpa [hx] using hB

/-! ## 2. Quantitative Spectral-Gap Survival & Subspace Alignment Preservation -/

/-- Orthogonal signal/nuisance subspace splitting of a unit vector `w` under symmetric `M` with
spectral gap `gap` below top eigenvalue `lamTop`. -/
structure SpectralSubspaceSplit {d : ℕ} (M : Fin d → Fin d → ℝ) (lamTop gap : ℝ)
    (w wSig wPerp : Fin d → ℝ) : Prop where
  decomp : w = wSig + wPerp
  unit_w : eucSqNorm w = 1
  orth_vec : eucDot wSig wPerp = 0
  orth_op : quadForm M wSig wPerp = 0
  sig_bound : rayleighForm M wSig ≤ lamTop * eucSqNorm wSig
  perp_bound : rayleighForm M wPerp ≤ (lamTop - gap) * eucSqNorm wPerp

/-- Named Prop-witness bundling quantitative subspace alignment preservation under `2 * ‖E‖_F < gap`. -/
structure SubspaceAlignmentWitness {d : ℕ} (M E : Fin d → Fin d → ℝ)
    (uTop w wSig wPerp : Fin d → ℝ) (lamTop gap : ℝ) : Prop where
  gap_pos : 0 < gap
  perturb_within_half_gap : 2 * frobNorm E < gap
  perp_energy_le : eucSqNorm wPerp ≤ (2 * frobNorm E) / gap
  sig_energy_ge : 1 - (2 * frobNorm E) / gap ≤ eucSqNorm wSig
  sig_energy_pos : 0 < eucSqNorm wSig
  empirical_rayleigh_lower : lamTop - 2 * frobNorm E ≤ rayleighForm M w

/-- **Rayleigh Spectral-Gap Ordering Survival (`rayleigh_gap_survives_of_two_mul_perturb_lt`):**
If population Rayleigh values at unit vectors `u, v` satisfy `rayleighForm M v + gap ≤ rayleighForm M u`
and `2 * frobNorm E < gap`, then the empirical Rayleigh ordering strictly survives perturbation with
residual margin at least `gap - 2 * frobNorm E > 0`. -/
theorem rayleigh_gap_survives_of_two_mul_perturb_lt {d : ℕ} (M E : Fin d → Fin d → ℝ)
    {u v : Fin d → ℝ} (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) {gap : ℝ}
    (hSep : rayleighForm M v + gap ≤ rayleighForm M u)
    (hPerturb : 2 * frobNorm E < gap) :
    rayleighForm (matAdd M E) v < rayleighForm (matAdd M E) u ∧
    gap - 2 * frobNorm E ≤ rayleighForm (matAdd M E) u - rayleighForm (matAdd M E) v := by
  have hU := abs_le.mp (rayleighForm_perturb_abs_le M E hu)
  have hV := abs_le.mp (rayleighForm_perturb_abs_le M E hv)
  constructor
  · linarith [hU.1, hV.2]
  · linarith [hU.1, hV.2]

/-- **Quantitative Subspace Alignment Preservation (`subspace_alignment_preserved`):**
Whenever `M` is symmetric with spectral gap `gap > 0` and perturbation `E` satisfies
`2 * frobNorm E < gap`, ANY unit empirical candidate `w` attaining
`rayleighForm (matAdd M E) uTop ≤ rayleighForm (matAdd M E) w` retains strictly positive
signal-subspace energy `0 < 1 - 2 * frobNorm E / gap ≤ eucSqNorm wSig` and nuisance leakage
at most `2 * frobNorm E / gap`. -/
theorem subspace_alignment_preserved {d : ℕ} {M E : Fin d → Fin d → ℝ}
    (hSym : IsSymmetricMat M) {uTop w wSig wPerp : Fin d → ℝ} {lamTop gap : ℝ}
    (hGap : 0 < gap)
    (hPerturb : 2 * frobNorm E < gap)
    (huUnit : eucSqNorm uTop = 1)
    (huTop : lamTop ≤ rayleighForm M uTop)
    (hSplit : SpectralSubspaceSplit M lamTop gap w wSig wPerp)
    (hEmpBeats : rayleighForm (matAdd M E) uTop ≤ rayleighForm (matAdd M E) w) :
    SubspaceAlignmentWitness M E uTop w wSig wPerp lamTop gap := by
  have hPU := abs_le.mp (rayleighForm_perturb_abs_le M E huUnit)
  have hPW := abs_le.mp (rayleighForm_perturb_abs_le M E hSplit.unit_w)
  have hLower : lamTop - 2 * frobNorm E ≤ rayleighForm M w := by
    linarith [hPU.1, hPW.2]
  have hSigPerpOne : eucSqNorm wSig + eucSqNorm wPerp = 1 := by
    have hSum : eucSqNorm w = eucSqNorm wSig + eucSqNorm wPerp := by
      rw [hSplit.decomp, eucSqNorm_add, hSplit.orth_vec]
      ring
    linarith [hSplit.unit_w]
  have hRayleighSum : rayleighForm M w = rayleighForm M wSig + rayleighForm M wPerp := by
    rw [hSplit.decomp]
    exact rayleighForm_add_vec hSym hSplit.orth_op
  have hUpper : rayleighForm M w ≤ lamTop - gap * eucSqNorm wPerp := by
    have hB1 := hSplit.sig_bound
    have hB2 := hSplit.perp_bound
    have hLin :
        lamTop * eucSqNorm wSig + (lamTop - gap) * eucSqNorm wPerp =
          lamTop * (eucSqNorm wSig + eucSqNorm wPerp) - gap * eucSqNorm wPerp := by
      ring
    rw [hSigPerpOne, mul_one] at hLin
    linarith
  have hGapMul : gap * eucSqNorm wPerp ≤ 2 * frobNorm E := by
    linarith
  have hPerpLe : eucSqNorm wPerp ≤ (2 * frobNorm E) / gap :=
    (le_div_iff₀ hGap).mpr (by linarith [mul_comm gap (eucSqNorm wPerp)])
  have hSigGe : 1 - (2 * frobNorm E) / gap ≤ eucSqNorm wSig := by
    linarith
  have hFracLt : (2 * frobNorm E) / gap < 1 :=
    (div_lt_iff₀ hGap).mpr (by linarith)
  have hSigPos : 0 < eucSqNorm wSig := by
    linarith
  exact ⟨hGap, hPerturb, hPerpLe, hSigGe, hSigPos, hLower⟩

/-- **Top-Eigenvector Alignment Corollary (`top_eigenvector_alignment_preserved`):**
Specializes `subspace_alignment_preserved` to a unit top eigenvector `uTop` (`M uTop = lamTop • uTop`)
whose orthogonal complement satisfies `rayleighForm M v ≤ (lamTop - gap) * eucSqNorm v`:
any empirical winner `w` retains `(eucDot uTop w) ^ 2 ≥ 1 - 2 * frobNorm E / gap > 0`. -/
theorem top_eigenvector_alignment_preserved {d : ℕ} {M E : Fin d → Fin d → ℝ}
    (hSym : IsSymmetricMat M) {uTop w : Fin d → ℝ} {lamTop gap : ℝ}
    (hGap : 0 < gap)
    (hPerturb : 2 * frobNorm E < gap)
    (huUnit : eucSqNorm uTop = 1)
    (huEig : IsEigenvec M uTop lamTop)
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
    rw [eucDot_sub_right, eucDot_smul_right]
    have hUU : eucDot uTop uTop = 1 := huUnit
    rw [hUU]
    ring
  have hOrthVec : eucDot wSig wPerp = 0 := by
    unfold wSig
    rw [eucDot_smul_left, hDotPerp, mul_zero]
  have hOrthOp : quadForm M wSig wPerp = 0 := by
    unfold wSig
    rw [quadForm_smul_left, quadForm_symm hSym uTop wPerp]
    unfold quadForm
    rw [huEig, eucDot_smul_right, eucDot_comm wPerp uTop, hDotPerp, mul_zero, mul_zero]
  have hRayU : rayleighForm M uTop = lamTop := by
    unfold rayleighForm quadForm
    rw [huEig, eucDot_smul_right]
    have hUU : eucDot uTop uTop = 1 := huUnit
    rw [hUU, mul_one]
  have hSigBound : rayleighForm M wSig ≤ lamTop * eucSqNorm wSig := by
    unfold rayleighForm wSig
    rw [quadForm_smul_left, quadForm_smul_right, eucSqNorm_smul, huUnit]
    change c * (c * rayleighForm M uTop) ≤ lamTop * (c ^ 2 * 1)
    rw [hRayU]
    linarith [show c * (c * lamTop) = lamTop * (c ^ 2 * 1) by ring]
  have hWit := subspace_alignment_preserved hSym hGap hPerturb huUnit (le_of_eq hRayU.symm)
    ⟨hDecomp, hwUnit, hOrthVec, hOrthOp, hSigBound, hComplementGap wPerp hDotPerp⟩ hEmpBeats
  have hEqSq : eucSqNorm wSig = c ^ 2 := by
    unfold wSig
    rw [eucSqNorm_smul, huUnit, mul_one]
  exact ⟨hEqSq ▸ hWit.sig_energy_ge, hEqSq ▸ hWit.sig_energy_pos⟩

/-! ## 3. Finite-Sample Chebyshev Concentration Floor `N_crit(gap, δ)` & Ville Bridge -/

/-- Event probability under finite probability law `μ : ObservationalFidelity.FinDist Ω`. -/
noncomputable def probOf {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) (E : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if E ω then μ.w ω else 0

/-- Expectation of `X : Ω → ℝ` under `μ : ObservationalFidelity.FinDist Ω`. -/
def expectVal {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * X ω

theorem probOf_nonneg {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) (E : Ω → Prop) :
    0 ≤ probOf μ E := by
  unfold probOf
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact μ.nonneg ω
  · exact le_rfl

theorem probOf_le_one {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) (E : Ω → Prop) :
    probOf μ E ≤ 1 := by
  unfold probOf
  calc
    ∑ ω : Ω, (if E ω then μ.w ω else 0)
        ≤ ∑ ω : Ω, μ.w ω := Finset.sum_le_sum fun ω _ => by
            split_ifs
            · exact le_rfl
            · exact μ.nonneg ω
    _ = 1 := μ.sum_eq_one

theorem probOf_mono {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) {E₁ E₂ : Ω → Prop}
    (hSub : ∀ ω, E₁ ω → E₂ ω) :
    probOf μ E₁ ≤ probOf μ E₂ := by
  unfold probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hSub ω h1) h2
  · exact μ.nonneg ω
  · exact le_rfl

/-- **Finite-Support Markov Inequality (`markov_finDist`):**
For any nonnegative observable `X : Ω → ℝ` and `0 < t`, `probOf μ (fun ω => t ≤ X ω) ≤ E[X] / t`. -/
theorem markov_finDist {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) (X : Ω → ℝ) (hNonneg : ∀ ω, 0 ≤ X ω)
    {t : ℝ} (ht : 0 < t) :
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

/-- Empirical average of `N` matrix perturbations `sampleErr : Fin N → Ω → Fin d → Fin d → ℝ`. -/
noncomputable def avgMatrixErr {N d : ℕ} {Ω : Type*}
    (sampleErr : Fin N → Ω → Fin d → Fin d → ℝ) (ω : Ω) : Fin d → Fin d → ℝ :=
  fun a b => (1 / (N : ℝ)) * ∑ i : Fin N, sampleErr i ω a b

/-- **`1 / N` Empirical Frobenius Variance Decay (`avg_uncorrelated_frobSqNorm_decay`):**
For `N ≥ 1` uncorrelated matrix-valued samples (`E[⟨E_i, E_j⟩_F] = 0` for `i ≠ j`), each with
second moment `E[‖E_i‖_F²] ≤ sigmaSq`, the empirical mean satisfies `E[‖avgErr‖_F²] ≤ sigmaSq / N`. -/
theorem avg_uncorrelated_frobSqNorm_decay {N d : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : ObservationalFidelity.FinDist Ω) (hN : 0 < N)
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
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp only [hEntry]
    rw [Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum], ← Finset.mul_sum]
    congr 1
    have hSwapAB : ∀ a : Fin d,
        (∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N, sampleErr i ω a b * sampleErr j ω a b) =
          ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin d, sampleErr i ω a b * sampleErr j ω a b := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => hSwapAB a]
    rw [Finset.sum_comm]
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
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp only [hPull]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rfl
  have hDiagSum :
      (∑ i : Fin N, ∑ j : Fin N, pairExp i j) ≤ (N : ℝ) * sigmaSq := by
    have hRowLe : ∀ i : Fin N, (∑ j : Fin N, pairExp i j) ≤ sigmaSq := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => hUncorr i j hj.symm)
        (fun hi => absurd (Finset.mem_univ i) hi)]
      have hSame :
          (expectVal μ fun ω => ∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr i ω a b) =
            expectVal μ (fun ω => frobSqNorm (sampleErr i ω)) := by
        unfold expectVal frobSqNorm matRow eucSqNorm eucDot
        rfl
      change (expectVal μ fun ω => ∑ a : Fin d, ∑ b : Fin d, sampleErr i ω a b * sampleErr i ω a b) ≤ sigmaSq
      rw [hSame]
      exact hVar i
    calc
      ∑ i : Fin N, ∑ j : Fin N, pairExp i j
          ≤ ∑ _i : Fin N, sigmaSq := Finset.sum_le_sum fun i _ => hRowLe i
      _ = (N : ℝ) * sigmaSq := by simp
  rw [hExpectEq]
  calc
    (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, pairExp i j
        ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * sigmaSq) :=
          mul_le_mul_of_nonneg_left hDiagSum (by positivity)
    _ = sigmaSq / (N : ℝ) := by
          field_simp [hNPos.ne']

/-- Critical Chebyshev sample concentration floor `N_crit(gap, δ) = 4 σ² / (δ * gap²)`. -/
noncomputable def nCrit (sigmaSq gap delta : ℝ) : ℝ :=
  (4 * sigmaSq) / (delta * gap ^ 2)

/-- Named Prop-witness bundling the Chebyshev `N_crit` tail guarantee and existence of an aligned
good realization when `δ < 1`. -/
structure ChebyshevNCritWitness {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : ObservationalFidelity.FinDist Ω) (E_N : Ω → Fin d → Fin d → ℝ)
    (sigmaSq gap delta : ℝ) (N : ℕ) : Prop where
  n_ge_nCrit : nCrit sigmaSq gap delta ≤ (N : ℝ)
  chebyshev_tail_le_delta : probOf μ (fun ω => gap / 2 ≤ frobNorm (E_N ω)) ≤ delta
  good_realization_exists : delta < 1 →
    ∃ ω : Ω, 0 < μ.w ω ∧ 2 * frobNorm (E_N ω) < gap

/-- **Finite-Sample Chebyshev Concentration Floor (`finite_sample_chebyshev_nCrit`):**
Given `0 < gap`, `0 < delta`, `0 < N`, `E[‖E_N‖_F²] ≤ sigmaSq / N`, and
`nCrit sigmaSq gap delta ≤ N`, the spectral-gap violation probability `P(2 * ‖E_N‖_F ≥ gap)` is
at most `delta`; whenever `delta < 1`, at least one positive-weight sample satisfies
`2 * ‖E_N ω‖_F < gap` (where `subspace_alignment_preserved` applies). -/
theorem finite_sample_chebyshev_nCrit {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : ObservationalFidelity.FinDist Ω) (E_N : Ω → Fin d → Fin d → ℝ)
    {sigmaSq gap delta : ℝ} {N : ℕ}
    (hGap : 0 < gap) (hDelta : 0 < delta) (hN : 0 < N)
    (hVarBound : expectVal μ (fun ω => frobSqNorm (E_N ω)) ≤ sigmaSq / (N : ℝ))
    (hSampleGe : nCrit sigmaSq gap delta ≤ (N : ℝ)) :
    ChebyshevNCritWitness μ E_N sigmaSq gap delta N := by
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hThreshPos : 0 < gap ^ 2 / 4 := by positivity
  have hSub : ∀ ω : Ω, gap / 2 ≤ frobNorm (E_N ω) → gap ^ 2 / 4 ≤ frobSqNorm (E_N ω) := by
    intro ω hGe
    have hHalfNonneg : 0 ≤ gap / 2 := by positivity
    have hSq : (gap / 2) ^ 2 ≤ (frobNorm (E_N ω)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hHalfNonneg hGe
    rw [frobNorm_sq] at hSq
    linarith [show (gap / 2) ^ 2 = gap ^ 2 / 4 by ring]
  have hProbMono :
      probOf μ (fun ω => gap / 2 ≤ frobNorm (E_N ω)) ≤
        probOf μ (fun ω => gap ^ 2 / 4 ≤ frobSqNorm (E_N ω)) :=
    probOf_mono μ hSub
  have hMarkov := markov_finDist μ (fun ω => frobSqNorm (E_N ω))
    (fun ω => frobSqNorm_nonneg (E_N ω)) hThreshPos
  have hDenPos : 0 < delta * gap ^ 2 := mul_pos hDelta (sq_pos_of_pos hGap)
  have hScaled : 4 * sigmaSq ≤ (N : ℝ) * (delta * gap ^ 2) := by
    unfold nCrit at hSampleGe
    exact (div_le_iff₀ hDenPos).mp hSampleGe
  have hTail : probOf μ (fun ω => gap / 2 ≤ frobNorm (E_N ω)) ≤ delta := by
    have hDivBound : (sigmaSq / (N : ℝ)) / (gap ^ 2 / 4) ≤ delta := by
      have hEq : (sigmaSq / (N : ℝ)) / (gap ^ 2 / 4) = (4 * sigmaSq) / ((N : ℝ) * gap ^ 2) := by
        field_simp [hNPos.ne', hGap.ne']
      rw [hEq]
      have hNGapPos : 0 < (N : ℝ) * gap ^ 2 := mul_pos hNPos (sq_pos_of_pos hGap)
      rw [div_le_iff₀ hNGapPos]
      linarith [hScaled, show delta * ((N : ℝ) * gap ^ 2) = (N : ℝ) * (delta * gap ^ 2) by ring]
    calc
      probOf μ (fun ω => gap / 2 ≤ frobNorm (E_N ω))
          ≤ probOf μ (fun ω => gap ^ 2 / 4 ≤ frobSqNorm (E_N ω)) := hProbMono
      _ ≤ expectVal μ (fun ω => frobSqNorm (E_N ω)) / (gap ^ 2 / 4) := hMarkov
      _ ≤ (sigmaSq / (N : ℝ)) / (gap ^ 2 / 4) :=
            div_le_div_of_nonneg_right hVarBound hThreshPos.le
      _ ≤ delta := hDivBound
  have hGood : delta < 1 → ∃ ω : Ω, 0 < μ.w ω ∧ 2 * frobNorm (E_N ω) < gap := by
    intro hDeltaLt
    by_contra hNone
    have hAll : ∀ ω : Ω, 0 < μ.w ω → gap ≤ 2 * frobNorm (E_N ω) := fun ω hw => by
      by_contra hLt
      exact hNone ⟨ω, hw, not_le.mp hLt⟩
    have hBad : probOf μ (fun ω => gap / 2 ≤ frobNorm (E_N ω)) = 1 := by
      unfold probOf
      have hSumEq :
          (∑ ω : Ω, if gap / 2 ≤ frobNorm (E_N ω) then μ.w ω else 0) = ∑ ω : Ω, μ.w ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hw : 0 < μ.w ω
        · have hGe : gap / 2 ≤ frobNorm (E_N ω) := by linarith [hAll ω hw]
          rw [if_pos hGe]
        · have hw0 : μ.w ω = 0 := le_antisymm (not_lt.mp hw) (μ.nonneg ω)
          split_ifs
          · rfl
          · exact hw0.symm
      rw [hSumEq, μ.sum_eq_one]
    linarith
  exact ⟨hSampleGe, hTail, hGood⟩

/-- Named Prop-witness joining `SampleRankDriftCone.FeasibleConeViabilityWitness`,
Chebyshev `nCrit` tail control, subspace alignment preservation, and anytime Ville false-birth
bounds. -/
structure JointDiscoverySpectralWitness {Ω Obs : Type*} [Fintype Ω] [Fintype Obs] {d : ℕ}
    (p : FourWayPhaseParams) (maxResidual : Nat) (s₀ : DiscoveryState)
    (μ : ObservationalFidelity.FinDist Ω) (E_N : Ω → Fin d → Fin d → ℝ)
    (sigmaSq gap delta : ℝ)
    (K : List Obs → ObservationalFidelity.FinDist Obs) (M_ville : List Obs → ℝ)
    (α : ℝ) (T : ℕ) : Prop where
  cone_viability : FeasibleConeViabilityWitness p maxResidual s₀
  chebyshev_nCrit : ChebyshevNCritWitness μ E_N sigmaSq gap delta p.sampleCount
  ville_false_birth_le : treeProb K (crossed M_ville (1 / α)) [] T ≤ α

/-- **Joint L1+L2 Cone, Chebyshev `N_crit`, and Anytime Ville Certificate
(`cone_and_nCrit_joint_certificate`):**
Couples `p.sampleCount` from `SampleRankDriftCone.FourWayPhaseParams` with both the discrete
four-way viability cone (`FeasibleConeViabilityWitness`) and the quantitative Chebyshev
concentration bound (`nCrit sigmaSq gap delta ≤ p.sampleCount`), together with anytime-valid
Ville false-birth control (`ConstructiveSynthesis.Ville.anytime_ville_inequality`). -/
theorem cone_and_nCrit_joint_certificate {Ω Obs : Type*} [Fintype Ω] [Fintype Obs] {d : ℕ}
    (p : FourWayPhaseParams) (maxResidual : Nat) (s₀ : DiscoveryState)
    (hCone : FeasibleCone p) (hInit : ViableGuard p maxResidual s₀)
    (μ : ObservationalFidelity.FinDist Ω) (E_N : Ω → Fin d → Fin d → ℝ)
    {sigmaSq gap delta : ℝ}
    (hGap : 0 < gap) (hDelta : 0 < delta) (hN : 0 < p.sampleCount)
    (hVarBound : expectVal μ (fun ω => frobSqNorm (E_N ω)) ≤ sigmaSq / (p.sampleCount : ℝ))
    (hSampleGe : nCrit sigmaSq gap delta ≤ (p.sampleCount : ℝ))
    (K : List Obs → ObservationalFidelity.FinDist Obs) (M_ville : List Obs → ℝ) {α : ℝ}
    (hα : 0 < α) (hsm : IsNonnegSupermartingale K M_ville) (hM0 : M_ville [] ≤ 1) (T : ℕ) :
    JointDiscoverySpectralWitness p maxResidual s₀ μ E_N sigmaSq gap delta K M_ville α T :=
  ⟨feasible_discovery_cone_preserves_viability p maxResidual s₀ hCone hInit,
   finite_sample_chebyshev_nCrit μ E_N hGap hDelta hN hVarBound hSampleGe,
   anytime_ville_inequality K M_ville hα hsm hM0 T⟩

/-! ## 4. Inhabited Subthreshold Countermodel (`subthreshold_sample_noise_inverts_top_eigendirection`) -/

/-- Population 2×2 symmetric operator `diag(1, 0)` with top eigenvalue `1` and gap `1`. -/
def popDiagOp2 : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0

/-- Subthreshold finite-sample perturbation `diag(-3/5, 4/5)` with exact unit Frobenius norm `1`. -/
noncomputable def noisePerturbOp2 : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then -(3 / 5 : ℝ)
    else if i.1 = 1 ∧ j.1 = 1 then (4 / 5 : ℝ)
    else 0

/-- First standard basis direction `e₀ = (1, 0)` in `ℝ²`. -/
def basis2_0 : Fin 2 → ℝ := fun i => if i.1 = 0 then 1 else 0

/-- Second standard basis direction `e₁ = (0, 1)` in `ℝ²`. -/
def basis2_1 : Fin 2 → ℝ := fun i => if i.1 = 1 then 1 else 0

/-- Symmetric 2-point finite sample-noise law (`weight = 1 / 2` on `{true, false}`). -/
noncomputable def subthresholdTwoPointLaw : ObservationalFidelity.FinDist Bool where
  w _ := (1 / 2 : ℝ)
  nonneg _ := by norm_num
  sum_eq_one := by
    rw [Fintype.sum_bool]
    norm_num

/-- Signed realization of `noisePerturbOp2` under `subthresholdTwoPointLaw`. -/
noncomputable def subthresholdSampleNoise (b : Bool) : Fin 2 → Fin 2 → ℝ :=
  if b then noisePerturbOp2 else fun i j => -noisePerturbOp2 i j

/-- Named Prop-witness certifying subthreshold sample count (`N = 1 < N_crit = 16`),
noise Frobenius breach (`gap ≤ 2 * frobNorm noise`), probability `> δ`, and complete inversion
of the empirical top eigendirection from `e₀` to the orthogonal vector `e₁`. -/
structure SubthresholdInversionWitness : Prop where
  pop_symmetric : IsSymmetricMat popDiagOp2
  pop_gap_one : rayleighForm popDiagOp2 basis2_0 = 1 ∧ rayleighForm popDiagOp2 basis2_1 = 0
  sample_below_nCrit : (1 : ℝ) < nCrit 1 1 (1 / 4)
  noise_frob_eq_one : frobNorm noisePerturbOp2 = 1
  breaches_half_gap : (1 : ℝ) ≤ 2 * frobNorm noisePerturbOp2
  failure_prob_exceeds_delta :
    (1 / 4 : ℝ) < probOf subthresholdTwoPointLaw (fun b => (1 / 2 : ℝ) ≤ frobNorm (subthresholdSampleNoise b))
  empirical_top_inverted :
    rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2_0 <
      rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2_1
  inverted_eigenvector_orth :
    IsEigenvec (matAdd popDiagOp2 noisePerturbOp2) basis2_1 (4 / 5 : ℝ) ∧
    eucDot basis2_0 basis2_1 = 0

/-- **Explicit Inhabited Subthreshold Countermodel (`subthreshold_sample_noise_inverts_top_eigendirection`):**
At `N = 1 < N_crit(1, 1/4) = 16` (`sigmaSq = 1`, `gap = 1`, `delta = 1/4`), the subthreshold
perturbation `noisePerturbOp2 = diag(-3/5, 4/5)` has exact Frobenius norm `1` (violating
`2 * perturbNorm < gap`), occurs with probability `1 > 1/4` under `subthresholdTwoPointLaw`,
and strictly inverts the top eigendirection from `e₀` (`2/5`) to orthogonal `e₁` (`4/5`). -/
theorem subthreshold_sample_noise_inverts_top_eigendirection :
    SubthresholdInversionWitness := by
  have hPopSym : IsSymmetricMat popDiagOp2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [popDiagOp2]
  have hPop0 : rayleighForm popDiagOp2 basis2_0 = 1 := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, popDiagOp2, basis2_0]
  have hPop1 : rayleighForm popDiagOp2 basis2_1 = 0 := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, popDiagOp2, basis2_1, Fin.sum_univ_two]
  have hNCrit : (1 : ℝ) < nCrit 1 1 (1 / 4) := by
    unfold nCrit
    norm_num
  have hNoiseSq : frobSqNorm noisePerturbOp2 = 1 := by
    simp [frobSqNorm, matRow, eucSqNorm, eucDot, noisePerturbOp2, Fin.sum_univ_two]
    norm_num
  have hNoiseNorm : frobNorm noisePerturbOp2 = 1 := by
    unfold frobNorm
    rw [hNoiseSq, Real.sqrt_one]
  have hBreach : (1 : ℝ) ≤ 2 * frobNorm noisePerturbOp2 := by
    rw [hNoiseNorm]
    norm_num
  have hNegNoiseSq : frobSqNorm (fun i j => -noisePerturbOp2 i j) = 1 := by
    simp [frobSqNorm, matRow, eucSqNorm, eucDot, noisePerturbOp2, Fin.sum_univ_two]
    norm_num
  have hNegNoiseNorm : frobNorm (fun i j => -noisePerturbOp2 i j) = 1 := by
    unfold frobNorm
    rw [hNegNoiseSq, Real.sqrt_one]
  have hFailProb :
      (1 / 4 : ℝ) < probOf subthresholdTwoPointLaw
        (fun b => (1 / 2 : ℝ) ≤ frobNorm (subthresholdSampleNoise b)) := by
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
    simp [subthresholdTwoPointLaw]
    norm_num
  have hEmp0 : rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2_0 = (2 / 5 : ℝ) := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, matAdd, popDiagOp2, noisePerturbOp2,
      basis2_0]
    norm_num
  have hEmp1 : rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2_1 = (4 / 5 : ℝ) := by
    simp [rayleighForm, quadForm, eucDot, matVec, matRow, matAdd, popDiagOp2, noisePerturbOp2,
      basis2_1, Fin.sum_univ_two]
  have hInverted :
      rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2_0 <
        rayleighForm (matAdd popDiagOp2 noisePerturbOp2) basis2_1 := by
    rw [hEmp0, hEmp1]
    norm_num
  have hEig1 : IsEigenvec (matAdd popDiagOp2 noisePerturbOp2) basis2_1 (4 / 5 : ℝ) := by
    unfold IsEigenvec
    funext i
    fin_cases i <;>
      simp [matVec, matRow, eucDot, matAdd, popDiagOp2, noisePerturbOp2, basis2_1,
        Fin.sum_univ_two]
  have hOrth01 : eucDot basis2_0 basis2_1 = 0 := by
    simp [eucDot, basis2_0, basis2_1, Fin.sum_univ_two]
  exact ⟨hPopSym, ⟨hPop0, hPop1⟩, hNCrit, hNoiseNorm, hBreach, hFailProb, hInverted,
    ⟨hEig1, hOrth01⟩⟩

end FiniteSampleNonlinearDiscovery
