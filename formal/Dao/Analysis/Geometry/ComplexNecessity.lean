import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.QuantumRelativeEntropy
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Sym.Card

/-!
# Real Simulation, Local Tomography Dimension Tri-chotomy & Complex Necessity (`Dao.Analysis.Geometry.ComplexNecessity`)

Distilled from the archived `CausalSpaceProjection/ComplexNecessity.lean` into the live
Rank-1 geometry layer (`Dao.Analysis.Geometry`). Reuses live
`Dao.Analysis.Geometry.BaseNorm` (`BaseNormSpace`, `State`, `baseDist`, `IsOrderUnitInterval`,
`absTwoMulIntervalSubTraceLeBaseSeminorm` — live `BaseNorm` models effects directly as linear
functionals satisfying `IsOrderUnitInterval` rather than a separate `Effect` wrapper struct) and
`Dao.Analysis.Geometry.QuantumRelativeEntropy` (`DensityState`, `KrausChannel`).

## Proved Inside This Model

1. **2D real rotation generator & doubled-space real simulation (§1):**
   - `realRotGen` (`!![0, -1; 1, 0]`) satisfies `realRotGen_skew`, `realRotGen_sq` (`J² = -1`),
     and `realRotGen_no_real_eigenvalue`.
   - `realRot2D` satisfies `realRot2D_orthogonal` and `realRot2D_add`;
     `complexGeneratorObservableBijection` gives `Mᴴ = -M ↔ Matrix.IsHermitian (Complex.I • M)`.
   - `realQuantumBaseNormSpace` instantiates `BaseNormSpace (RealSymMat n)`.
   - `realifyMat` embeds every complex matrix on `n` into a doubled real matrix on `n × Fin 2`
     preserving multiplication, adjoint (`conjTranspose ↦ transpose`), identity, subtraction,
     positive semidefiniteness, normalized states (`realifyState`), valid POVM effects
     (`realifyEffect_valid`), and orthogonal unitaries (`realifyUnitary_orthogonal`).
   - Flagship `singleSystemRealReproducesComplex` (and `singleSystemRealProbabilityBounds`):
     every finite-dimensional complex experiment on `n` is reproduced identically by a doubled
     real system on `n × Fin 2`.
2. **Single-source Bell CHSH real attainment (§2):**
   - `realBellPhiPlus` (valid pure real two-rebit state) together with real symmetric involutions
     `realChshA₀`, `realChshA₁`, `realChshB₀`, `realChshB₁` attains the exact Tsirelson value
     `2 * Real.sqrt 2` (`singleSourceChshRealAttainsTsirelson`).
3. **Local tomography dimension tri-chotomy & complex local tomography (§3):**
   - Exact real vector-space dimensions `finrank_realSymMat` (`d(d+1)/2`),
     `finrank_complexHermMat` (`d²`), and `finrank_quatHermMat` (`d(2d-1)`), via explicit
     `ℝ`-linear coordinate equivalences (`realSymCoordinates`, `complexHermCoordinates`,
     `quatHermCoordinates`) on `RealSymMat`, `HermMat`, and `QuatHermMat`.
   - For all `dA ≥ 2`, `dB ≥ 2`: `realSymDim_strict_excess`, `complexHermDim_exact_product`,
     `quatHermDim_strict_deficit`, and flagship `complexUniqueLocalTomographyDim`.
   - `complexLocalTomographyHolds` and `complexLocalTomographyHoldsEffects`: product Hermitian
     observables (and already bounded product quantum effects) separate all composite complex
     Hermitian operators.
4. **Two-rebit real product-measurement blindness vs global separation (§4):**
   - `realSigmaYTensorSigmaY := realRotGen ⊗ₖ realRotGen` defines valid two-rebit real states
     `realBlindStatePlus` and `realBlindStateMinus` (`realBlindStatesValid`).
   - `realBlindStatesProductBlind`: identical trace expectations on every real product observable
     `A ⊗ₖ B` with symmetric `A, B`.
   - `realBlindStatesGlobalSeparation`, `realBlindStatesNe`, and flagship
     `realBlindStatesPovmAndBaseDistOne`: a valid global real binary POVM yields probabilities
     `1` vs `0` and exact `baseDist = 1` in live `realQuantumBaseNormSpace (Fin 2 × Fin 2)`.

## External Assumptions & Honest Scope (`DE-30`)

- **Finite-dimensional matrix models only:** All results concern finite matrix algebras over
  `ℝ`, `ℂ`, and `ℍ` (with all three Hermitian/symmetric dimensions established as genuine
  `Module.finrank ℝ` theorems: `finrank_realSymMat`, `finrank_complexHermMat`, and
  `finrank_quatHermMat`; no infinite-dimensional Hilbert spaces, C*-algebras, or field theories).
- **Composition-rule dependence:** `complexUniqueLocalTomographyDim` and
  `realBlindStatesProductBlind` rely on the standard tensor-product composition rule
  (`M_m ⊗ M_n`, symmetric/Hermitian subspaces on the product carrier) and local-tomography
  identifiability. The doubled real simulation (`singleSystemRealReproducesComplex`) already
  reproduces every *single-system* complex experiment identically, and `realBlindStatesPovmAndBaseDistOne`
  shows that real quantum theory distinguishes those states *globally*. Thus this does **not**
  claim complex numbers are necessary for single-system experiments, nor does it rule out
  non-tensorial or nonlocal real formulations (such as rebit simulation with an auxiliary flag).
- **No new physics claim:** Standard mathematical facts (Stueckelberg/Hardy/Renou-style
  finite-dimensional separation between real and complex local tomography and real CHSH
  attainment), not empirical tests of nature.
- **Tier:** `Horizon` mathematical substrate (`Dao.Analysis.Geometry`, Rank 1), domain-free
  and not downstream normative or empirical evidence.
- **Axioms:** Standard Mathlib axioms `[propext, Classical.choice, Quot.sound]` only; zero
  `sorry`, zero custom `axiom`.
-/

namespace Dao.Analysis.Geometry.ComplexNecessity

open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder Quaternion
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.QuantumRelativeEntropy

noncomputable section

/-! ## 1. Rotations, Phase Evolution & Doubled-Space Real Simulation -/

/-- The canonical 2D real quarter-turn generator `J = [[0, -1], [1, 0]]`. -/
def realRotGen : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem realRotGen_skew : realRotGenᵀ = -realRotGen := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [realRotGen, Matrix.transpose_apply]

theorem realRotGen_sq : realRotGen * realRotGen = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [realRotGen, Matrix.mul_apply, Fin.sum_univ_two]

theorem realRotGen_no_real_eigenvalue (r : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    realRotGen *ᵥ v ≠ r • v := by
  intro h
  have hs := congrArg (realRotGen *ᵥ ·) h
  dsimp only at hs
  rw [Matrix.mulVec_mulVec, realRotGen_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, h, smul_smul] at hs
  apply hv
  funext i
  have hi := congrFun hs i
  change -v i = (r * r) * v i at hi
  have hz : (r ^ 2 + 1) * v i = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- Planar rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def realRot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem realRot2D_orthogonal (θ : ℝ) : realRot2D θ * (realRot2D θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realRot2D, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem realRot2D_add (s t : ℝ) : realRot2D (s + t) = realRot2D s * realRot2D t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realRot2D, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Bijection between skew-Hermitian generators and Hermitian observables via multiplication by `i`. -/
theorem complexGeneratorObservableBijection {n : Type*} (M : Matrix n n ℂ) :
    Mᴴ = -M ↔ Matrix.IsHermitian (Complex.I • M) := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]
  constructor
  · intro h
    simp [h]
  · intro h
    have e := congrArg (Complex.I • ·) h
    simpa [smul_smul] using e

/-- Single-qubit phase-rotation unitary `diag(e^{-iθ}, e^{iθ})`. -/
def qubitPhaseUnitary (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * θ), 0; 0, Complex.exp (Complex.I * θ)]

theorem qubitPhaseUnitary_unitary (θ : ℝ) :
    (qubitPhaseUnitary θ)ᴴ * qubitPhaseUnitary θ = 1 ∧
      qubitPhaseUnitary θ * (qubitPhaseUnitary θ)ᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [qubitPhaseUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      ← Complex.exp_conj, ← Complex.exp_add]

theorem qubitPhaseUnitary_continuous : Continuous qubitPhaseUnitary := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [qubitPhaseUnitary] <;> fun_prop

theorem qubitPhaseUnitary_add (s t : ℝ) :
    qubitPhaseUnitary (s + t) = qubitPhaseUnitary s * qubitPhaseUnitary t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitPhaseUnitary, Matrix.mul_apply, Fin.sum_univ_two, mul_add, Complex.exp_add]

/-! ### The real symmetric operator space and live `BaseNormSpace` instance -/

/-- The transpose-fixed subspace of real matrices, with its inherited real module structure. -/
def realSymSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | Aᵀ = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' := fun h k => (Matrix.transpose_add _ _).trans (congrArg₂ (· + ·) h k)
  smul_mem' := fun c _ h => (Matrix.transpose_smul c _).trans (congrArg (c • ·) h)

/-- Type of real symmetric matrices on `n`. -/
abbrev RealSymMat (n : Type*) := ↥(realSymSubmodule n)

/-- Elementary real positive semidefiniteness: symmetric with nonnegative quadratic form. -/
def RealIsPosSemidef {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  Aᵀ = A ∧ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

theorem realGramPsd {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℝ) :
    RealIsPosSemidef (Lᵀ * L) := by
  refine ⟨by simp, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem realPsdSmul {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : RealIsPosSemidef A)
    {c : ℝ} (hc : 0 ≤ c) : RealIsPosSemidef (c • A) := by
  refine ⟨by rw [Matrix.transpose_smul, hA.1], fun v => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul]
  exact mul_nonneg hc (hA.2 v)

/-- Live `Dao.Analysis.Geometry.BaseNorm.BaseNormSpace` on real symmetric matrices `RealSymMat n`.
Every symmetric matrix decomposes as `(1/4) (X + 1)ᵀ (X + 1) - (1/4) (X - 1)ᵀ (X - 1)`. -/
def realQuantumBaseNormSpace (n : Type*) [Fintype n] [DecidableEq n] :
    BaseNormSpace (RealSymMat n) where
  cone A := RealIsPosSemidef A.1
  coneZero := ⟨rfl, by intro v; change 0 ≤ v ⬝ᵥ ((0 : Matrix n n ℝ) *ᵥ v); simp⟩
  coneAdd := fun {A B} hA hB => by
    refine ⟨(A + B).2, fun v => ?_⟩
    change 0 ≤ v ⬝ᵥ ((A.1 + B.1) *ᵥ v)
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (hA.2 v) (hB.2 v)
  coneSmul hc hA := realPsdSmul hA hc
  generating X := by
    let gram := fun L : Matrix n n ℝ => (1 / 4 : ℝ) • (Lᵀ * L)
    have hg (L : Matrix n n ℝ) : RealIsPosSemidef (gram L) :=
      realPsdSmul (realGramPsd L) (by norm_num)
    let P := gram (X.val + 1)
    let Q := gram (X.val - 1)
    refine ⟨⟨P, (hg _).1⟩, ⟨Q, (hg _).1⟩, hg _, hg _, Subtype.ext ?_⟩
    change X.val = P - Q
    have hs : X.valᵀ = X.val := X.property
    simp only [P, Q, gram, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      hs, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  trace := (Matrix.traceLinearMap n ℝ ℝ).comp (realSymSubmodule n).subtype
  traceNonneg := fun {X} h => by
    change 0 ≤ ∑ i, X.val i i
    refine Finset.sum_nonneg fun i _ => ?_
    simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using h.2 (Pi.single i 1)

/-! ### Realification of finite complex matrices on `n × Fin 2` -/

/-- Entrywise real block representation `z ↦ [[re z, -im z], [im z, re z]]`. -/
def realifyMat {m n : Type*} (A : Matrix m n ℂ) : Matrix (m × Fin 2) (n × Fin 2) ℝ :=
  Matrix.of fun (i, a) (j, b) =>
    let z := A i j
    (!![z.re, -z.im; z.im, z.re] : Matrix (Fin 2) (Fin 2) ℝ) a b

theorem realifyMat_injective {m n : Type*} :
    Function.Injective (realifyMat (m := m) (n := n)) := by
  intro A B h
  apply Matrix.ext
  intro i j
  exact Complex.ext (congrFun (congrFun h (i, 0)) (j, 0))
    (congrFun (congrFun h (i, 1)) (j, 0))

theorem realifyMat_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    realifyMat (A * B) = realifyMat A * realifyMat B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [realifyMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, ← Finset.sum_neg_distrib,
      sub_eq_add_neg, add_comm]

theorem realifyMat_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    realifyMat Aᴴ = (realifyMat A)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [realifyMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem realifyMat_trace {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (realifyMat A).trace = 2 * A.trace.re := by
  simp [Matrix.trace, realifyMat, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.re_sum, Finset.sum_add_distrib, two_mul]

theorem realifyMat_one {n : Type*} [DecidableEq n] :
    realifyMat (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j <;> fin_cases a <;> fin_cases b <;> simp [realifyMat, Matrix.one_apply, h]

theorem realifyMat_sub {m n : Type*} (A B : Matrix m n ℂ) :
    realifyMat (A - B) = realifyMat A - realifyMat B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [realifyMat]
  ring

private theorem traceReOfPsd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

private theorem traceReOfDensity {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : ρ.mat.trace.re = 1 := by
  rw [ρ.traceOne, Complex.one_re]

theorem realifyMat_preserves_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : RealIsPosSemidef (realifyMat A) := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hA.nonneg
  rw [hL, Matrix.star_eq_conjTranspose, realifyMat_mul, realifyMat_conjTranspose]
  simpa using realGramPsd (realifyMat L)ᵀ

/-- Embed a complex `DensityState n` as a normalized real `State` on `n × Fin 2`. -/
def realifyState {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    State (realQuantumBaseNormSpace (n × Fin 2)) where
  val := ⟨(1 / 2 : ℝ) • realifyMat ρ.mat,
    (realPsdSmul (realifyMat_preserves_psd ρ.psd) (by norm_num : (0 : ℝ) ≤ 1 / 2)).1⟩
  pos := realPsdSmul (realifyMat_preserves_psd ρ.psd) (by norm_num)
  unitOne := by
    change ((1 / 2 : ℝ) • realifyMat ρ.mat).trace = 1
    rw [Matrix.trace_smul, realifyMat_trace, traceReOfDensity ρ]
    norm_num

/-- Realified effect matrix on `n × Fin 2`. -/
abbrev realifyEffect {n : Type*} (E : Matrix n n ℂ) := realifyMat E

theorem realifyEffect_valid {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n ℂ}
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) :
    RealIsPosSemidef (realifyEffect E) ∧ RealIsPosSemidef (1 - realifyEffect E) :=
  ⟨realifyMat_preserves_psd hE, by
    simpa [realifyMat_sub, realifyMat_one] using realifyMat_preserves_psd hEc⟩

theorem realifyUnitary_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    (realifyMat U)ᵀ * realifyMat U = 1 ∧ realifyMat U * (realifyMat U)ᵀ = 1 := by
  rw [← realifyMat_conjTranspose, ← realifyMat_mul, ← realifyMat_mul, hU.1, hU.2, realifyMat_one]
  exact ⟨rfl, rfl⟩

/-- **Flagship Single-System Real Simulation:** every finite-dimensional complex experiment
`(ρ, U, E)` on `n` is reproduced identically by the doubled real system on `n × Fin 2`. -/
theorem singleSystemRealReproducesComplex {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (U E : Matrix n n ℂ) :
    (realifyMat E * (realifyMat U * ((1 / 2 : ℝ) • realifyMat ρ.mat) * (realifyMat U)ᵀ)).trace =
      (E * (U * ρ.mat * Uᴴ)).trace.re := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    ← realifyMat_conjTranspose, ← realifyMat_mul, ← realifyMat_mul, ← realifyMat_mul,
    realifyMat_trace, smul_eq_mul]
  ring

/-- For unitary evolution and a bounded complex POVM effect `0 ≤ E ≤ 1`, the reproduced real
trace expectation lies in `[0, 1]`. -/
theorem singleSystemRealProbabilityBounds {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (U E : Matrix n n ℂ) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) :
    (realifyEffect E * (realifyMat U * (realifyState ρ).val.val * (realifyMat U)ᵀ)).trace ∈
      Set.Icc (0 : ℝ) 1 := by
  change (realifyMat E * (realifyMat U * ((1 / 2 : ℝ) • realifyMat ρ.mat) *
    (realifyMat U)ᵀ)).trace ∈ _
  rw [singleSystemRealReproducesComplex]
  have hρ' : (U * ρ.mat * Uᴴ).PosSemidef := ρ.psd.mul_mul_conjTranspose_same U
  have hE_icc : E ∈ Set.Icc (0 : Matrix n n ℂ) 1 :=
    ⟨Matrix.nonneg_iff_posSemidef.mpr hE, Matrix.le_iff.mpr hEc⟩
  have hbounds := KrausChannel.readBounds hρ' hE_icc
  have htr : (U * ρ.mat * Uᴴ).trace.re = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.1, Matrix.one_mul, traceReOfDensity ρ]
  rw [htr] at hbounds
  exact hbounds

/-! ## 2. Real Single-Source Bell CHSH Attainment -/

/-- Entrywise complexification of a real matrix in the same dimension. -/
abbrev complexifyReal {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix

theorem complexifyReal_injective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (complexifyReal (n := n)) :=
  fun _ _ h => Matrix.ext fun i j => Complex.ofReal_injective (congrFun (congrFun h i) j)

theorem complexifyReal_trace {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (complexifyReal A).trace.re = A.trace := by
  simp [complexifyReal, Matrix.trace, Complex.re_sum]

theorem complexifyReal_transpose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    complexifyReal Aᵀ = (complexifyReal A)ᴴ := by
  ext i j
  simp [complexifyReal, Matrix.conjTranspose_apply]

theorem complexifyReal_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    complexifyReal (A ⊗ₖ B) = complexifyReal A ⊗ₖ complexifyReal B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  exact Complex.ofReal_mul _ _

/-- Real Bell state `|Φ⁺⟩⟨Φ⁺|` on two rebits. -/
def realBellPhiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0

/-- Alice's first CHSH observable `σ_z`. -/
def realChshA₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Alice's second CHSH observable `σ_x`. -/
def realChshA₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Bob's first CHSH observable `(σ_z + σ_x) / √2`. -/
def realChshB₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (realChshA₀ + realChshA₁)

/-- Bob's second CHSH observable `(σ_z - σ_x) / √2`. -/
def realChshB₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (realChshA₀ - realChshA₁)

/-- Predicate for a real symmetric involution (`Aᵀ = A` and `A² = 1`). -/
def RealSymmetricInvolution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  Aᵀ = A ∧ A * A = 1

theorem realBellPhiPlus_pure :
    ∃ ψ : Fin 2 × Fin 2 → ℝ, ψ ⬝ᵥ ψ = 1 ∧ Matrix.vecMulVec ψ ψ = realBellPhiPlus := by
  let ψ : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then Real.sqrt (1 / 2) else 0
  have h (p q : Fin 2 × Fin 2) : ψ p * ψ q = realBellPhiPlus p q := by
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp [ψ, hp, hq, realBellPhiPlus]
    rw [← mul_inv_rev, Real.mul_self_sqrt (by norm_num)]
  have hm : Matrix.vecMulVec ψ ψ = realBellPhiPlus := Matrix.ext h
  exact ⟨ψ, by rw [← Matrix.trace_vecMulVec, hm]; simp [realBellPhiPlus, Matrix.trace,
    Fintype.sum_prod_type], hm⟩

theorem realBellPhiPlus_valid :
    RealIsPosSemidef realBellPhiPlus ∧ realBellPhiPlus.trace = 1 := by
  obtain ⟨ψ, _, hm⟩ := realBellPhiPlus_pure
  refine ⟨⟨?_, fun v => ?_⟩, ?_⟩
  · ext i j
    simp [realBellPhiPlus, Matrix.transpose_apply, and_comm]
  · rw [← hm]
    have hq : v ⬝ᵥ (Matrix.vecMulVec ψ ψ *ᵥ v) = (v ⬝ᵥ ψ) * (v ⬝ᵥ ψ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    exact mul_self_nonneg _
  · simp [realBellPhiPlus, Matrix.trace, Fintype.sum_prod_type]

theorem realChsh_involutions :
    RealSymmetricInvolution realChshA₀ ∧ RealSymmetricInvolution realChshA₁ ∧
    RealSymmetricInvolution realChshB₀ ∧ RealSymmetricInvolution realChshB₁ := by
  have hsq2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [realChshA₀]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [realChshA₀, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [realChshA₁]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [realChshA₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realChshB₀, realChshA₀, realChshA₁]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [realChshB₀, realChshA₀, realChshA₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hsq2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realChshB₁, realChshA₀, realChshA₁]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [realChshB₁, realChshA₀, realChshA₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hsq2]

/-- **Flagship Real CHSH Attainment:** real amplitudes and real symmetric involutions on a
single-source Bell pair attain the exact Tsirelson value `2 * √2`. -/
theorem singleSourceChshRealAttainsTsirelson :
    (realBellPhiPlus * (realChshA₀ ⊗ₖ realChshB₀ + realChshA₀ ⊗ₖ realChshB₁ +
      realChshA₁ ⊗ₖ realChshB₀ - realChshA₁ ⊗ₖ realChshB₁)).trace = 2 * Real.sqrt 2 := by
  have hsq2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    realBellPhiPlus, realChshA₀, realChshA₁, realChshB₀, realChshB₁, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  field_simp [hne]
  nlinarith [hsq2]

/-! ## 3. Local Tomography Dimension Tri-chotomy & Complex Local Tomography -/

/-- The conjugate-transpose-fixed real subspace of complex matrices. -/
def hermSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℂ) where
  carrier := {A | Aᴴ = A}
  zero_mem' := Matrix.conjTranspose_zero
  add_mem' := fun h k => (Matrix.conjTranspose_add _ _).trans (congrArg₂ (· + ·) h k)
  smul_mem' := fun c A h => by
    change ((c : ℂ) • A)ᴴ = (c : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h]

/-- Type of complex Hermitian matrices on `n`. -/
abbrev HermMat (n : Type*) := ↥(hermSubmodule n)

/-- Live `Dao.Analysis.Geometry.BaseNorm.BaseNormSpace` on complex Hermitian matrices `HermMat n`. -/
def quantumBaseNormSpace (n : Type*) [Fintype n] [DecidableEq n] :
    BaseNormSpace (HermMat n) where
  cone A := A.1.PosSemidef
  coneZero := Matrix.PosSemidef.zero
  coneAdd hA hB := hA.add hB
  coneSmul {c A} hc hA := by
    have h : ((c : ℂ) • A.1).PosSemidef := hA.smul (Complex.zero_le_real.mpr hc)
    exact h
  generating X := by
    let gram := fun L : Matrix n n ℂ => ((1 / 4 : ℝ) : ℂ) • (Lᴴ * L)
    have hg (L : Matrix n n ℂ) : (gram L).PosSemidef :=
      (Matrix.posSemidef_conjTranspose_mul_self L).smul (Complex.zero_le_real.mpr (by norm_num))
    let P := gram (X.val + 1)
    let Q := gram (X.val - 1)
    refine ⟨⟨P, (hg _).isHermitian⟩, ⟨Q, (hg _).isHermitian⟩, hg _, hg _, Subtype.ext ?_⟩
    change X.val = P - Q
    have hs : X.valᴴ = X.val := X.property
    simp only [P, Q, gram, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hs, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, one_mul, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  trace :=
    { toFun := fun X => X.val.trace.re
      map_add' := fun X Y => by simp [Matrix.trace_add]
      map_smul' := fun r X => by
        change ((r : ℂ) • X.val).trace.re = r * X.val.trace.re
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] }
  traceNonneg := fun hX => traceReOfPsd hX

/-- Real dimension of `d × d` real symmetric matrices. -/
def realSymDim (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Real dimension of `d × d` complex Hermitian matrices. -/
def complexHermDim (d : ℕ) : ℕ := d * d

/-- Real dimension of `d × d` quaternionic Hermitian matrices. -/
def quatHermDim (d : ℕ) : ℕ := d * (2 * d - 1)

/-- Linear equivalence giving one real coordinate per unordered pair, including the diagonal. -/
def realSymCoordinates (n : Type*) : RealSymMat n ≃ₗ[ℝ] (Sym2 n → ℝ) where
  toFun A := Sym2.lift ⟨A.val, fun i j => congrFun (congrFun A.property j) i⟩
  invFun f := ⟨Matrix.of fun i j => f (Sym2.mk i j),
    Matrix.ext fun _ _ => congrArg f Sym2.eq_swap⟩
  left_inv _ := rfl
  right_inv _ := funext (Sym2.ind fun _ _ => rfl)
  map_add' _ _ := funext (Sym2.ind fun _ _ => rfl)
  map_smul' _ _ := funext (Sym2.ind fun _ _ => rfl)

theorem finrank_realSymMat (d : ℕ) :
    Module.finrank ℝ (RealSymMat (Fin d)) = realSymDim d := by
  rw [(realSymCoordinates (Fin d)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  simp [realSymDim, mul_comm]

/-- Linear equivalence `A ↦ ((i, j) ↦ Re A_{ij} + Im A_{ij})` between `HermMat n` and `n × n → ℝ`. -/
def complexHermCoordinates (n : Type*) : HermMat n ≃ₗ[ℝ] (n × n → ℝ) where
  toFun A p := (A.val p.1 p.2).re + (A.val p.1 p.2).im
  invFun f := ⟨Matrix.of fun i j =>
    (⟨(f (i, j) + f (j, i)) / 2, (f (i, j) - f (j, i)) / 2⟩ : ℂ), by
      ext i j
      apply Complex.ext <;> change _ = _ <;> simp <;> ring⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have h : star (A.val j i) = A.val i j := congrFun (congrFun A.property i) j
    have hre : (A.val j i).re = (A.val i j).re := by
      simpa [Complex.star_def] using congrArg Complex.re h
    have him : -(A.val j i).im = (A.val i j).im := by
      simpa [Complex.star_def] using congrArg Complex.im h
    apply Complex.ext
    · change ((A.val i j).re + (A.val i j).im + ((A.val j i).re + (A.val j i).im)) / 2 =
        (A.val i j).re
      linarith
    · change ((A.val i j).re + (A.val i j).im - ((A.val j i).re + (A.val j i).im)) / 2 =
        (A.val i j).im
      linarith
  right_inv f := by
    funext ⟨i, j⟩
    change (f (i, j) + f (j, i)) / 2 + (f (i, j) - f (j, i)) / 2 = f (i, j)
    ring
  map_add' A B := by
    funext ⟨i, j⟩
    change (A.val i j + B.val i j).re + (A.val i j + B.val i j).im = _
    simp [add_assoc, add_left_comm, add_comm]
  map_smul' r A := by
    funext ⟨i, j⟩
    change ((r : ℂ) * A.val i j).re + ((r : ℂ) * A.val i j).im = r * _
    simp [mul_add]

theorem finrank_complexHermMat (d : ℕ) :
    Module.finrank ℝ (HermMat (Fin d)) = complexHermDim d := by
  rw [(complexHermCoordinates (Fin d)).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [complexHermDim]

/-- The conjugate-transpose-fixed real subspace of quaternionic matrices. -/
def quatHermSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℍ[ℝ]) where
  carrier := {A | Aᴴ = A}
  zero_mem' := Matrix.conjTranspose_zero
  add_mem' := fun h k => (Matrix.conjTranspose_add _ _).trans (congrArg₂ (· + ·) h k)
  smul_mem' := fun c A h => by
    change (c • A)ᴴ = c • A
    refine Matrix.ext fun i j => ?_
    change star (c • A j i) = c • A i j
    rw [Quaternion.star_smul, show star (A j i) = A i j from congrFun (congrFun h i) j]

/-- Type of quaternionic Hermitian matrices on `n`. -/
abbrev QuatHermMat (n : Type*) := ↥(quatHermSubmodule n)

/-- Real coordinate equivalence for `d × d` quaternionic Hermitian matrices: `d` real diagonal
entries and `4` real coordinates (`re`, `imI`, `imJ`, `imK`) for each strictly upper-triangular
entry `i < j`. -/
def quatHermCoordinates (d : ℕ) :
    QuatHermMat (Fin d) ≃ₗ[ℝ]
      ((Fin d → ℝ) × ({ p : Fin d × Fin d // p.1 < p.2 } → (ℝ × ℝ × ℝ × ℝ))) where
  toFun A :=
    (fun i => (A.val i i).re,
     fun p => ((A.val p.1.1 p.1.2).re, (A.val p.1.1 p.1.2).imI,
               (A.val p.1.1 p.1.2).imJ, (A.val p.1.1 p.1.2).imK))
  invFun f := ⟨Matrix.of fun i j =>
    if hlt : i < j then
      let q := f.2 ⟨(i, j), hlt⟩
      ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
    else if hgt : j < i then
      let q := f.2 ⟨(j, i), hgt⟩
      star ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
    else
      ⟨f.1 i, 0, 0, 0⟩, by
    exact Matrix.ext fun i j => by
      change star _ = _
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnot : ¬ j < i := not_lt_of_gt hlt
        simp [hlt, hnot]
      · simp; rfl
      · have hnot : ¬ i < j := not_lt_of_gt hgt
        simp [hgt, hnot]⟩
  left_inv A := by
    apply Subtype.ext
    refine Matrix.ext fun i j => ?_
    have h : star (A.val j i) = A.val i j := congrFun (congrFun A.property i) j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · have himI : -(A.val i i).imI = (A.val i i).imI := by
        simpa using congrArg QuaternionAlgebra.imI h
      have himJ : -(A.val i i).imJ = (A.val i i).imJ := by
        simpa using congrArg QuaternionAlgebra.imJ h
      have himK : -(A.val i i).imK = (A.val i i).imK := by
        simpa using congrArg QuaternionAlgebra.imK h
      simp only [lt_self_iff_false, ↓reduceDIte, Matrix.of_apply]
      exact Quaternion.ext _ _ rfl (by linarith) (by linarith) (by linarith)
    · have hnot : ¬ i < j := not_lt_of_gt hgt
      simp only [hnot, hgt, ↓reduceDIte, Matrix.of_apply]
      exact h
  right_inv f :=
    Prod.ext
      (funext fun i => by simp)
      (funext fun ⟨⟨i, j⟩, hlt⟩ => by simp [hlt])
  map_add' A B :=
    Prod.ext
      (funext fun i => by change (A.val i i + B.val i i).re = _; simp)
      (funext fun ⟨⟨i, j⟩, _⟩ => by
        change ((A.val i j + B.val i j).re, (A.val i j + B.val i j).imI,
                (A.val i j + B.val i j).imJ, (A.val i j + B.val i j).imK) = _
        simp)
  map_smul' r A :=
    Prod.ext
      (funext fun i => by change (r • A.val i i).re = _; simp)
      (funext fun ⟨⟨i, j⟩, _⟩ => by
        change ((r • A.val i j).re, (r • A.val i j).imI,
                (r • A.val i j).imJ, (r • A.val i j).imK) = _
        simp)

private theorem cardStrictUpperFin (d : ℕ) :
    2 * Fintype.card { p : Fin d × Fin d // p.1 < p.2 } + d = d * d := by
  let eqv : Fin d × Fin d ≃
      { p : Fin d × Fin d // p.1 < p.2 } ⊕
        (Fin d ⊕ { p : Fin d × Fin d // p.1 < p.2 }) :=
    { toFun := fun p =>
        if hlt : p.1 < p.2 then Sum.inl ⟨p, hlt⟩
        else if hgt : p.2 < p.1 then Sum.inr (Sum.inr ⟨(p.2, p.1), hgt⟩)
        else Sum.inr (Sum.inl p.1)
      invFun := fun
        | Sum.inl p => p.1
        | Sum.inr (Sum.inl i) => (i, i)
        | Sum.inr (Sum.inr p) => (p.1.2, p.1.1)
      left_inv := fun ⟨i, j⟩ => by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt]
        · simp
        · simp [not_lt_of_gt hgt, hgt]
      right_inv := fun
        | Sum.inl ⟨⟨i, j⟩, hlt⟩ => by simp [hlt]
        | Sum.inr (Sum.inl i) => by simp
        | Sum.inr (Sum.inr ⟨⟨i, j⟩, hgt⟩) => by simp [not_lt_of_gt hgt, hgt] }
  have hcard := Fintype.card_congr eqv
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hcard
  omega

theorem finrank_quatHermMat (d : ℕ) :
    Module.finrank ℝ (QuatHermMat (Fin d)) = quatHermDim d := by
  rw [(quatHermCoordinates d).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype ℝ]
  have h4 : Module.finrank ℝ (ℝ × ℝ × ℝ × ℝ) = 4 := by
    simp [Module.finrank_prod]
  have hcard := cardStrictUpperFin d
  simp only [Fintype.card_fin, h4, Finset.sum_const, Finset.card_univ, smul_eq_mul, quatHermDim]
  cases d with
  | zero =>
    simp
  | succ k =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    nlinarith

theorem realSymDim_strict_excess (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    realSymDim dA * realSymDim dB < realSymDim (dA * dB) := by
  have hd (k : ℕ) : realSymDim k * 2 = k * (k + 1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one _)
  suffices (realSymDim dA * 2) * (realSymDim dB * 2) < (realSymDim (dA * dB) * 2) * 2 by
    nlinarith only [this]
  rw [hd, hd, hd]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  ring_nf
  omega

theorem complexHermDim_exact_product (dA dB : ℕ) :
    complexHermDim (dA * dB) = complexHermDim dA * complexHermDim dB := by
  unfold complexHermDim
  ring

theorem quatHermDim_strict_deficit (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    quatHermDim (dA * dB) < quatHermDim dA * quatHermDim dB := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  unfold quatHermDim
  have h (k : ℕ) : 2 * (2 + k) - 1 = 3 + 2 * k := by omega
  have hp : 2 * ((2 + a) * (2 + b)) - 1 = 7 + 4 * a + 4 * b + 2 * a * b := by
    rw [show 2 * ((2 + a) * (2 + b)) = (7 + 4 * a + 4 * b + 2 * a * b) + 1 by ring]
    omega
  rw [h, h, hp]
  ring_nf
  omega

/-- **Flagship Local Tomography Dimension Tri-chotomy:** among the three associative normed
division algebras (`ℝ`, `ℂ`, `ℍ`), only `ℂ` satisfies exact product dimension
`dim(AB) = dim(A) * dim(B)` for all `dA ≥ 2`, `dB ≥ 2`. -/
theorem complexUniqueLocalTomographyDim (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    realSymDim dA * realSymDim dB < realSymDim (dA * dB) ∧
    complexHermDim (dA * dB) = complexHermDim dA * complexHermDim dB ∧
    quatHermDim (dA * dB) < quatHermDim dA * quatHermDim dB :=
  ⟨realSymDim_strict_excess _ _ hA hB, complexHermDim_exact_product _ _,
    quatHermDim_strict_deficit _ _ hA hB⟩

/-! ### Product tomography in complex matrix theory -/

private def hermSymBasis {n : Type*} [DecidableEq n] (i j : n) : HermMat n :=
  ⟨((1 / 2 : ℝ) : ℂ) • (Matrix.single i j 1 + Matrix.single j i 1), by
    change (((1 / 2 : ℝ) : ℂ) • (Matrix.single i j 1 + Matrix.single j i 1))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single]
    simp [add_comm]⟩

private def hermSkewBasis {n : Type*} [DecidableEq n] (i j : n) : HermMat n :=
  ⟨(((1 / 2 : ℝ) : ℂ) * Complex.I) • (Matrix.single i j 1 - Matrix.single j i 1), by
    change ((((1 / 2 : ℝ) : ℂ) * Complex.I) • (Matrix.single i j 1 - Matrix.single j i 1))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single]
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, star_one]
    rw [mul_neg, neg_smul, ← smul_neg, neg_sub]⟩

/-- A complex-linear functional vanishing on all Hermitian matrices vanishes on every matrix unit. -/
theorem linearProbe_single_zero {n : Type*} [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] ℂ) (h : ∀ A : HermMat n, F A.val = 0) (i j : n) :
    F (Matrix.single i j 1) = 0 := by
  have hs := h (hermSymBasis i j)
  have hk := h (hermSkewBasis i j)
  change F (((1 / 2 : ℝ) : ℂ) • (Matrix.single i j 1 + Matrix.single j i 1)) = 0 at hs
  change F ((((1 / 2 : ℝ) : ℂ) * Complex.I) • (Matrix.single i j 1 - Matrix.single j i 1)) = 0 at hk
  rw [map_smul, map_add, smul_eq_mul] at hs
  rw [map_smul, map_sub, smul_eq_mul] at hk
  have a := (mul_eq_zero.mp hs).resolve_left (by norm_num)
  have b := (mul_eq_zero.mp hk).resolve_left (by norm_num [Complex.I_ne_zero])
  linear_combination (a + b) / 2

/-- **Complex Local Tomography (Observables):** product Hermitian observables separate all
composite complex Hermitian operators. -/
theorem complexLocalTomographyHolds {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X Y : HermMat (m × n))
    (h : ∀ (A : HermMat m) (B : HermMat n),
      ((A.val ⊗ₖ B.val) * X.val).trace.re = ((A.val ⊗ₖ B.val) * Y.val).trace.re) :
    X = Y := by
  let K : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ :=
    Matrix.kroneckerBilinear
  let F := (Matrix.traceLinearMap (m × n) ℂ ℂ).comp (LinearMap.mulRight ℂ (X.val - Y.val))
  have hz (A : HermMat m) (B : HermMat n) : F (K A.val B.val) = 0 := by
    let P := A.val ⊗ₖ B.val
    have hp : Pᴴ = P := by
      change (A.val ⊗ₖ B.val)ᴴ = A.val ⊗ₖ B.val
      rw [Matrix.conjTranspose_kronecker, show A.valᴴ = A.val from A.property,
        show B.valᴴ = B.val from B.property]
    have hr (D : HermMat (m × n)) : star (P * D.val).trace = (P * D.val).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        show D.valᴴ = D.val from D.property, hp, Matrix.trace_mul_comm]
    change (P * (X.val - Y.val)).trace = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    exact Complex.ext (h A B) ((Complex.conj_eq_iff_im.mp (hr X)).trans
      (Complex.conj_eq_iff_im.mp (hr Y)).symm)
  apply Subtype.ext
  apply Matrix.ext
  intro ⟨i, k⟩ ⟨j, l⟩
  have hleft (B : HermMat n) : F (K (Matrix.single j i 1) B.val) = 0 :=
    linearProbe_single_zero (F.comp (K.flip B.val)) (fun A => hz A B) j i
  have he := linearProbe_single_zero (F.comp (K (Matrix.single j i 1))) hleft l k
  change (((Matrix.single j i (1 : ℂ) ⊗ₖ Matrix.single l k 1) * (X.val - Y.val))).trace = 0 at he
  simpa [Matrix.single_kronecker_single, Matrix.trace_single_mul, sub_eq_zero] using he

/-- Every complex PSD matrix `P` satisfies `P ≤ (Re Tr(P) + 1) • I`. -/
theorem isPosSemidef_le_trace_add_one_mul_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    (((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P).PosSemidef := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hP.nonneg
  let R := Lᴴ
  have gram : P = Rᴴ * R := by
    simp only [R, Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] at hL ⊢
    exact hL
  have normForm (w : n → ℂ) : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have tr : P.trace.re = ∑ i, ∑ j, ‖R i j‖ ^ 2 := by
    rw [gram]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact Finset.sum_comm
  have hHerm : (((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P).IsHermitian := by
    change (((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, hP.isHermitian.eq]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v => ?_⟩
  have quad : (star v ⬝ᵥ (P *ᵥ v)).re = ∑ i, ‖(R *ᵥ v) i‖ ^ 2 := by
    rw [gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    exact normForm _
  have row (i : n) : ‖(R *ᵥ v) i‖ ^ 2 ≤
      (∑ j, ‖R i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
    calc
      _ ≤ (∑ j, ‖R i j‖ * ‖v j‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [Matrix.mulVec, dotProduct, norm_mul] using
          (norm_sum_le Finset.univ (fun j => R i j * v j))
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have bound : (star v ⬝ᵥ (P *ᵥ v)).re ≤ P.trace.re * (∑ j, ‖v j‖ ^ 2) := by
    rw [quad, tr, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => row i
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, normForm]
    nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖v j‖)]
  · have hconj : star (star v ⬝ᵥ ((((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P) *ᵥ v)) =
        star v ⬝ᵥ ((((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul', Pi.star_apply,
        star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star ((((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P) j i) =
          (((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P) i j :=
        congrFun (congrFun hHerm.eq i) j
      rw [hij]
      ring
    exact (Complex.conj_eq_iff_im.mp hconj).symm

/-- Every complex PSD matrix is a positive real scalar multiple of a bounded POVM effect. -/
theorem positive_matrix_effect_rescaling {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ∃ E : Matrix n n ℂ, (E.PosSemidef ∧ (1 - E).PosSemidef) ∧
      P = ((P.trace.re + 1 : ℝ) : ℂ) • E := by
  let a := P.trace.re + 1
  have ha : 0 < a := by dsimp [a]; linarith [traceReOfPsd hP]
  let E := ((a⁻¹ : ℝ) : ℂ) • P
  have cancel : (a⁻¹ : ℂ) * (a : ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast ha.ne')
  have complement : 1 - E = ((a⁻¹ : ℝ) : ℂ) • ((a : ℂ) • (1 : Matrix n n ℂ) - P) := by
    rw [smul_sub, smul_smul, Complex.ofReal_inv, cancel, one_smul]
    simp only [E, Complex.ofReal_inv]
  refine ⟨E, ⟨hP.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ha.le)), ?_⟩, ?_⟩
  · rw [complement]
    exact (isPosSemidef_le_trace_add_one_mul_one hP).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr ha.le))
  · dsimp only [E]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_smul]

/-- **Complex Local Tomography (Effects):** bounded product quantum effects `0 ≤ E ≤ 1`,
`0 ≤ F ≤ 1` already separate all composite complex Hermitian operators. -/
theorem complexLocalTomographyHoldsEffects {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X Y : HermMat (m × n))
    (h : ∀ (E : Matrix m m ℂ) (F : Matrix n n ℂ),
      (E.PosSemidef ∧ (1 - E).PosSemidef) →
      (F.PosSemidef ∧ (1 - F).PosSemidef) →
      ((E ⊗ₖ F) * X.val).trace.re = ((E ⊗ₖ F) * Y.val).trace.re) :
    X = Y := by
  have pos (P : Matrix m m ℂ) (Q : Matrix n n ℂ)
      (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
      ((P ⊗ₖ Q) * X.val).trace.re = ((P ⊗ₖ Q) * Y.val).trace.re := by
    obtain ⟨E, he, pe⟩ := positive_matrix_effect_rescaling hP
    obtain ⟨F, hf, qf⟩ := positive_matrix_effect_rescaling hQ
    calc
      _ = (P.trace.re + 1) * ((Q.trace.re + 1) * ((E ⊗ₖ F) * X.val).trace.re) := by
        conv_lhs => rw [pe, qf]
        simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
      _ = (P.trace.re + 1) * ((Q.trace.re + 1) * ((E ⊗ₖ F) * Y.val).trace.re) := by
        rw [h E F he hf]
      _ = _ := by
        conv_rhs => rw [pe, qf]
        simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
  apply complexLocalTomographyHolds X Y
  intro A B
  obtain ⟨P, Q, hP, hQ, a⟩ := (quantumBaseNormSpace m).generating A
  obtain ⟨R, S, hR, hS, b⟩ := (quantumBaseNormSpace n).generating B
  rw [a, b]
  change (((P.val - Q.val) ⊗ₖ (R.val - S.val)) * X.val).trace.re =
    (((P.val - Q.val) ⊗ₖ (R.val - S.val)) * Y.val).trace.re
  have expand : (P.val - Q.val) ⊗ₖ (R.val - S.val) =
      (P.val ⊗ₖ R.val - P.val ⊗ₖ S.val) - (Q.val ⊗ₖ R.val - Q.val ⊗ₖ S.val) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply]
    ring
  rw [expand]
  simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [pos P.val R.val hP hR, pos P.val S.val hP hS,
    pos Q.val R.val hQ hR, pos Q.val S.val hQ hS]

/-! ## 4. Two-Rebit Product-Measurement Blindness vs Global Separation -/

/-- The real symmetric involution `J ⊗ J` (real analogue of `σ_y ⊗ σ_y`). -/
def realSigmaYTensorSigmaY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  realRotGen ⊗ₖ realRotGen

theorem realSigmaYTensorSigmaY_symm : realSigmaYTensorSigmaYᵀ = realSigmaYTensorSigmaY := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [realSigmaYTensorSigmaY, realRotGen]

theorem realSigmaYTensorSigmaY_sq :
    realSigmaYTensorSigmaY * realSigmaYTensorSigmaY = 1 := by
  unfold realSigmaYTensorSigmaY
  rw [← Matrix.mul_kronecker_mul, realRotGen_sq]
  convert Matrix.one_kronecker_one (α := ℝ) (m := Fin 2) (n := Fin 2) using 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

theorem realSigmaYTensorSigmaY_trace : realSigmaYTensorSigmaY.trace = 0 := by
  rw [realSigmaYTensorSigmaY, Matrix.trace_kronecker]
  norm_num [realRotGen, Matrix.trace, Fin.sum_univ_two]

/-- Positive eigen-sector normalized real state `(1/4)(I + J ⊗ J)`. -/
def realBlindStatePlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 4 : ℝ) • (1 + realSigmaYTensorSigmaY)

/-- Negative eigen-sector normalized real state `(1/4)(I - J ⊗ J)`. -/
def realBlindStateMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 4 : ℝ) • (1 - realSigmaYTensorSigmaY)

/-- For a real symmetric involution `G`, `1 + G` is a scaled Gram matrix and hence PSD. -/
theorem realOneAddInvolutionPsd {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hs : Gᵀ = G) (hg : G * G = 1) : RealIsPosSemidef (1 + G) := by
  have hid : (1 / 2 : ℝ) • ((1 + G)ᵀ * (1 + G)) = 1 + G := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, hs, Matrix.add_mul, Matrix.mul_add,
      one_mul, mul_one, hg]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [← hid]
  exact realPsdSmul (realGramPsd _) (by norm_num)

theorem realBlindStatesValid :
    (RealIsPosSemidef realBlindStatePlus ∧ realBlindStatePlus.trace = 1) ∧
    (RealIsPosSemidef realBlindStateMinus ∧ realBlindStateMinus.trace = 1) := by
  have hm := realOneAddInvolutionPsd (G := -realSigmaYTensorSigmaY)
    (by simp [realSigmaYTensorSigmaY_symm]) (by simp [realSigmaYTensorSigmaY_sq])
  refine ⟨⟨realPsdSmul (realOneAddInvolutionPsd realSigmaYTensorSigmaY_symm
    realSigmaYTensorSigmaY_sq) (by norm_num), ?_⟩, ⟨realPsdSmul
    (by simpa [sub_eq_add_neg] using hm) (by norm_num), ?_⟩⟩ <;>
    norm_num [realBlindStatePlus, realBlindStateMinus, Matrix.trace_add, Matrix.trace_sub,
      realSigmaYTensorSigmaY_trace, Matrix.trace_smul, Matrix.trace_one]

theorem realBlindStatesGlobalSeparation :
    (realSigmaYTensorSigmaY * realBlindStatePlus).trace = 1 ∧
    (realSigmaYTensorSigmaY * realBlindStateMinus).trace = -1 := by
  constructor <;> norm_num [realBlindStatePlus, realBlindStateMinus, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_sub, realSigmaYTensorSigmaY_sq, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_one, realSigmaYTensorSigmaY_trace]

theorem realBlindStatesNe : realBlindStatePlus ≠ realBlindStateMinus := by
  intro h
  have hp := realBlindStatesGlobalSeparation.1
  rw [h, realBlindStatesGlobalSeparation.2] at hp
  norm_num at hp

/-- Every real product observable `A ⊗ₖ B` (with symmetric `A`, `B`) yields the exact same
expectation value on `realBlindStatePlus` and `realBlindStateMinus`. -/
theorem realBlindStatesProductBlind (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ((A ⊗ₖ B) * realBlindStatePlus).trace = ((A ⊗ₖ B) * realBlindStateMinus).trace := by
  have hz (M : Matrix (Fin 2) (Fin 2) ℝ) (h : Mᵀ = M) : (M * realRotGen).trace = 0 := by
    have e := congrFun (congrFun h 0) 1
    change M 1 0 = M 0 1 at e
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, realRotGen, e]
  have hr : ((A ⊗ₖ B) * realSigmaYTensorSigmaY).trace = 0 := by
    rw [realSigmaYTensorSigmaY, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      hz A hA, hz B hB, mul_zero]
  simp [realBlindStatePlus, realBlindStateMinus, Matrix.mul_add, Matrix.mul_sub,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, hr]

/-- Global real POVM projector onto the `+1` sector of `J ⊗ J`. -/
def realBlindPOVMPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + realSigmaYTensorSigmaY)

/-- Global real POVM projector onto the `-1` sector of `J ⊗ J`. -/
def realBlindPOVMMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 - realSigmaYTensorSigmaY)

/-- `realBlindStatePlus` packaged as a live `BaseNorm.State`. -/
def realBlindStatePlusState : State (realQuantumBaseNormSpace (Fin 2 × Fin 2)) where
  val := ⟨realBlindStatePlus, realBlindStatesValid.1.1.1⟩
  pos := realBlindStatesValid.1.1
  unitOne := realBlindStatesValid.1.2

/-- `realBlindStateMinus` packaged as a live `BaseNorm.State`. -/
def realBlindStateMinusState : State (realQuantumBaseNormSpace (Fin 2 × Fin 2)) where
  val := ⟨realBlindStateMinus, realBlindStatesValid.2.1.1⟩
  pos := realBlindStatesValid.2.1
  unitOne := realBlindStatesValid.2.2

theorem realGramTraceNonneg {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) {X : Matrix n n ℝ} (hX : RealIsPosSemidef X) :
    0 ≤ ((Lᵀ * L) * X).trace := by
  have identity : ((Lᵀ * L) * X).trace =
      ∑ i, (Lᵀ *ᵥ Pi.single i 1) ⬝ᵥ (X *ᵥ (Lᵀ *ᵥ Pi.single i 1)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mulVec_single_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.col_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [identity]
  exact Finset.sum_nonneg fun i _ => hX.2 _

theorem realHalfInvolutionGram {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hs : Gᵀ = G) (hg : G * G = 1) :
    (1 / 2 : ℝ) • (1 + G) = (1 / 4 : ℝ) • ((1 + G)ᵀ * (1 + G)) := by
  simp only [Matrix.transpose_add, Matrix.transpose_one, hs, Matrix.add_mul, Matrix.mul_add,
    one_mul, mul_one, hg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem realBlindPOVM_gram :
    realBlindPOVMPlus = (1 / 4 : ℝ) • ((1 + realSigmaYTensorSigmaY)ᵀ * (1 + realSigmaYTensorSigmaY)) ∧
    realBlindPOVMMinus = (1 / 4 : ℝ) • ((1 - realSigmaYTensorSigmaY)ᵀ * (1 - realSigmaYTensorSigmaY)) := by
  refine ⟨realHalfInvolutionGram realSigmaYTensorSigmaY_symm realSigmaYTensorSigmaY_sq, ?_⟩
  simpa only [sub_eq_add_neg, realBlindPOVMMinus] using
    realHalfInvolutionGram (G := -realSigmaYTensorSigmaY)
      (by simp [realSigmaYTensorSigmaY_symm]) (by simp [realSigmaYTensorSigmaY_sq])

theorem realBlindPOVM_sum : realBlindPOVMPlus + realBlindPOVMMinus = 1 := by
  ext i j
  simp only [realBlindPOVMPlus, realBlindPOVMMinus, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

theorem realBlindPOVM_trace_nonneg {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hX : RealIsPosSemidef X) :
    0 ≤ (realBlindPOVMPlus * X).trace ∧ 0 ≤ (realBlindPOVMMinus * X).trace := by
  constructor
  · rw [realBlindPOVM_gram.1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (by norm_num) (realGramTraceNonneg _ hX)
  · rw [realBlindPOVM_gram.2, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (by norm_num) (realGramTraceNonneg _ hX)

/-- Global real effect linear functional `X ↦ Tr(realBlindPOVMPlus * X)`. -/
def realBlindEffectPlus : RealSymMat (Fin 2 × Fin 2) →ₗ[ℝ] ℝ where
  toFun X := (realBlindPOVMPlus * X.val).trace
  map_add' X Y := by
    change (realBlindPOVMPlus * (X.val + Y.val)).trace = _
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' r X := by
    change (realBlindPOVMPlus * (r • X.val)).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul]
    rfl

/-- `realBlindEffectPlus` lies in the live order-unit interval `[0, trace]` of
`realQuantumBaseNormSpace (Fin 2 × Fin 2)`. -/
theorem realBlindEffectPlusValid :
    (realQuantumBaseNormSpace (Fin 2 × Fin 2)).IsOrderUnitInterval realBlindEffectPlus := by
  intro X hX
  refine ⟨(realBlindPOVM_trace_nonneg hX).1, ?_⟩
  change (realBlindPOVMPlus * X.val).trace ≤ X.val.trace
  have total : (realBlindPOVMPlus * X.val).trace + (realBlindPOVMMinus * X.val).trace =
      X.val.trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, realBlindPOVM_sum, one_mul]
  linarith [(realBlindPOVM_trace_nonneg hX).2]

/-- **Flagship Global Separation & Exact `baseDist = 1`:** the locally product-blind real states
`realBlindStatePlus` and `realBlindStateMinus` are perfectly distinguished (`1` vs `0`) by the
valid global real binary POVM `{realBlindPOVMPlus, realBlindPOVMMinus}` and achieve exact
`baseDist = 1` in live `Dao.Analysis.Geometry.BaseNorm`. -/
theorem realBlindStatesPovmAndBaseDistOne :
    (RealIsPosSemidef realBlindPOVMPlus ∧ RealIsPosSemidef realBlindPOVMMinus ∧
      realBlindPOVMPlus + realBlindPOVMMinus = 1) ∧
    (realQuantumBaseNormSpace (Fin 2 × Fin 2)).IsOrderUnitInterval realBlindEffectPlus ∧
    (realBlindEffectPlus realBlindStatePlusState.val = 1 ∧
      realBlindEffectPlus realBlindStateMinusState.val = 0) ∧
    (realQuantumBaseNormSpace (Fin 2 × Fin 2)).baseDist
      realBlindStatePlusState.val realBlindStateMinusState.val = 1 := by
  have probs : realBlindEffectPlus realBlindStatePlusState.val = 1 ∧
      realBlindEffectPlus realBlindStateMinusState.val = 0 := by
    change (realBlindPOVMPlus * realBlindStatePlus).trace = 1 ∧
      (realBlindPOVMPlus * realBlindStateMinus).trace = 0
    simp only [realBlindPOVMPlus, Matrix.smul_mul, Matrix.add_mul, one_mul,
      Matrix.trace_smul, Matrix.trace_add, realBlindStatesValid.1.2,
      realBlindStatesValid.2.2, realBlindStatesGlobalSeparation.1,
      realBlindStatesGlobalSeparation.2, smul_eq_mul]
    norm_num
  refine ⟨⟨?_, ?_, realBlindPOVM_sum⟩, realBlindEffectPlusValid, probs, le_antisymm ?_ ?_⟩
  · rw [realBlindPOVM_gram.1]
    exact realPsdSmul (realGramPsd _) (by norm_num)
  · rw [realBlindPOVM_gram.2]
    exact realPsdSmul (realGramPsd _) (by norm_num)
  · have upper := (realQuantumBaseNormSpace (Fin 2 × Fin 2)).baseSeminormLeOfSplit
      realBlindStatePlusState.pos realBlindStateMinusState.pos rfl
    rw [realBlindStatePlusState.unitOne, realBlindStateMinusState.unitOne] at upper
    unfold BaseNormSpace.baseDist
    linarith
  · have lower := absTwoMulIntervalSubTraceLeBaseSeminorm realBlindEffectPlus
      realBlindEffectPlusValid (realBlindStatePlusState.val - realBlindStateMinusState.val)
    rw [map_sub, map_sub, probs.1, probs.2,
      realBlindStatePlusState.unitOne, realBlindStateMinusState.unitOne] at lower
    norm_num at lower
    unfold BaseNormSpace.baseDist
    linarith

end

end Dao.Analysis.Geometry.ComplexNecessity
