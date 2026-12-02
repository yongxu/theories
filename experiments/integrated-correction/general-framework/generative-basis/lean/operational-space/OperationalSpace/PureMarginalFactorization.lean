import QuantumOperatorLayer
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Pure-Marginal Factorization & Pure-State Quantum No-Broadcasting (`OperationalSpace.PureMarginalFactorization`)

28 November 2026. Closes the pure-state cloning-vs-broadcasting gap for Layer 3
(`QuantumOperatorLayer`) using completely elementary finite-dimensional linear algebra (zero
spectral theorem or `Matrix.PosDef` imports):

1. **Partial Traces (`partialTraceRight`, `partialTraceLeft`) & Density Marginals:**
   Linearity, Hermiticity, PSD preservation, trace preservation, explicit CPTP `KrausChannel`
   realizations (`partialTraceRightChannel`, `partialTraceLeftChannel`), and exact recovery of
   marginals on Kronecker product states (`prodDensity`).
2. **PSD Quadratic-Form Kernel (`IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero`) & Pure-Marginal
   Factorization (`pure_marginals_force_product`, `pure_left_marginal_force_product`,
   `pure_both_marginals_eq_prod`):**
   Any bipartite `DensityState (m × n)` on arbitrary finite carriers `m, n` whose first marginal
   is a pure state `|ψ⟩⟨ψ|` must factor exactly as `|ψ⟩⟨ψ| ⊗ ρ_B` (monogamy of pure states).
   Consequently, broadcasting a pure state forces exact cloning (`pure_broadcasting_eq_cloning`).
3. **Pure-State Quantum No-Broadcasting (`l3_no_universal_quantum_broadcasting`) & Orthogonal Witness:**
   Proves **pure-state quantum no-broadcasting**: no CPTP `KrausChannel ι (Fin 2) (Fin 2 × Fin 2)`
   can reproduce both marginals simultaneously on the non-orthogonal pure states `|0⟩⟨0|` and
   `|+⟩⟨+|` (reducing broadcasting to exact cloning via `pure_marginals_force_product` /
   `pure_both_marginals_eq_prod`, then contradicting `traceDist_data_processing` via `3 / 4 < 6 / 7`).
   Because any universal broadcaster on all qubit states must broadcast `|0⟩⟨0|` and `|+⟩⟨+|`, this
   rules out universal quantum broadcasting. **Scope boundary:** the general finite-dimensional
   mixed-state Barnum et al. (1996) no-broadcasting theorem for arbitrary non-commuting mixed pairs
   (without assuming a pure marginal) is proved in `OperationalSpace.CommutingBroadcast`. By contrast, `zBasisBroadcastChannel` explicitly
   broadcasts the orthogonal pure pair `|0⟩⟨0|` and `|1⟩⟨1|`, confirming non-vacuity and sharpness.
4. **Faithful mixed pair:** Exchanging the weights one third and two thirds on zero and plus gives
   two positive definite, noncommuting densities of rank two. Fixing both forces each marginal
   channel to fix the endpoints, so joint broadcasting is impossible.
-/

namespace OperationalSpace.Quantum

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer

/-! ## Section 1: Partial Traces, CPTP Realizations, and Product Marginals -/

/-- Partial trace over the right subsystem `n`: `(Tr₂ M)_{i, i'} = ∑ j, M (i, j) (i', j)`. -/
noncomputable def partialTraceRight {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i i' => ∑ j : n, M (i, j) (i', j)

/-- Partial trace over the left subsystem `m`: `(Tr₁ M)_{j, j'} = ∑ i, M (i, j) (i, j')`. -/
noncomputable def partialTraceLeft {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun j j' => ∑ i : m, M (i, j) (i, j')

theorem partialTraceRight_eq_partialTraceB {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight M = partialTraceB M :=
  rfl

theorem partialTraceLeft_eq_partialTraceA {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft M = partialTraceA M :=
  rfl

theorem partialTraceRight_zero {m n : Type*} [Fintype n] :
    partialTraceRight (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext i i'
  simp [partialTraceRight]

theorem partialTraceLeft_zero {m n : Type*} [Fintype m] :
    partialTraceLeft (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext j j'
  simp [partialTraceLeft]

theorem partialTraceRight_add {m n : Type*} [Fintype n]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (M + N) = partialTraceRight M + partialTraceRight N := by
  ext i i'
  simp [partialTraceRight, Finset.sum_add_distrib]

theorem partialTraceLeft_add {m n : Type*} [Fintype m]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (M + N) = partialTraceLeft M + partialTraceLeft N := by
  ext j j'
  simp [partialTraceLeft, Finset.sum_add_distrib]

theorem partialTraceRight_sub {m n : Type*} [Fintype n]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (M - N) = partialTraceRight M - partialTraceRight N := by
  ext i i'
  simp [partialTraceRight, Finset.sum_sub_distrib]

theorem partialTraceLeft_sub {m n : Type*} [Fintype m]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (M - N) = partialTraceLeft M - partialTraceLeft N := by
  ext j j'
  simp [partialTraceLeft, Finset.sum_sub_distrib]

theorem partialTraceRight_smul {m n : Type*} [Fintype n]
    (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (c • M) = c • partialTraceRight M := by
  ext i i'
  simp [partialTraceRight, Finset.mul_sum]

theorem partialTraceLeft_smul {m n : Type*} [Fintype m]
    (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (c • M) = c • partialTraceLeft M := by
  ext j j'
  simp [partialTraceLeft, Finset.mul_sum]

theorem partialTraceRight_isHermitian {m n : Type*} [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsHermitian M) :
    IsHermitian (partialTraceRight M) :=
  partialTraceB_isHermitian hM

theorem partialTraceLeft_isHermitian {m n : Type*} [Fintype m]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsHermitian M) :
    IsHermitian (partialTraceLeft M) :=
  partialTraceA_isHermitian hM

theorem partialTraceRight_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (partialTraceRight M) :=
  partialTraceB_psd hM

theorem partialTraceLeft_psd {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (partialTraceLeft M) :=
  partialTraceA_psd hM

theorem partialTraceRight_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRight M).trace = M.trace :=
  partialTraceB_trace M

theorem partialTraceLeft_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeft M).trace = M.trace :=
  partialTraceA_trace M

/-- Right partial trace `Tr₂` lifted to bipartite density states, yielding the first marginal. -/
noncomputable def partialTraceRightDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState (m × n)) : DensityState m where
  mat := partialTraceRight ρ.mat
  psd := partialTraceRight_psd ρ.psd
  trace_one := by rw [partialTraceRight_trace, ρ.trace_one]

/-- Left partial trace `Tr₁` lifted to bipartite density states, yielding the second marginal. -/
noncomputable def partialTraceLeftDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState (m × n)) : DensityState n where
  mat := partialTraceLeft ρ.mat
  psd := partialTraceLeft_psd ρ.psd
  trace_one := by rw [partialTraceLeft_trace, ρ.trace_one]

theorem partialTraceRightDensity_eq_partialTraceB_density {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n)) :
    partialTraceRightDensity ρ = partialTraceB_density ρ :=
  DensityState.ext rfl

theorem partialTraceLeftDensity_eq_partialTraceA_density {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n)) :
    partialTraceLeftDensity ρ = partialTraceA_density ρ :=
  DensityState.ext rfl

/-- Explicit CPTP Kraus-channel realization of `partialTraceRight` (`K_j = I_m ⊗ ⟨j|`). -/
noncomputable def partialTraceRightChannel (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : KrausChannel n (m × n) m where
  kraus j := Matrix.of fun i ab => if ab = (i, j) then (1 : ℂ) else 0
  tp := by
    ext ab ab'
    rcases ab with ⟨i, j⟩
    rcases ab' with ⟨i', j'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · by_cases h : i' = i ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ => h ⟨hi.symm, hj.symm⟩
          simp [h, hne]
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬ (i = x ∧ j = k) := fun ⟨_, hj⟩ => hk hj.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

theorem partialTraceRightChannel_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRightChannel m n).apply M = partialTraceRight M := by
  ext i i'
  simp only [KrausChannel.apply, partialTraceRightChannel, partialTraceRight, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (i', j)]
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro ab _ hab; simp [hab]
    · intro hmem; exact absurd (Finset.mem_univ (i, j)) hmem
  · intro ab' _ hab'; simp [hab']
  · intro hmem; exact absurd (Finset.mem_univ (i', j)) hmem

theorem partialTraceRightChannel_applyDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState (m × n)) :
    (partialTraceRightChannel m n).applyDensity ρ = partialTraceRightDensity ρ :=
  DensityState.ext (partialTraceRightChannel_apply ρ.mat)

/-- Explicit CPTP Kraus-channel realization of `partialTraceLeft` (`K_i = ⟨i| ⊗ I_n`). -/
noncomputable def partialTraceLeftChannel (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : KrausChannel m (m × n) n where
  kraus i := Matrix.of fun j ab => if ab = (i, j) then (1 : ℂ) else 0
  tp := by
    ext ab ab'
    rcases ab with ⟨i, j⟩
    rcases ab' with ⟨i', j'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · by_cases h : i' = i ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ => h ⟨hi.symm, hj.symm⟩
          simp [h, hne]
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬ (i = k ∧ j = x) := fun ⟨hi, _⟩ => hk hi.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

theorem partialTraceLeftChannel_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeftChannel m n).apply M = partialTraceLeft M := by
  ext j j'
  simp only [KrausChannel.apply, partialTraceLeftChannel, partialTraceLeft, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (i, j')]
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro ab _ hab; simp [hab]
    · intro hmem; exact absurd (Finset.mem_univ (i, j)) hmem
  · intro ab' _ hab'; simp [hab']
  · intro hmem; exact absurd (Finset.mem_univ (i, j')) hmem

theorem partialTraceLeftChannel_applyDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState (m × n)) :
    (partialTraceLeftChannel m n).applyDensity ρ = partialTraceLeftDensity ρ :=
  DensityState.ext (partialTraceLeftChannel_apply ρ.mat)

/-- Product density state `ρ ⊗ σ` (transparent alias for `DensityState.kronecker`). -/
noncomputable abbrev prodDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    DensityState (m × n) :=
  DensityState.kronecker ρ σ

theorem partialTraceRight_kronecker {m n : Type*} [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i i'
  simp only [partialTraceRight, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  rw [← Finset.mul_sum, mul_comm]

theorem partialTraceLeft_kronecker {m n : Type*} [Fintype m]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext j j'
  simp only [partialTraceLeft, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  rw [← Finset.sum_mul]

theorem partialTraceRightDensity_prod {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    partialTraceRightDensity (prodDensity ρ σ) = ρ := by
  apply DensityState.ext
  change partialTraceRight (ρ.mat ⊗ₖ σ.mat) = ρ.mat
  rw [partialTraceRight_kronecker, σ.trace_one, one_smul]

theorem partialTraceLeftDensity_prod {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    partialTraceLeftDensity (prodDensity ρ σ) = σ := by
  apply DensityState.ext
  change partialTraceLeft (ρ.mat ⊗ₖ σ.mat) = σ.mat
  rw [partialTraceLeft_kronecker, ρ.trace_one, one_smul]

/-! ## Section 2: Elementary PSD Nullspace & Arbitrary-Dimension Pure-Marginal Factorization -/

/-- Elementary PSD nullspace theorem (zero spectral theorem): if `P` is positive semidefinite
and `⟨u, P u⟩.re = 0`, then `P *ᵥ u = 0`. -/
theorem IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsPosSemidef P) {u : n → ℂ}
    (hu : (star u ⬝ᵥ (P *ᵥ u)).re = 0) :
    P *ᵥ u = 0 := by
  have hre_zero : ∀ z : n → ℂ, (star z ⬝ᵥ (P *ᵥ u)).re = 0 := by
    intro z
    have hcross : star u ⬝ᵥ (P *ᵥ z) = star (star z ⬝ᵥ (P *ᵥ u)) := by
      calc
        star u ⬝ᵥ (P *ᵥ z) = (star u ᵥ* P) ⬝ᵥ z := Matrix.dotProduct_mulVec (star u) P z
        _ = (star u ᵥ* Pᴴ) ⬝ᵥ z := by rw [hP.1.eq]
        _ = star (P *ᵥ u) ⬝ᵥ z := by rw [Matrix.star_mulVec]
        _ = star (star z ⬝ᵥ (P *ᵥ u)) := by rw [Matrix.star_dotProduct]
    let a : ℝ := (star z ⬝ᵥ (P *ᵥ u)).re
    let b : ℝ := (star z ⬝ᵥ (P *ᵥ z)).re
    have hb : 0 ≤ b := hP.2 z
    have hreal : ∀ t : ℝ, 0 ≤ 2 * t * a + t * t * b := by
      intro t
      have hq := hP.2 (u + (t : ℂ) • z)
      have hstar : star (u + (t : ℂ) • z) = star u + (t : ℂ) • star z := by
        ext k; simp
      have hexp : star (u + (t : ℂ) • z) ⬝ᵥ (P *ᵥ (u + (t : ℂ) • z)) =
          star u ⬝ᵥ (P *ᵥ u) + (t : ℂ) * star (star z ⬝ᵥ (P *ᵥ u)) +
            (t : ℂ) * (star z ⬝ᵥ (P *ᵥ u)) +
            ((t : ℂ) * (t : ℂ)) * (star z ⬝ᵥ (P *ᵥ z)) := by
        rw [hstar, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
          hcross]
        simp only [smul_eq_mul]
        ring
      rw [hexp] at hq
      have hre : (star u ⬝ᵥ (P *ᵥ u) + (t : ℂ) * star (star z ⬝ᵥ (P *ᵥ u)) +
          (t : ℂ) * (star z ⬝ᵥ (P *ᵥ u)) +
          ((t : ℂ) * (t : ℂ)) * (star z ⬝ᵥ (P *ᵥ z))).re =
          2 * t * a + t * t * b := by
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hu, a, b]
        ring
      linarith [hq, hre]
    by_contra ha
    have h1b : (0 : ℝ) < 1 + b := by linarith
    have hquad_t := hreal (-a / (1 + b))
    have hcalc : (2 * (-a / (1 + b)) * a + (-a / (1 + b)) * (-a / (1 + b)) * b) * ((1 + b) ^ 2) =
        -(a ^ 2 * (2 + b)) := by
      field_simp [ne_of_gt h1b]
      ring
    have hnonneg : 0 ≤ -(a ^ 2 * (2 + b)) := by
      rw [← hcalc]
      exact mul_nonneg hquad_t (sq_nonneg _)
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith
  have hdot_zero : ∀ z : n → ℂ, star z ⬝ᵥ (P *ᵥ u) = 0 := by
    intro z
    have hre : (star z ⬝ᵥ (P *ᵥ u)).re = 0 := hre_zero z
    have hIz : (star (Complex.I • z) ⬝ᵥ (P *ᵥ u)).re = 0 := hre_zero (Complex.I • z)
    have hstarI : star (Complex.I • z) = (-Complex.I) • star z := by
      ext k; simp
    rw [hstarI, smul_dotProduct, smul_eq_mul] at hIz
    have him : (star z ⬝ᵥ (P *ᵥ u)).im = 0 := by
      simpa [Complex.mul_re] using hIz
    exact Complex.ext hre him
  ext k
  have hk := hdot_zero (Pi.single k (1 : ℂ))
  have hstar_single : star (Pi.single k (1 : ℂ) : n → ℂ) = Pi.single k 1 := by
    ext i; simp [Pi.single_apply]
  rw [hstar_single] at hk
  simpa [dotProduct, Pi.single_apply] using hk

theorem quadForm_vecMulVec {m : Type*} [Fintype m] (ψ w : m → ℂ) :
    star w ⬝ᵥ (Matrix.vecMulVec ψ (star ψ) *ᵥ w) = (star w ⬝ᵥ ψ) * (star ψ ⬝ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  calc
    ∑ i : m, star (w i) * ∑ j : m, ψ i * star (ψ j) * w j
        = ∑ i : m, (star (w i) * ψ i) * ∑ j : m, star (ψ j) * w j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : m, star (w i) * ψ i) * ∑ j : m, star (ψ j) * w j := by
      rw [Finset.sum_mul]

/-- Embed a subsystem-`m` vector `w` into the `j₀`-slice of `m × n`. -/
def sliceRight {m n : Type*} [DecidableEq n] (w : m → ℂ) (j₀ : n) (ab : m × n) : ℂ :=
  if ab.2 = j₀ then w ab.1 else 0

theorem mulVec_sliceRight_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix (m × n) (m × n) ℂ) (w : m → ℂ) (i : m) (j j' : n) :
    (M *ᵥ sliceRight w j') (i, j) = ∑ k' : m, M (i, j) (k', j') * w k' := by
  dsimp only [Matrix.mulVec, dotProduct, sliceRight]
  calc
    ∑ ab : m × n, M (i, j) ab * (if ab.2 = j' then w ab.1 else 0)
        = ∑ k' : m, ∑ l' : n, M (i, j) (k', l') * (if l' = j' then w k' else 0) :=
      Fintype.sum_prod_type _
    _ = ∑ l' : n, ∑ k' : m, M (i, j) (k', l') * (if l' = j' then w k' else 0) :=
      Finset.sum_comm
    _ = ∑ k' : m, M (i, j) (k', j') * w k' := by
      rw [Finset.sum_eq_single j']
      · simp
      · intro l' _ hl'; refine Finset.sum_eq_zero fun k' _ => by simp [hl']
      · intro hmem; exact absurd (Finset.mem_univ j') hmem

theorem quadForm_partialTraceRight_eq_sum_sliceRight {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix (m × n) (m × n) ℂ) (w : m → ℂ) :
    star w ⬝ᵥ (partialTraceRight M *ᵥ w) =
      ∑ j₀ : n, star (sliceRight w j₀) ⬝ᵥ (M *ᵥ sliceRight w j₀) := by
  dsimp only [dotProduct, Matrix.mulVec, partialTraceRight, Pi.star_apply]
  change ∑ i : m, star (w i) * ∑ i' : m, (∑ j₀ : n, M (i, j₀) (i', j₀)) * w i' =
    ∑ j₀ : n, ∑ ab : m × n,
      star (sliceRight w j₀ ab) * ∑ ab' : m × n, M ab ab' * sliceRight w j₀ ab'
  calc
    ∑ i : m, star (w i) * ∑ i' : m, (∑ j₀ : n, M (i, j₀) (i', j₀)) * w i'
        = ∑ i : m, ∑ j₀ : n, star (w i) * ∑ i' : m, M (i, j₀) (i', j₀) * w i' := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        star (w i) * ∑ i' : m, (∑ j₀ : n, M (i, j₀) (i', j₀)) * w i'
            = ∑ i' : m, ∑ j₀ : n, star (w i) * (M (i, j₀) (i', j₀) * w i') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ j₀ : n, ∑ i' : m, star (w i) * (M (i, j₀) (i', j₀) * w i') := Finset.sum_comm
        _ = ∑ j₀ : n, star (w i) * ∑ i' : m, M (i, j₀) (i', j₀) * w i' := by
          simp_rw [← Finset.mul_sum]
    _ = ∑ j₀ : n, ∑ i : m, star (w i) * ∑ i' : m, M (i, j₀) (i', j₀) * w i' :=
      Finset.sum_comm
    _ = ∑ j₀ : n, ∑ ab : m × n,
          star (sliceRight w j₀ ab) * ∑ ab' : m × n, M ab ab' * sliceRight w j₀ ab' := by
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      symm
      calc
        ∑ ab : m × n, star (sliceRight w j₀ ab) * ∑ ab' : m × n, M ab ab' * sliceRight w j₀ ab'
            = ∑ i : m, ∑ j : n,
                star (sliceRight w j₀ (i, j)) * ∑ ab' : m × n, M (i, j) ab' * sliceRight w j₀ ab' :=
          Fintype.sum_prod_type _
        _ = ∑ j : n, ∑ i : m,
              star (sliceRight w j₀ (i, j)) * ∑ ab' : m × n, M (i, j) ab' * sliceRight w j₀ ab' :=
          Finset.sum_comm
        _ = ∑ i : m, star (w i) * ∑ i' : m, M (i, j₀) (i', j₀) * w i' := by
          rw [Finset.sum_eq_single j₀]
          · refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [sliceRight]
            simp only [↓reduceIte]
            congr 1
            exact mulVec_sliceRight_apply M w i j₀ j₀
          · intro b _ hb
            refine Finset.sum_eq_zero fun i _ => by
              dsimp only [sliceRight]
              simp [hb]
          · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

/-- **Matrix-Level Pure-Marginal Factorization Theorem (arbitrary finite `m × n`):**
If `M` is positive semidefinite and its right partial trace equals a rank-1 pure projector
`vecMulVec ψ (star ψ)` (with `star ψ ⬝ᵥ ψ = 1`), then `M = vecMulVec ψ (star ψ) ⊗ₖ partialTraceLeft M`. -/
theorem pure_right_marginal_factorization_mat {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M)
    (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hMarg : partialTraceRight M = Matrix.vecMulVec ψ (star ψ)) :
    M = Matrix.vecMulVec ψ (star ψ) ⊗ₖ partialTraceLeft M := by
  have hker : ∀ (w : m → ℂ), star ψ ⬝ᵥ w = 0 → ∀ j₀ : n, M *ᵥ sliceRight w j₀ = 0 := by
    intro w hw j₀
    have hsum_zero : (∑ j : n, (star (sliceRight w j) ⬝ᵥ (M *ᵥ sliceRight w j)).re) = 0 := by
      rw [← Complex.re_sum, ← quadForm_partialTraceRight_eq_sum_sliceRight, hMarg,
        quadForm_vecMulVec, hw, mul_zero, Complex.zero_re]
    have hterm_zero : (star (sliceRight w j₀) ⬝ᵥ (M *ᵥ sliceRight w j₀)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hM.2 (sliceRight w j)).mp hsum_zero
        j₀ (Finset.mem_univ j₀)
    exact IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero hM hterm_zero
  have hcol_factor : ∀ (i i' : m) (j j' : n),
      M (i, j) (i', j') = star (ψ i') * ∑ k' : m, M (i, j) (k', j') * ψ k' := by
    intro i i' j j'
    let w : m → ℂ := fun k => (if k = i' then (1 : ℂ) else 0) - star (ψ i') * ψ k
    have hw : star ψ ⬝ᵥ w = 0 := by
      simp only [dotProduct, Pi.star_apply, w, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ k : m, star (ψ k) * (if k = i' then (1 : ℂ) else 0) = star (ψ i') := by
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ i') hmem
      have h2 : ∑ k : m, star (ψ k) * (star (ψ i') * ψ k) = star (ψ i') := by
        calc
          ∑ k : m, star (ψ k) * (star (ψ i') * ψ k)
              = star (ψ i') * ∑ k : m, star (ψ k) * ψ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          _ = star (ψ i') * 1 := by simpa [dotProduct] using congrArg (star (ψ i') * ·) hψ
          _ = star (ψ i') := mul_one _
      rw [h1, h2, sub_self]
    have h0 := congrFun (hker w hw j') (i, j)
    rw [mulVec_sliceRight_apply] at h0
    simp only [Pi.zero_apply, w, mul_sub, Finset.sum_sub_distrib] at h0
    have hfirst : ∑ k' : m, M (i, j) (k', j') * (if k' = i' then (1 : ℂ) else 0) =
        M (i, j) (i', j') := by
      rw [Finset.sum_eq_single i']
      · simp
      · intro k' _ hk'; simp [hk']
      · intro hmem; exact absurd (Finset.mem_univ i') hmem
    have hsecond : ∑ k' : m, M (i, j) (k', j') * (star (ψ i') * ψ k') =
        star (ψ i') * ∑ k' : m, M (i, j) (k', j') * ψ k' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => by ring
    rw [hfirst, hsecond, sub_eq_zero] at h0
    exact h0
  let σ : Matrix n n ℂ :=
    Matrix.of fun j j' => ∑ k : m, ∑ k' : m, star (ψ k) * M (k, j) (k', j') * ψ k'
  have hfact : M = Matrix.vecMulVec ψ (star ψ) ⊗ₖ σ := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.vecMulVec_apply, σ, Matrix.of_apply]
    have hrow : ∀ k' : m,
        M (i, j) (k', j') = ψ i * ∑ k : m, star (ψ k) * M (k, j) (k', j') := by
      intro k'
      have hconj := hM.1.apply_conj (k', j') (i, j)
      have hc := hcol_factor k' i j' j
      rw [hconj, hc, star_mul, star_star, star_sum, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, ← hM.1.apply_conj (k', j') (k, j)]
    rw [hcol_factor i i' j j']
    calc
      star (ψ i') * ∑ k' : m, M (i, j) (k', j') * ψ k'
          = star (ψ i') * ∑ k' : m, (ψ i * ∑ k : m, star (ψ k) * M (k, j) (k', j')) * ψ k' := by
        congr 1
        refine Finset.sum_congr rfl fun k' _ => by rw [hrow k']
      _ = ψ i * star (ψ i') * ∑ k' : m, ∑ k : m, star (ψ k) * M (k, j) (k', j') * ψ k' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ i * star (ψ i') * ∑ k : m, ∑ k' : m, star (ψ k) * M (k, j) (k', j') * ψ k' := by
        rw [Finset.sum_comm]
  have htrψ : (Matrix.vecMulVec ψ (star ψ)).trace = 1 := by
    rw [Matrix.trace_vecMulVec]
    simpa [dotProduct, mul_comm] using hψ
  have hσ : partialTraceLeft M = σ := by
    rw [hfact, partialTraceLeft_kronecker, htrψ, one_smul]
  rw [hσ]
  exact hfact

/-- Bipartite coordinate swap `Matrix (m × n) (m × n) ℂ → Matrix (n × m) (n × m) ℂ`. -/
def swapBipartite {m n : Type*} (M : Matrix (m × n) (m × n) ℂ) : Matrix (n × m) (n × m) ℂ :=
  Matrix.of fun ba ba' => M (ba.2, ba.1) (ba'.2, ba'.1)

theorem swapBipartite_psd {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (swapBipartite M) := by
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨j, i⟩ ⟨j', i'⟩
    simpa [swapBipartite, Matrix.conjTranspose_apply] using
      (hM.1.apply_conj (i', j') (i, j)).symm
  · let w : m × n → ℂ := fun ab => v (ab.2, ab.1)
    have hq : star v ⬝ᵥ (swapBipartite M *ᵥ v) = star w ⬝ᵥ (M *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, swapBipartite, Matrix.of_apply, w]
      calc
        ∑ ba : n × m, star (v ba) * ∑ ba' : n × m, M (ba.2, ba.1) (ba'.2, ba'.1) * v ba'
            = ∑ j : n, ∑ i : m, star (v (j, i)) * ∑ ba' : n × m, M (i, j) (ba'.2, ba'.1) * v ba' :=
          Fintype.sum_prod_type _
        _ = ∑ i : m, ∑ j : n, star (v (j, i)) * ∑ ba' : n × m, M (i, j) (ba'.2, ba'.1) * v ba' :=
          Finset.sum_comm
        _ = ∑ i : m, ∑ j : n, star (v (j, i)) * ∑ i' : m, ∑ j' : n, M (i, j) (i', j') * v (j', i') := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ ab : m × n, star (v (ab.2, ab.1)) * ∑ ab' : m × n, M ab ab' * v (ab'.2, ab'.1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1
          exact (Fintype.sum_prod_type (fun ab' : m × n => M (i, j) ab' * v (ab'.2, ab'.1))).symm
    rw [hq]
    exact hM.2 w

/-- Symmetric matrix-level Pure-Marginal Factorization Theorem when the left partial trace (second
marginal) is pure: `M = partialTraceRight M ⊗ₖ vecMulVec φ (star φ)`. -/
theorem pure_left_marginal_factorization_mat {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M)
    (φ : n → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
    (hMarg : partialTraceLeft M = Matrix.vecMulVec φ (star φ)) :
    M = partialTraceRight M ⊗ₖ Matrix.vecMulVec φ (star φ) := by
  have hSwapMarg : partialTraceRight (swapBipartite M) = Matrix.vecMulVec φ (star φ) := by
    ext j j'
    simpa [partialTraceRight, partialTraceLeft, swapBipartite] using
      congrFun (congrFun hMarg j) j'
  have hSwapFact :=
    pure_right_marginal_factorization_mat (swapBipartite_psd hM) φ hφ hSwapMarg
  have hSwapLeft : partialTraceLeft (swapBipartite M) = partialTraceRight M := by
    ext i i'
    rfl
  rw [hSwapLeft] at hSwapFact
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hEntry := congrFun (congrFun hSwapFact (j, i)) (j', i')
  simpa [swapBipartite, Matrix.kronecker_apply, mul_comm] using hEntry

/-- **Pure-Marginal Factorization Theorem (`pure_marginals_force_product`):**
Any bipartite density state whose first marginal (`partialTraceRightDensity`) is a pure state
`|ψ⟩⟨ψ|` must equal the exact product state `|ψ⟩⟨ψ| ⊗ Tr₁(ρ)` (monogamy of pure states). -/
theorem pure_marginals_force_product {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n)) (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hR : partialTraceRightDensity ρ = DensityState.pure ψ hψ) :
    ρ = prodDensity (DensityState.pure ψ hψ) (partialTraceLeftDensity ρ) := by
  apply DensityState.ext
  have hMarg : partialTraceRight ρ.mat = Matrix.vecMulVec ψ (star ψ) :=
    congrArg DensityState.mat hR
  exact pure_right_marginal_factorization_mat ρ.psd ψ hψ hMarg

/-- Symmetric Pure-Marginal Factorization when the second marginal (`partialTraceLeftDensity`)
is pure. -/
theorem pure_left_marginal_force_product {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n)) (φ : n → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
    (hL : partialTraceLeftDensity ρ = DensityState.pure φ hφ) :
    ρ = prodDensity (partialTraceRightDensity ρ) (DensityState.pure φ hφ) := by
  apply DensityState.ext
  have hMarg : partialTraceLeft ρ.mat = Matrix.vecMulVec φ (star φ) :=
    congrArg DensityState.mat hL
  exact pure_left_marginal_factorization_mat ρ.psd φ hφ hMarg

/-- **Two-Pure-Marginal Corollary (`pure_both_marginals_eq_prod`):**
If both marginals of a bipartite density state `ρ` are pure states `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|`, then
`ρ` must equal the exact product state `|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|`. -/
theorem pure_both_marginals_eq_prod {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n))
    (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (φ : n → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
    (hR : partialTraceRightDensity ρ = DensityState.pure ψ hψ)
    (hL : partialTraceLeftDensity ρ = DensityState.pure φ hφ) :
    ρ = prodDensity (DensityState.pure ψ hψ) (DensityState.pure φ hφ) := by
  rw [pure_marginals_force_product ρ ψ hψ hR, hL]

/-- **Pure-State Broadcasting Forces Exact Cloning:**
Any CPTP `KrausChannel` that reproduces a pure state `|ψ⟩⟨ψ|` on both marginals must output
the exact product clone `|ψ⟩⟨ψ| ⊗ |ψ⟩⟨ψ|`. -/
theorem pure_broadcasting_eq_cloning {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Φ : KrausChannel ι m (m × m)) (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hR : partialTraceRightDensity (Φ.applyDensity (DensityState.pure ψ hψ)) =
      DensityState.pure ψ hψ)
    (hL : partialTraceLeftDensity (Φ.applyDensity (DensityState.pure ψ hψ)) =
      DensityState.pure ψ hψ) :
    Φ.applyDensity (DensityState.pure ψ hψ) =
      prodDensity (DensityState.pure ψ hψ) (DensityState.pure ψ hψ) :=
  pure_both_marginals_eq_prod (Φ.applyDensity (DensityState.pure ψ hψ)) ψ hψ ψ hψ hR hL

/-! ## Section 3: Pure-State Quantum No-Broadcasting (`l3_no_universal_quantum_broadcasting`) & Contrast -/

/-- Computational-basis qubit pure state `|0⟩⟨0|` (`ket0State`). -/
noncomputable abbrev zeroQubit : DensityState (Fin 2) :=
  ket0State

/-- Rational PSD upper split witness `P = (1/8) * [[5, -2], [-2, 1]]`. -/
noncomputable def broadcastSplitP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(5 / 8 : ℂ), (-1 / 4 : ℂ); (-1 / 4 : ℂ), (1 / 8 : ℂ)]

/-- Rational PSD lower split witness `Q = (1/8) * [[1, 2], [2, 5]]`. -/
noncomputable def broadcastSplitQ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 8 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (5 / 8 : ℂ)]

theorem broadcastSplitP_psd : IsPosSemidef broadcastSplitP := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [broadcastSplitP, Matrix.conjTranspose_apply]
  · have h00 : broadcastSplitP 0 0 = ((5 / 8 : ℝ) : ℂ) := by norm_num [broadcastSplitP]
    have h01 : broadcastSplitP 0 1 = ((-1 / 4 : ℝ) : ℂ) := by norm_num [broadcastSplitP]
    have h10 : broadcastSplitP 1 0 = ((-1 / 4 : ℝ) : ℂ) := by norm_num [broadcastSplitP]
    have h11 : broadcastSplitP 1 1 = ((1 / 8 : ℝ) : ℂ) := by norm_num [broadcastSplitP]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h00, h01, h10, h11,
      Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (2 * (v 0).re - (v 1).re), sq_nonneg ((v 0).re),
      sq_nonneg (2 * (v 0).im - (v 1).im), sq_nonneg ((v 0).im)]

theorem broadcastSplitQ_psd : IsPosSemidef broadcastSplitQ := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [broadcastSplitQ, Matrix.conjTranspose_apply]
  · have h00 : broadcastSplitQ 0 0 = ((1 / 8 : ℝ) : ℂ) := by norm_num [broadcastSplitQ]
    have h01 : broadcastSplitQ 0 1 = ((1 / 4 : ℝ) : ℂ) := by norm_num [broadcastSplitQ]
    have h10 : broadcastSplitQ 1 0 = ((1 / 4 : ℝ) : ℂ) := by norm_num [broadcastSplitQ]
    have h11 : broadcastSplitQ 1 1 = ((5 / 8 : ℝ) : ℂ) := by norm_num [broadcastSplitQ]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h00, h01, h10, h11,
      Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((v 0).re + 2 * (v 1).re), sq_nonneg ((v 1).re),
      sq_nonneg ((v 0).im + 2 * (v 1).im), sq_nonneg ((v 1).im)]

theorem zeroQubit_sub_plusState_eq_split :
    zeroQubit.mat - plusState.mat = broadcastSplitP - broadcastSplitQ := by
  ext i j
  rw [zeroQubit, ket0State_mat_eq, plusState_mat_eq]
  fin_cases i <;> fin_cases j <;>
    simp [projZ0, projXPlus, broadcastSplitP, broadcastSplitQ] <;> norm_num

/-- Elementary rational upper bound: `traceDist |0⟩⟨0| |+⟩⟨+| ≤ 3 / 4`. -/
theorem traceDist_zeroQubit_plusState_le :
    traceDist zeroQubit plusState ≤ 3 / 4 := by
  have hle := traceNormSplit_le_of_split broadcastSplitP_psd broadcastSplitQ_psd
    zeroQubit_sub_plusState_eq_split
  have htr : broadcastSplitP.trace.re + broadcastSplitQ.trace.re = 3 / 2 := by
    simp [Matrix.trace, Fin.sum_univ_two, broadcastSplitP, broadcastSplitQ]
    norm_num
  rw [htr] at hle
  unfold traceDist
  linarith

/-- Rational witness vector `(5, -1, -1, -1)` separating `|00⟩⟨00|` from `|++⟩⟨++|`. -/
def broadcastSepVec (ab : Fin 2 × Fin 2) : ℂ :=
  if ab = (0, 0) then 5 else -1

/-- Rational Hermitian involution `M = (1/14) * |w⟩⟨w| - 1` (`M * M = 1`). -/
noncomputable def broadcastSepInvolution : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of (fun a b => (1 / 14 : ℂ) * broadcastSepVec a * broadcastSepVec b) - 1

theorem broadcastSepInvolution_hermitian : IsHermitian broadcastSepInvolution := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [broadcastSepInvolution, broadcastSepVec, Matrix.conjTranspose_apply]

theorem broadcastSepInvolution_sq : broadcastSepInvolution * broadcastSepInvolution = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [broadcastSepInvolution, broadcastSepVec, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> norm_num

/-- Elementary rational lower bound: `6 / 7 ≤ traceDist (|00⟩⟨00|) (|++⟩⟨++|)`. -/
theorem traceDist_prod_zeroQubit_plusState_ge :
    (6 / 7 : ℝ) ≤ traceDist (prodDensity zeroQubit zeroQubit) (prodDensity plusState plusState) := by
  let X := (prodDensity zeroQubit zeroQubit).mat - (prodDensity plusState plusState).mat
  have hX : IsHermitian X :=
    (prodDensity zeroQubit zeroQubit).psd.1.sub (prodDensity plusState plusState).psd.1
  have hBound : IsPosSemidef (1 - broadcastSepInvolution * broadcastSepInvolution) := by
    rw [broadcastSepInvolution_sq, sub_self]
    exact isPosSemidef_zero
  have hle := traceNormSplit_le_abs_trace_of_pos_bound broadcastSepInvolution_hermitian hBound hX
  have hval : (broadcastSepInvolution * X).trace.re = 12 / 7 := by
    dsimp only [X, prodDensity, DensityState.kronecker]
    rw [zeroQubit, ket0State_mat_eq, plusState_mat_eq]
    simp [broadcastSepInvolution, broadcastSepVec, projZ0, projXPlus, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [hval] at hle
  unfold traceDist
  have hpos : (12 / 7 : ℝ) ≤ traceNormSplit X := le_trans (by norm_num) hle
  linarith

/-- **Pure-State Quantum No-Broadcasting Theorem (`l3_no_universal_quantum_broadcasting`):**
Rules out any CPTP `KrausChannel ι (Fin 2) (Fin 2 × Fin 2)` broadcasting the non-orthogonal pure
states `|0⟩⟨0|` and `|+⟩⟨+|` (reproducing both marginals, without assuming product output):
`pure_marginals_force_product` reduces pure-state broadcasting to exact cloning (`|00⟩⟨00|` and
`|++⟩⟨++|`), which expands trace distance from `≤ 3/4` to `≥ 6/7`, contradicting CPTP data
processing. This rules out universal quantum broadcasting on all qubit density states; the general
mixed-state Barnum et al. (1996) theorem for arbitrary non-commuting mixed pairs is outside this
module's scope. -/
theorem l3_no_universal_quantum_broadcasting {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    ¬ (partialTraceRightDensity (Φ.applyDensity zeroQubit) = zeroQubit ∧
       partialTraceLeftDensity (Φ.applyDensity zeroQubit) = zeroQubit ∧
       partialTraceRightDensity (Φ.applyDensity plusState) = plusState ∧
       partialTraceLeftDensity (Φ.applyDensity plusState) = plusState) := by
  rintro ⟨h0R, h0L, hpR, hpL⟩
  have h0 : Φ.applyDensity zeroQubit = prodDensity zeroQubit zeroQubit :=
    pure_broadcasting_eq_cloning Φ ket0 ket0_norm h0R h0L
  have hp : Φ.applyDensity plusState = prodDensity plusState plusState :=
    pure_broadcasting_eq_cloning Φ plusVec plusVec_norm hpR hpL
  have hdpi := traceDist_data_processing Φ zeroQubit plusState
  rw [h0, hp] at hdpi
  linarith [traceDist_zeroQubit_plusState_le, traceDist_prod_zeroQubit_plusState_ge]

/-- Positive contrast witness: computational `Z`-basis measure-and-clone CPTP channel
(`K₀ = |00⟩⟨0|`, `K₁ = |11⟩⟨1|`). -/
noncomputable def zBasisBroadcastChannel : KrausChannel (Fin 2) (Fin 2) (Fin 2 × Fin 2) where
  kraus k := Matrix.of fun ab c => if ab = (k, k) ∧ c = k then (1 : ℂ) else 0
  tp := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Sharpness & non-vacuity witness: orthogonal pure states `|0⟩⟨0|` and `|1⟩⟨1|` ARE jointly
broadcastable by a genuine CPTP `KrausChannel`. -/
theorem zBasisBroadcast_broadcasts_orthogonal_pair :
    partialTraceRightDensity (zBasisBroadcastChannel.applyDensity zeroQubit) = zeroQubit ∧
    partialTraceLeftDensity (zBasisBroadcastChannel.applyDensity zeroQubit) = zeroQubit ∧
    partialTraceRightDensity (zBasisBroadcastChannel.applyDensity ket1State) = ket1State ∧
    partialTraceLeftDensity (zBasisBroadcastChannel.applyDensity ket1State) = ket1State := by
  have h0 : zBasisBroadcastChannel.applyDensity zeroQubit = prodDensity zeroQubit zeroQubit := by
    apply DensityState.ext
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change (zBasisBroadcastChannel.apply zeroQubit.mat) (a₁, a₂) (b₁, b₂) =
      (zeroQubit.mat ⊗ₖ zeroQubit.mat) (a₁, a₂) (b₁, b₂)
    rw [zeroQubit, ket0State_mat_eq]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [KrausChannel.apply, zBasisBroadcastChannel, projZ0, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have h1 : zBasisBroadcastChannel.applyDensity ket1State = prodDensity ket1State ket1State := by
    apply DensityState.ext
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change (zBasisBroadcastChannel.apply ket1State.mat) (a₁, a₂) (b₁, b₂) =
      (ket1State.mat ⊗ₖ ket1State.mat) (a₁, a₂) (b₁, b₂)
    rw [ket1State_mat_eq]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [KrausChannel.apply, zBasisBroadcastChannel, projZ1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, partialTraceRightDensity_prod]
  · rw [h0, partialTraceLeftDensity_prod]
  · rw [h1, partialTraceRightDensity_prod]
  · rw [h1, partialTraceLeftDensity_prod]

/-! ## Faithful qubit mixtures (29 November 2026) -/

/-- A binary ensemble with weights one third and two thirds. -/
noncomputable def thirdMixture {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : DensityState n :=
  DensityState.mix (κ := Bool) (fun b => if b then 2 / 3 else 1 / 3)
    (fun b => by cases b <;> norm_num) (by norm_num [Fintype.sum_bool])
    (fun b => if b then σ else ρ)

theorem thirdMixture_mat {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : DensityState n) :
    (thirdMixture ρ σ).mat = (1 / 3 : ℂ) • ρ.mat + (2 / 3 : ℂ) • σ.mat := by
  dsimp only [thirdMixture, DensityState.mix]
  rw [Fintype.sum_bool, add_comm]
  norm_num only [if_true, if_false, Bool.false_eq_true, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

/-- The two mixtures have the same strictly positive determinant, namely one ninth. -/
theorem thirdMixture_qubit_determinants :
    (thirdMixture zeroQubit plusState).mat.det = 1 / 9 ∧
    (thirdMixture plusState zeroQubit).mat.det = 1 / 9 := by
  constructor <;> norm_num [Matrix.det_fin_two, thirdMixture_mat, zeroQubit, ket0State_mat_eq,
    plusState_mat_eq, projZ0, projXPlus]

/-- Every nonzero test vector has strictly positive weight under each density. -/
theorem thirdMixture_qubit_faithful :
    IsPosDef (thirdMixture zeroQubit plusState).mat ∧
    IsPosDef (thirdMixture plusState zeroQubit).mat := by
  have faithful (ρ : DensityState (Fin 2)) (h : ρ.mat.det = 1 / 9) : IsPosDef ρ.mat := by
    refine ⟨ρ.psd.1, fun v hv => lt_of_le_of_ne (ρ.psd.2 v) fun hz => hv ?_⟩
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := ρ.mat) (by rw [h]; norm_num)
    exact IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero ρ.psd hz.symm
  exact ⟨faithful _ thirdMixture_qubit_determinants.1, faithful _ thirdMixture_qubit_determinants.2⟩

/-- Both qubit densities have full matrix rank. -/
theorem thirdMixture_qubit_full_rank :
    (thirdMixture zeroQubit plusState).mat.rank = 2 ∧
    (thirdMixture plusState zeroQubit).mat.rank = 2 := by
  have full (ρ : DensityState (Fin 2)) (h : ρ.mat.det = 1 / 9) : ρ.mat.rank = 2 := by
    apply Matrix.rank_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, h]
    norm_num
  exact ⟨full _ thirdMixture_qubit_determinants.1, full _ thirdMixture_qubit_determinants.2⟩

/-- Neither density is any normalized vector's pure state. -/
theorem thirdMixture_qubit_not_pure (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    thirdMixture zeroQubit plusState ≠ DensityState.pure v hv ∧
    thirdMixture plusState zeroQubit ≠ DensityState.pure v hv := by
  have mixed (ρ : DensityState (Fin 2)) (h : ρ.mat.det = 1 / 9) : ρ ≠ DensityState.pure v hv := by
    rintro rfl
    change (Matrix.vecMulVec v (star v)).det = 1 / 9 at h
    rw [Matrix.det_vecMulVec] at h
    norm_num at h
  exact ⟨mixed _ thirdMixture_qubit_determinants.1, mixed _ thirdMixture_qubit_determinants.2⟩

/-- The upper-right entries of the two ordered products differ by one sixth. -/
theorem thirdMixture_qubit_noncommuting :
    ¬ Commute (thirdMixture zeroQubit plusState).mat (thirdMixture plusState zeroQubit).mat := by
  intro h
  have entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h.eq
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, thirdMixture_mat, zeroQubit, ket0State_mat_eq,
    plusState_mat_eq, projZ0, projXPlus] at entry

/-- A channel fixing both interchanged one-third mixtures fixes the two original states. -/
theorem fixes_thirdMixtures_endpoints {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι n n) (ρ σ : DensityState n)
    (ha : Φ.apply (thirdMixture ρ σ).mat = (thirdMixture ρ σ).mat)
    (hb : Φ.apply (thirdMixture σ ρ).mat = (thirdMixture σ ρ).mat) :
    Φ.apply ρ.mat = ρ.mat ∧ Φ.apply σ.mat = σ.mat := by
  simp only [thirdMixture_mat, Φ.apply_add, Φ.apply_smul] at ha hb
  constructor <;> ext i j
  all_goals
    have a := congrFun (congrFun ha i) j
    have b := congrFun (congrFun hb i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at a b
  · linear_combination 2 * b - a
  · linear_combination 2 * a - b

/-- No finite Kraus channel jointly broadcasts these two full-rank, noncommuting mixtures.
Inverting the mixture coefficients forces each marginal channel to fix both pure endpoints.
The full arbitrary-dimension mixed-state necessity is proved in
`OperationalSpace.Quantum.commute_of_broadcastable` (module `OperationalSpace.CommutingBroadcast`). -/
theorem l3_no_faithful_qubit_pair_broadcasting {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    let ρ := thirdMixture zeroQubit plusState
    let σ := thirdMixture plusState zeroQubit
    ¬ (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceLeftDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
       partialTraceLeftDensity (Φ.applyDensity σ) = σ) := by
  dsimp only
  rintro ⟨hrA, hlA, hrB, hlB⟩
  have endpoints (T : KrausChannel (Fin 2) (Fin 2 × Fin 2) (Fin 2))
      (ha : T.applyDensity (Φ.applyDensity (thirdMixture zeroQubit plusState)) =
        thirdMixture zeroQubit plusState)
      (hb : T.applyDensity (Φ.applyDensity (thirdMixture plusState zeroQubit)) =
        thirdMixture plusState zeroQubit) :
      T.applyDensity (Φ.applyDensity zeroQubit) = zeroQubit ∧
      T.applyDensity (Φ.applyDensity plusState) = plusState := by
    have h := fixes_thirdMixtures_endpoints (T.comp Φ) zeroQubit plusState
    simp only [KrausChannel.comp_apply] at h
    obtain ⟨hz, hp⟩ := h (congrArg DensityState.mat ha) (congrArg DensityState.mat hb)
    exact ⟨DensityState.ext hz, DensityState.ext hp⟩
  have hr := endpoints (partialTraceRightChannel _ _) (by simpa only
    [partialTraceRightChannel_applyDensity] using hrA) (by simpa only
    [partialTraceRightChannel_applyDensity] using hrB)
  have hl := endpoints (partialTraceLeftChannel _ _) (by simpa only
    [partialTraceLeftChannel_applyDensity] using hlA) (by simpa only
    [partialTraceLeftChannel_applyDensity] using hlB)
  simp only [partialTraceRightChannel_applyDensity] at hr
  simp only [partialTraceLeftChannel_applyDensity] at hl
  exact l3_no_universal_quantum_broadcasting Φ ⟨hr.1, hl.1, hr.2, hl.2⟩

end OperationalSpace.Quantum
